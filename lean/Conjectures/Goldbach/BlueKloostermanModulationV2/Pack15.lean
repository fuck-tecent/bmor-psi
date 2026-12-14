import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.NumberTheory.ModularForms.NormTrace
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 15 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/FourierODE/WeakPrimitive.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

lemma exists_positive_compact_primitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hzero : ∫ y, φ y = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∃ a A : ℝ, 0 < a ∧ ∀ y, ψ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧ deriv ψ = φ := by
  let a := b / 2
  let A := max B b + 1
  let ψ : ℝ → ℝ := fun y => ∫ t in a..y, φ t
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B b]
  have hd : ∀ y, HasDerivAt ψ (φ y) y := fun y =>
    (hφ.continuous.integral_hasStrictDerivAt a y).hasDerivAt
  have hder : deriv ψ = φ := funext (fun y => (hd y).deriv)
  have hs : ContDiff ℝ ∞ ψ := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun y => (hd y).differentiableAt, hder.symm ▸ hφ⟩
  refine ⟨ψ, hs, ⟨a, A, ha, ?_⟩, hder⟩
  intro y hy
  constructor
  · by_contra hn
    have hya : y < a := lt_of_not_ge hn
    apply hy
    change (∫ t in a..y, φ t) = 0
    calc
      _ = ∫ _t in a..y, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hya.le] at ht
        by_contra ht0
        exact (not_le_of_gt (ht.2.trans_lt hab)) (hcut t ht0).1
      _ = 0 := by simp
  · by_contra hn
    have hAy : A < y := lt_of_not_ge hn
    apply hy
    change (∫ t in a..y, φ t) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hzero]
    intro t ht
    exact ⟨hab.trans_le (hcut t ht).1, ((hcut t ht).2.trans_lt (hBA.trans hAy)).le⟩

lemma integrable_positive_test_smul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Integrable (fun y => φ y • f y) := by
  have hs : Function.support (fun y => φ y • f y) ⊆ Icc b B := by
    intro y hy
    exact hcut y (left_ne_zero_of_smul hy)
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hfi := hf.integrableOn_compact_subset
    (show Icc b B ⊆ Ioi 0 from fun y hy => hb.trans_le hy.1) isCompact_Icc
  exact hfi.continuousOn_smul hφ.continuousOn isCompact_Icc

def positiveUnitTest : ℝ → ℝ := heightBump.normed volume

lemma positiveUnitTest_contDiff : ContDiff ℝ ∞ positiveUnitTest :=
  heightBump.contDiff_normed

lemma positiveUnitTest_integral : ∫ y, positiveUnitTest y = 1 :=
  heightBump.integral_normed

lemma positiveUnitTest_support {y : ℝ} (hy : positiveUnitTest y ≠ 0) :
    1 ≤ y ∧ y ≤ 3 := by
  have hh : heightBump y ≠ 0 := by
    exact left_ne_zero_of_mul (show heightBump y * (∫ x, heightBump x)⁻¹ ≠ 0 by
      simpa only [positiveUnitTest, ContDiffBump.normed_def, div_eq_mul_inv] using hy)
  have hc : compactSeed y ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hs := compactSeed_support hc
  constructor <;> linarith

lemma exists_positive_compact_primitive_sub_mass {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∃ a A : ℝ, 0 < a ∧ ∀ y, ψ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧
      deriv ψ = fun y => g y - (∫ t, g t) * positiveUnitTest y := by
  let m := ∫ y, g y
  let φ : ℝ → ℝ := fun y => g y - m * positiveUnitTest y
  have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul positiveUnitTest_contDiff)
  have hφcut : ∀ y, φ y ≠ 0 → min b 1 ≤ y ∧ y ≤ max B 3 := by
    intro y hy
    by_cases hgy : g y = 0
    · have hηy : positiveUnitTest y ≠ 0 := by
        intro h
        exact hy (by simp only [φ, hgy, h, mul_zero, sub_self])
      exact ⟨(min_le_right b 1).trans (positiveUnitTest_support hηy).1,
        (positiveUnitTest_support hηy).2.trans (le_max_right B 3)⟩
    · exact ⟨(min_le_left b 1).trans (hcut y hgy).1,
        (hcut y hgy).2.trans (le_max_left B 3)⟩
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
    intro y hy
    by_contra hn
    exact hy (hcut y hn)
  have hφzero : ∫ y, φ y = 0 := by
    have hη : Integrable positiveUnitTest := heightBump.integrable_normed
    change (∫ y, g y - m * positiveUnitTest y) = 0
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc)
      (hη.const_mul m), integral_const_mul, positiveUnitTest_integral]
    simp only [m, mul_one, sub_self]
  exact exists_positive_compact_primitive hφ (lt_min hb (by norm_num)) hφcut hφzero

lemma real_deriv_support_height_interval (φ : ℝ → ℝ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : deriv φ y ≠ 0) : b ≤ y ∧ y ≤ B :=
  (closure_minimal (show Function.support φ ⊆ Icc b B from fun _ h => hcut _ h)
    isClosed_Icc) (support_deriv_subset hy)

theorem ae_eq_const_of_weak_deriv_zero_positive {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      ∫ y, deriv φ y • f y = 0) :
    ∃ C : ℂ, ∀ᵐ y, 0 < y → f y = C := by
  let C : ℂ := ∫ y, positiveUnitTest y • f y
  have hηi := integrable_positive_test_smul hf positiveUnitTest_contDiff.continuous
    (by norm_num : (0 : ℝ) < 1) (fun _ h => positiveUnitTest_support h)
  refine ⟨C, ?_⟩
  have hh : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, g y • f y) = (∫ y, g y) • C := by
    intro g hg hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    let m := ∫ y, g y
    let φ : ℝ → ℝ := fun y => g y - m * positiveUnitTest y
    have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul positiveUnitTest_contDiff)
    have hφcut : ∀ y, φ y ≠ 0 → min b 1 ≤ y ∧ y ≤ max B 3 := by
      intro y hy
      by_cases hgy : g y = 0
      · have hηy : positiveUnitTest y ≠ 0 := by
          intro h
          exact hy (by simp only [φ, hgy, h, mul_zero, sub_self])
        exact ⟨(min_le_right b 1).trans (positiveUnitTest_support hηy).1,
          (positiveUnitTest_support hηy).2.trans (le_max_right B 3)⟩
      · exact ⟨(min_le_left b 1).trans (hcut y hgy).1,
          (hcut y hgy).2.trans (le_max_left B 3)⟩
    have hgc : HasCompactSupport g := by
      apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
      intro y hy
      by_contra hn
      exact hy (hcut y hn)
    have hφzero : ∫ y, φ y = 0 := by
      have hη : Integrable positiveUnitTest := heightBump.integrable_normed
      change (∫ y, g y - m * positiveUnitTest y) = 0
      rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc)
        (hη.const_mul m), integral_const_mul, positiveUnitTest_integral]
      simp only [m, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψcut, hder⟩ := exists_positive_compact_primitive hφ
      (lt_min hb (by norm_num)) hφcut hφzero
    have hz := hweak ψ hψ hψcut
    rw [hder] at hz
    have hgi := integrable_positive_test_smul hf hg.continuous hb hcut
    have hi : Integrable (fun y => (m * positiveUnitTest y) • f y) := by
      simpa only [Pi.smul_apply, mul_smul] using! hηi.smul m
    have he : (∫ y, φ y • f y) = (∫ y, g y • f y) - m • C := by
      simp only [φ, sub_smul]
      rw [integral_sub hgi hi]
      simp only [mul_smul]
      rw [integral_smul]
    rw [he] at hz
    exact sub_eq_zero.mp hz
  have hfc : LocallyIntegrableOn (fun y => f y - C) (Ioi 0) :=
    hf.sub (continuous_const.locallyIntegrable.locallyIntegrableOn (Ioi 0))
  have hzero := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfc
    (fun g hg hgc hgs => ?_)
  · filter_upwards [hzero] with y hy hypos
    exact sub_eq_zero.mp (hy hypos)
  · have hcompact : IsCompact (tsupport g) := hgc
    by_cases he : (tsupport g).Nonempty
    · obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn he continuous_id.continuousOn
      obtain ⟨B, hB, hmax⟩ := hcompact.exists_isMaxOn he continuous_id.continuousOn
      have hb0 : 0 < b := hgs hb
      have hcut : ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B :=
        fun y hy => ⟨hmin (subset_tsupport g hy), hmax (subset_tsupport g hy)⟩
      have hgi := integrable_positive_test_smul hf hg.continuous hb0 hcut
      have hgconst : Integrable (fun y => g y • C) :=
        (hg.continuous.integrable_of_hasCompactSupport hgc).smul_const C
      simp only [smul_sub]
      rw [integral_sub hgi hgconst, integral_smul_const,
        hh g hg ⟨b, B, hb0, hcut⟩, sub_self]
    · have hg0 : g = 0 := by
        ext y
        by_contra hn
        exact he ⟨y, subset_tsupport g hn⟩
      simp only [hg0, Pi.zero_apply, zero_smul, integral_zero]

lemma integral_id_mul_deriv_positive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (_hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, y * deriv φ y) = -(∫ y, φ y) := by
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
    intro y hy
    by_contra hn
    exact hy (hcut y hn)
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hi : Integrable (fun y => y * deriv φ y) := by
    apply (continuous_id.mul hd.continuous).integrable_of_hasCompactSupport
    exact hc.deriv.mul_left
  have h0 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => y) (u' := fun _ => 1) (v := φ) (v' := deriv φ)
    (fun y _ => hasDerivAt_id y)
    (fun y _ => (hφ.differentiable (by simp) y).hasDerivAt)
    hi (by
      change Integrable (fun y : ℝ => 1 * φ y) volume
      simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    ((continuous_id.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
  simpa only [Pi.mul_apply, one_mul] using h0

theorem ae_eq_affine_of_weak_secondDeriv_zero_positive {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      ∫ y, iteratedDeriv 2 φ y • f y = 0) :
    ∃ A B : ℂ, ∀ᵐ y, 0 < y → f y = A + (y : ℂ) * B := by
  let D : ℂ := ∫ y, deriv positiveUnitTest y • f y
  have hdη := (contDiff_infty_iff_deriv.mp positiveUnitTest_contDiff).2
  have hηdi : Integrable (fun y => deriv positiveUnitTest y • f y) :=
    integrable_positive_test_smul hf hdη.continuous (by norm_num : (0 : ℝ) < 1)
      (fun _ h => real_deriv_support_height_interval _ (fun _ hh => positiveUnitTest_support hh) h)
  have hfirst : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, deriv φ y • f y) = (∫ y, φ y) • D := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    obtain ⟨ψ, hψ, hψcut, he⟩ := exists_positive_compact_primitive_sub_mass hφ hb hcut
    have hz := hweak ψ hψ hψcut
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he] at hz
    have he' : deriv (fun y => φ y - (∫ t, φ t) * positiveUnitTest y) =
        fun y => deriv φ y - (∫ t, φ t) * deriv positiveUnitTest y := by
      funext y
      simpa only [Pi.sub_apply] using!
        ((hφ.differentiable (by simp) y).hasDerivAt.sub
          ((positiveUnitTest_contDiff.differentiable (by simp) y).hasDerivAt.const_mul (∫ t, φ t))).deriv
    rw [he'] at hz
    have hφdi := integrable_positive_test_smul hf
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
      (fun _ h => real_deriv_support_height_interval φ hcut h)
    have hi : Integrable (fun y => ((∫ t, φ t) * deriv positiveUnitTest y) • f y) := by
      simpa only [Pi.smul_apply, mul_smul] using! hηdi.smul (∫ t, φ t)
    simp only [sub_smul] at hz
    rw [integral_sub hφdi hi] at hz
    simp only [mul_smul] at hz
    rw [integral_smul] at hz
    exact sub_eq_zero.mp hz
  have hc : LocallyIntegrableOn (fun y => f y + (y : ℝ) • D) (Ioi 0) :=
    hf.add ((continuous_id.smul continuous_const).locallyIntegrable.locallyIntegrableOn (Ioi 0))
  obtain ⟨A, hA⟩ := ae_eq_const_of_weak_deriv_zero_positive hc (fun φ hφ hcut => by
    obtain ⟨b, B, hb, hcut⟩ := hcut
    have hφdi := integrable_positive_test_smul hf
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
      (fun _ h => real_deriv_support_height_interval φ hcut h)
    have hi : Integrable (fun y => (deriv φ y * y) • D) := by
      have hh : HasCompactSupport φ := by
        apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
        intro y hy
        by_contra hn
        exact hy (hcut y hn)
      exact (((contDiff_infty_iff_deriv.mp hφ).2.continuous.mul continuous_id).integrable_of_hasCompactSupport
        hh.deriv.mul_right).smul_const D
    simp only [smul_add, smul_smul]
    rw [integral_add hφdi hi, integral_smul_const,
      hfirst φ hφ ⟨b, B, hb, hcut⟩]
    have hI : (∫ y, deriv φ y * y) = -(∫ y, φ y) := by
      simpa only [mul_comm] using integral_id_mul_deriv_positive hφ hb hcut
    rw [hI, neg_smul]
    exact add_neg_cancel _)
  refine ⟨A, -D, ?_⟩
  filter_upwards [hA] with y hy hypos
  have hh := hy hypos
  simp only [Complex.real_smul] at hh
  linear_combination hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FourierODE/IntegralRegularity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter Function
open AbsolutelyContinuousOnInterval
open scoped ContDiff Topology ENNReal

noncomputable section

lemma complexPrimitive_absolutelyContinuous {g : ℝ → ℂ} {a b c : ℝ}
    (h : IntervalIntegrable g volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, g t) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) => ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have ht : Tendsto (fun i => ∫⁻ x in s i, ‖g x‖ₑ ∂volume.restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero (ne_of_lt (intervalIntegrable_iff.mp h).hasFiniteIntegral)
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have ht' := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards with E
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  simp only [comp_apply, s]
  have he : ∀ᶠ E : ℕ × (ℕ → ℝ × ℝ) in totalLengthFilter ⊓ 𝓟 (disjWithin a b),
      E ∈ disjWithin a b := eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with E hE
  obtain ⟨hE1, hE2⟩ := mem_ofPred_eq ▸ hE
  rw [← integral_norm_eq_lintegral_enorm (h.aestronglyMeasurable_restrict_uIoc.restrict),
    integral_biUnion_finset _ (by simp +contextual [uIoc]) hE2]
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
      (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc])
      (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc]),
      Measure.restrict_restrict_of_subset (uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)),
      intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    exact norm_integral_le_integral_norm _
  · intro i hi
    unfold IntegrableOn
    have hs := uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)
    rw [Measure.restrict_restrict_of_subset hs]
    exact (IntegrableOn.mono_set h.def'.norm hs).integrable

lemma complex_integral_eq_sub_of_absolutelyContinuous {f g : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  have hP := complexPrimitive_absolutelyContinuous hg (show a ∈ uIcc a b by simp)
  let q : ℝ → ℂ := fun x => f x - ∫ t in a..x, g t
  have hq : AbsolutelyContinuousOnInterval q a b := hf.sub hP
  have hq0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt q 0 x := by
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with x hx hPx hxi
    convert (hx hxi).sub (hPx hxi a (by simp)) using 1
    exact (sub_self _).symm
  obtain ⟨C, hC⟩ := hq.const_of_ae_hasDerivAt_zero hq0
  have ha := hC a (by simp)
  have hb := hC b (by simp)
  dsimp only [q] at ha hb
  simp only [intervalIntegral.integral_same, sub_zero] at ha
  linear_combination ha - hb

lemma positivePrimitive_continuousOn {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) :
    ContinuousOn (fun x => ∫ t in (1 : ℝ)..x, g t) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  let a : ℝ := (min y 1) / 2
  let B : ℝ := max y 1 + 1
  have ha : 0 < a := div_pos (lt_min hy zero_lt_one) (by norm_num)
  have hay : a < y := by dsimp [a]; linarith [min_le_left y 1]
  have hyB : y < B := by dsimp [B]; linarith [le_max_left y 1]
  have haB : a ≤ B := (hay.trans hyB).le
  have hi : IntegrableOn g (uIcc a B) := by
    rw [uIcc_of_le haB]
    exact hg.integrableOn_compact_subset (fun t ht => ha.trans_le ht.1) isCompact_Icc
  have hh := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc))
    (show (1 : ℝ) ∈ uIcc a B by
      rw [uIcc_of_le haB]
      constructor
      · dsimp [a]; linarith [min_le_right y 1]
      · dsimp [B]; linarith [le_max_right y 1])
  exact (hh.continuousAt (by rw [uIcc_of_le haB]; exact Icc_mem_nhds hay hyB)).continuousWithinAt

lemma positive_intervalIntegrable {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ioi 0))
    {y : ℝ} (hy : 0 < y) : IntervalIntegrable g volume 1 y := by
  apply IntegrableOn.intervalIntegrable
  exact hg.integrableOn_compact_subset
    (fun t ht => (lt_min zero_lt_one hy).trans_le ht.1) isCompact_uIcc

lemma positivePrimitive_hasDerivAt {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0))
    {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x => ∫ t in (1 : ℝ)..x, g t) (g y) y := by
  exact intervalIntegral.integral_hasDerivAt_right
    (positive_intervalIntegrable (hg.locallyIntegrableOn measurableSet_Ioi) hy)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg y hy)
    (hg.continuousAt (isOpen_Ioi.mem_nhds hy))

lemma positivePrimitive_congr {f g : ℝ → ℂ}
    (hfg : ∀ᵐ t, 0 < t → f t = g t) {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, f t) = ∫ t in (1 : ℝ)..y, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfg] with t ht hti
  exact ht ((lt_min zero_lt_one hy).trans_le (uIoc_subset_uIcc hti).1)

lemma integral_positive_test_deriv_smul_primitive {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, deriv φ y • (∫ t in (1 : ℝ)..y, g t)) = -(∫ y, φ y • g y) := by
  let a : ℝ := (min b 1) / 2
  let A : ℝ := max B 1 + 1
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  have ha : 0 < a := div_pos (lt_min hb zero_lt_one) (by norm_num)
  have hab : a < b := by dsimp [a]; linarith [min_le_left b 1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right b 1]
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B 1]
  have h1A : 1 ≤ A := by dsimp [A]; linarith [le_max_right B 1]
  have haA : a ≤ A := ha1.trans h1A
  have h1 : (1 : ℝ) ∈ uIcc a A := by rw [uIcc_of_le haA]; exact ⟨ha1, h1A⟩
  have hgint : IntervalIntegrable g volume a A := by
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le haA]
    exact (hg.integrableOn_compact_subset (fun y (hy : y ∈ Icc a A) => ha.trans_le hy.1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hGac : AbsolutelyContinuousOnInterval G a A := complexPrimitive_absolutelyContinuous hgint h1
  have hφac : AbsolutelyContinuousOnInterval φ a A :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn.absolutelyContinuousOnInterval
  have hprod : AbsolutelyContinuousOnInterval (fun y => φ y • G y) a A := hφac.smul hGac
  have hGi : LocallyIntegrableOn G (Ioi 0) :=
    (positivePrimitive_continuousOn hg).locallyIntegrableOn measurableSet_Ioi
  have hφdi := integrable_positive_test_smul hGi
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
    (fun _ h => real_deriv_support_height_interval φ hcut h)
  have hφgi := integrable_positive_test_smul hg hφ.continuous hb hcut
  have hd : ∀ᵐ y, y ∈ uIcc a A →
      HasDerivAt (fun t => φ t • G t) (deriv φ y • G y + φ y • g y) y := by
    filter_upwards [hgint.ae_hasDerivAt_integral] with y hy hyi
    simpa only [add_comm, Pi.smul_apply] using!
      ((hφ.differentiable (by simp) y).hasDerivAt.smul (hy hyi 1 h1))
  have hI := complex_integral_eq_sub_of_absolutelyContinuous hprod
    (hφdi.add hφgi).intervalIntegrable hd
  have hφa : φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (hcut a hn).1
  have hφA : φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (hcut A hn).2
  rw [hφa, hφA, zero_smul, zero_smul, sub_zero] at hI
  change (∫ x in a..A, deriv φ x • G x + φ x • g x) = 0 at hI
  rw [intervalIntegral.integral_add hφdi.intervalIntegrable hφgi.intervalIntegrable] at hI
  have hsupport1 : support (fun y => deriv φ y • G y) ⊆ Ioc a A := by
    intro y hy
    have hh := real_deriv_support_height_interval φ hcut (left_ne_zero_of_smul hy)
    exact ⟨hab.trans_le hh.1, (hh.2.trans_lt hBA).le⟩
  have hsupport2 : support (fun y => φ y • g y) ⊆ Ioc a A := by
    intro y hy
    have hh := hcut y (left_ne_zero_of_smul hy)
    exact ⟨hab.trans_le hh.1, (hh.2.trans_lt hBA).le⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupport1,
    intervalIntegral.integral_eq_integral_of_support_subset hsupport2] at hI
  exact eq_neg_of_add_eq_zero_left hI

lemma integral_positive_test_secondDeriv_smul_secondPrimitive {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, iteratedDeriv 2 φ y • (∫ t in (1 : ℝ)..y, ∫ s in (1 : ℝ)..t, g s)) =
      ∫ y, φ y • g y := by
  have hGi : LocallyIntegrableOn (fun t => ∫ s in (1 : ℝ)..t, g s) (Ioi 0) :=
    (positivePrimitive_continuousOn hg).locallyIntegrableOn measurableSet_Ioi
  have hh := integral_positive_test_deriv_smul_primitive hGi
    (contDiff_infty_iff_deriv.mp hφ).2 hb
    (fun _ h => real_deriv_support_height_interval φ hcut h)
  rw [integral_positive_test_deriv_smul_primitive hg hφ hb hcut, neg_neg] at hh
  simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_zero] using hh

theorem exists_contDiff_two_rep_of_weak_ode {f V : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hV : ContinuousOn V (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • (V y * f y)) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 2 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 r y = V y * r y := by
  let g : ℝ → ℂ := fun y => V y * f y
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  let H : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, G t
  have hg : LocallyIntegrableOn g (Ioi 0) :=
    hf.continuousOn_mul hV isOpen_Ioi.isLocallyClosed
  have hGc : ContinuousOn G (Ioi 0) := positivePrimitive_continuousOn hg
  have hGi := hGc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hHc : ContinuousOn H (Ioi 0) := positivePrimitive_continuousOn hGi
  have hHi := hHc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hzero : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • (f y - H y)) = 0 := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    have hc : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
      intro y hy
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
      exact real_deriv_support_height_interval (deriv φ)
        (fun _ h => real_deriv_support_height_interval φ hcut h) hy
    have hφ2 : Continuous (iteratedDeriv 2 φ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
    simp only [smul_sub]
    rw [integral_sub (integrable_positive_test_smul hf hφ2 hb hc)
      (integrable_positive_test_smul hHi hφ2 hb hc), hweak φ hφ ⟨b, B, hb, hcut⟩,
      integral_positive_test_secondDeriv_smul_secondPrimitive hg hφ hb hcut, sub_self]
  obtain ⟨A, B, hAB⟩ := ae_eq_affine_of_weak_secondDeriv_zero_positive (hf.sub hHi) hzero
  let r : ℝ → ℂ := fun y => H y + A + (y : ℂ) * B
  have hr : ∀ᵐ y, 0 < y → f y = r y := by
    filter_upwards [hAB] with y hy hypos
    dsimp only [r]
    have hh := hy hypos
    change f y - H y = _ at hh
    linear_combination hh
  have hrc : ContinuousOn r (Ioi 0) :=
    (hHc.add continuousOn_const).add ((Complex.ofRealCLM.continuous.mul continuous_const).continuousOn)
  have hVr : ContinuousOn (fun y => V y * r y) (Ioi 0) := hV.mul hrc
  have hgr : ∀ᵐ y, 0 < y → g y = V y * r y := by
    filter_upwards [hr] with y hy hypos
    exact congrArg (fun z => V y * z) (hy hypos)
  have hGd : ∀ y, 0 < y → HasDerivAt G (V y * r y) y := by
    intro y hy
    have he : G =ᶠ[𝓝 y] (fun x => ∫ t in (1 : ℝ)..x, V t * r t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact positivePrimitive_congr hgr hx
    exact (positivePrimitive_hasDerivAt hVr hy).congr_of_eventuallyEq he
  have hrd : ∀ y, 0 < y → HasDerivAt r (G y + B) y := by
    intro y hy
    have hh := ((positivePrimitive_hasDerivAt hGc hy).add_const A).add
      (Complex.ofRealCLM.hasDerivAt.mul_const B)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using! hh
  have hrdd : ∀ y, 0 < y → HasDerivAt (deriv r) (V y * r y) y := by
    intro y hy
    have he : deriv r =ᶠ[𝓝 y] (fun x => G x + B) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact (hrd x hx).deriv
    exact ((hGd y hy).add_const B).congr_of_eventuallyEq he
  have hdrc : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    hVr.congr (fun y hy => (hrdd y hy).deriv)
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrdd y hy).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hdrc⟩
  refine ⟨r, ?_, hr, ?_⟩
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp, hdr1⟩
  · intro y hy
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using (hrdd y hy).deriv

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LiftCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

lemma measurable_ofComplex_chart : Measurable UpperHalfPlane.ofComplex := by
  classical
  let U : Set ℂ := {w | 0 < w.im}
  have hU : MeasurableSet U := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hp : ContinuousOn UpperHalfPlane.ofComplex U := by
    intro w hw
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hw).continuousAt.continuousWithinAt
  have hm := hp.measurable_piecewise
    (continuous_const (y := UpperHalfPlane.ofComplex 0)).continuousOn hU
  have he : U.piecewise UpperHalfPlane.ofComplex (fun _ => UpperHalfPlane.ofComplex 0) =
      UpperHalfPlane.ofComplex := by
    funext w
    by_cases hw : w ∈ U
    · exact Set.piecewise_eq_of_mem U _ _ hw
    · rw [Set.piecewise_eq_of_notMem U _ _ hw]
      exact (UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos (not_lt.mp hw) (by simp)).symm
  rwa [he] at hm

noncomputable def coordinateL2Lift {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (p : ℝ × ℝ) : ℂ :=
  surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)

lemma coordinateL2Lift_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : Measurable (coordinateL2Lift u) :=
  (surfaceL2Lift_measurable u).comp (measurable_ofComplex_chart.comp
    (Complex.measurableEquivRealProd.symm.measurable))

lemma integrable_coordinateAreaIntegrand_rectangle {f : UpperHalfPlane → ℂ} {b B : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B})) :
    Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc b B))) := by
  let D : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B}
  have hD : MeasurableSet D := measurableSet_standardStrip.inter
    (((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)).measurableSet)
  have hc := (integrableOn_hyperbolic_iff_complex f D hD).mp hf
  have he : ((↑) : UpperHalfPlane → ℂ) '' D =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ (Icc b B ∩ Ioi 0)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, hz.2, z.im_pos⟩
    · intro hw
      exact ⟨⟨w, hw.2.2⟩, ⟨hw.1, hw.2.1⟩, rfl⟩
  rw [he] at hc
  have heF : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← heF] at hc
  have hh := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mp hc
  change Integrable (coordinateAreaIntegrand f)
    (volume.restrict (Ico (0 : ℝ) 1 ×ˢ (Icc b B ∩ Ioi 0))) at hh
  have hsub : Icc b B ⊆ Ioi (0 : ℝ) := fun _ hy => hb.trans_le hy.1
  rw [inter_eq_left.mpr hsub] at hh
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using hh

lemma coordinateL2Lift_integrable_sq_rectangle {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b B : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => ‖coordinateL2Lift u p‖ ^ 2)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc b B))) := by
  let D : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B}
  have hD : MeasurableSet D := measurableSet_standardStrip.inter
    (((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)).measurableSet)
  have hi : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) D :=
    (surfaceL2Lift_integrable_sq_highStrip hN u hb).mono_set (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hweight : IntegrableOn (fun z => z.im ^ 2 * ‖surfaceL2Lift u z‖ ^ 2) D := by
    apply hi.bdd_mul (UpperHalfPlane.continuous_im.pow 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ z.im_pos.le hz.2.2 2
  have hcomplex : IntegrableOn (fun z => ((z.im ^ 2 * ‖surfaceL2Lift u z‖ ^ 2 : ℝ) : ℂ)) D :=
    Complex.ofRealCLM.integrable_comp hweight
  have hc := integrable_coordinateAreaIntegrand_rectangle hb hcomplex
  have hr := hc.re
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hr ⊢
  apply IntegrableOn.congr_fun hr _ (measurableSet_Ico.prod measurableSet_Icc)
  intro p hp
  have hy : 0 < p.2 := hb.trans_le hp.2.1
  have him : (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
    rfl
  change ((1 / p.2 ^ 2 : ℝ) •
    (((UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im ^ 2 *
      ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.smul_re, Complex.ofReal_re, him]
  change (1 / p.2 ^ 2 : ℝ) * (p.2 ^ 2 *
    ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) =
      ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2
  field_simp

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LiftFourierL2.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

lemma heightFourierCoefficient_eq_fourierCoeffOn (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) :
    heightFourierCoefficient F n y =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  unfold heightFourierCoefficient
  congr 1
  funext x
  rw [fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one, smul_eq_mul, phase]
  rw [mul_comm]
  congr 1
  congr 1
  ring

lemma surfaceL2Lift_fourier_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    Measurable (heightFourierCoefficient (surfaceL2Lift u) n) := by
  have hm : Measurable (fun p : ℝ × ℝ => coordinateL2Lift u p * phase (-n) p.1) :=
    (coordinateL2Lift_measurable u).mul ((phase_continuous (-n)).measurable.comp measurable_fst)
  have hi := hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ico (0 : ℝ) 1))
  have he : (fun y : ℝ => ∫ x in Ico (0 : ℝ) 1, coordinateL2Lift u (x, y) * phase (-n) x) =
      heightFourierCoefficient (surfaceL2Lift u) n := by
    funext y
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  rw [he] at hi
  exact hi.measurable

lemma norm_heightFourierCoefficient_sq_le (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ)
    (hf : MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) 2 (volume.restrict (Ico (0 : ℝ) 1))) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤
      ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
  rw [restrict_Ico_eq_restrict_Ioc] at hf
  have hs := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hf
  have hn := hs.summable.le_tsum n (fun m _ => sq_nonneg _)
  rw [hs.tsum_eq] at hn
  rw [heightFourierCoefficient_eq_fourierCoeffOn]
  simpa only [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ico_eq_integral_Ioc] using hn

lemma surfaceL2Lift_fourier_memLp_interval {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b B : ℝ} (hb : 0 < b) :
    MemLp (heightFourierCoefficient (surfaceL2Lift u) n) 2 (volume.restrict (Icc b B)) := by
  have hcoord := coordinateL2Lift_integrable_sq_rectangle hN u (B := B) hb
  have hslices : ∀ᵐ y ∂volume.restrict (Icc b B),
      MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
        2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    filter_upwards [hcoord.prod_left_ae] with y hy
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr hy
    exact ((coordinateL2Lift_measurable u).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (heightFourierCoefficient (surfaceL2Lift u) n)
      (volume.restrict (Icc b B)) := (surfaceL2Lift_fourier_measurable u n).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hcoord.integral_prod_right.mono' (hm.norm.pow 2)
  filter_upwards [hslices] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_heightFourierCoefficient_sq_le (surfaceL2Lift u) n y hy

lemma surfaceL2Lift_fourier_locallyIntegrableOn {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    LocallyIntegrableOn (heightFourierCoefficient (surfaceL2Lift u) n) (Ioi (0 : ℝ)) := by
  intro y hy
  change 0 < y at hy
  refine ⟨Icc (y / 2) (y + 1), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  · exact (surfaceL2Lift_fourier_memLp_interval hN u n (show 0 < y / 2 by linarith)).integrable (by norm_num)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/SpectralProbe/LpUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate Pointwise

theorem integrable_and_unfold_of_strip {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {F : UpperHalfPlane → ℂ} (hFm : Measurable F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (hstrip : IntegrableOn (fun z => seed n φ z * F z) standardStrip) :
    IntegrableOn (fun z => series N n φ z * F z) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, series N n φ z * F z) =
        ∫ z in standardStrip, seed n φ z * F z := by
  let f : UpperHalfPlane → ℂ := fun z => seed n φ z * F z
  have hperiodic := seed_mul_invariant_infinity n φ F (invariant_effective_of_gamma hF)
  have hwhole : IntegrableOn f (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (fun z => term n φ q z * F z) (congruenceDomain N) := by
    have hp : IntegrableOn f (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : (fun z => term n φ q z * F z) = f ∘ (cuspRepresentative q • ·) :=
      funext (term_mul_cuspRepresentative n φ F hF q)
    rw [he]
    exact hh
  have hsumPieces := (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖term n φ q z * F z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖f z‖ := by
    simp_rw [term_mul_cuspRepresentative n φ F hF q]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N => ∫ z in congruenceDomain N, ‖term n φ q z * F z‖) := by
    simp_rw [hnorm]
    exact hsumPieces
  refine ⟨?_, ?_⟩
  · apply integrable_series_mul_of_absolute n φ F _ _ hterm hsum
    exact ((series_continuous hN n hφ hb hcut).measurable.mul hFm).aestronglyMeasurable
  · rw [integral_series_mul n φ F hF _ hterm hsum]
    simp_rw [← cuspRepresentative_smul_set]
    calc
      _ = ∫ z in unfoldedDomain N, f z :=
        (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
      _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
        (isFundamentalDomain_standardStrip N) hperiodic

theorem memLp_seed_standardStrip (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (seed n φ) 2 (volume.restrict standardStrip) := by
  have hc : IntegrableOn (fun z => ((‖seed n φ z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
    apply PoincareBound.integrableOn_standardStrip_of_heightSupport
      (Complex.continuous_ofReal.comp ((seed_continuous n hφ).norm.pow 2)) hb
    intro z hz
    have hφnz : φ z.im ≠ 0 := by
      intro h
      exact hz (by simp [seed, h])
    exact hcut z.im hφnz
  have hr : IntegrableOn (fun z => ‖seed n φ z‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hc.re
  exact (memLp_two_iff_integrable_sq_norm (seed_continuous n hφ).aestronglyMeasurable).mpr hr

theorem integrable_seed_times_surfaceL2Lift {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => seed n φ z * conj (surfaceL2Lift u z)) standardStrip := by
  have hs : MemLp (seed n φ) 2 (volume.restrict (highStrip b)) :=
    (memLp_seed_standardStrip n hφ hb hcut).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hstar : MemLp (fun z => conj (surfaceL2Lift u z)) 2 (volume.restrict (highStrip b)) :=
    (surfaceL2Lift_memLp_highStrip hN u hb).star
  have hi : IntegrableOn (fun z => seed n φ z * conj (surfaceL2Lift u z)) (highStrip b) := by
    change Integrable (fun z => seed n φ z * conj (surfaceL2Lift u z)) (volume.restrict (highStrip b))
    exact hs.integrable_mul hstar
  apply hi.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  have hφzero : φ z.im = 0 := by
    by_contra h
    exact hz.2 ⟨hz.1, (hcut z.im h).1⟩
  simp only [seed, hφzero, zero_mul]

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/ProfilePairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

def realProbeAverage (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), probeR (s / u) * k s / s

lemma sqrtProfile_pairing_integrand (k : ℝ → ℝ) (ρ : ℂ) (a u : ℝ)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) •
        (sqrtProfile (scaledProbe u) a y * conj ((Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ))) =
      conj ρ * ((probeR (a * y / u) * k (a * y) / y : ℝ) : ℂ) := by
  have hreal : (1 / y ^ 2) * Real.sqrt y * Real.sqrt y * probeR (a * y / u) * k (a * y) =
      probeR (a * y / u) * k (a * y) / y := by
    calc
      _ = Real.sqrt y ^ 2 * probeR (a * y / u) * k (a * y) / y ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hy.le]; field_simp
  calc
    _ = conj ρ * (((1 / y ^ 2) * Real.sqrt y * Real.sqrt y * probeR (a * y / u) * k (a * y) : ℝ) : ℂ) := by
      simp only [sqrtProfile, scaledProbe, probe, map_mul, Complex.conj_ofReal, Algebra.smul_def]
      push_cast
      ring_nf <;> ac_rfl
    _ = _ := by rw [hreal]

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/LpPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

theorem surfaceL2_inner_poincare_eq_height {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift u) n y)) := by
  have hstrip := integrable_seed_times_surfaceL2Lift hN u n hφ hb hcut
  rw [L2.inner_def]
  calc
    _ = ∫ q : CongruenceSurface N, seriesOnSurface N n φ q * conj (surfaceL2MeasurableRep u q)
        ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [surfaceL2MeasurableRep_ae u,
        (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with q hq hP
      change (poincareL2 hN n hφ hb hcut) q = seriesOnSurface N n φ q at hP
      rw [RCLike.inner_apply, hq, hP]
    _ = ∫ z in congruenceDomain N, series N n φ z * conj (surfaceL2Lift u z) := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      have hm : Measurable (fun q => seriesOnSurface N n φ q * conj (surfaceL2MeasurableRep u q)) :=
        (measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)).mul
          (Complex.continuous_conj.measurable.comp (surfaceL2MeasurableRep_measurable u))
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (surfaceL2Lift u z) :=
      (integrable_and_unfold_of_strip hN n hφ hb (fun y hy => (hcut y hy).1)
        (Complex.continuous_conj.measurable.comp (surfaceL2Lift_measurable u))
        (fun g z => congrArg conj (invariant_gamma_of_effective (surfaceL2Lift_invariant u) g z)) hstrip).2
    _ = _ := by
      rw [integral_standardStrip_eq_iterated hstrip]
      exact setIntegral_congr_fun measurableSet_Ioi
        (fun y hy => integral_seed_pairing_horizontal n φ (surfaceL2Lift u) hy)

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/MaassPoincare/WeakFourierODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integrable_liftFourier_height_product {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {ψ : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hψ : ContinuousOn ψ (Icc b B)) (hcut : ∀ y, ψ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => ψ y * conj (heightFourierCoefficient (surfaceL2Lift u) n y)) (Ioi (0 : ℝ)) := by
  have hc : IntegrableOn (heightFourierCoefficient (surfaceL2Lift u) n) (Icc b B) :=
    (surfaceL2Lift_fourier_memLp_interval hN u n hb).integrable (by norm_num)
  have hcstar : IntegrableOn (fun y => conj (heightFourierCoefficient (surfaceL2Lift u) n y)) (Icc b B) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hc
  have hh := IntegrableOn.continuousOn_mul hψ hcstar isCompact_Icc
  apply hh.of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro y ⟨_, hy⟩
  have hzero : ψ y = 0 := by
    by_contra hn
    exact hy (hcut y hn)
  simp only [hzero, zero_mul]

lemma surfaceEigenvector_poincare_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u.val (laplacianSeedL2 hN n hφ hb hcut) =
      (r : ℂ) * inner ℂ u.val (poincareL2 hN n hφ.continuous hb hcut) := by
  have hg := poincare_mem_surfaceLaplacian_graph hN n hφ hb hcut
  have hp : poincareL2 hN n hφ.continuous hb hcut ∈ (surfaceLaplacian hN).domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨poincareL2 hN n hφ.continuous hb hcut, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN n hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [heig, hAp, inner_smul_left] at hh
  simpa only [Complex.conj_ofReal] using hh.symm

lemma surfaceEigenvector_height_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y))) =
      (r : ℂ) * ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y)) := by
  have hh := surfaceEigenvector_poincare_test hN u r heig n hφ hb hcut
  change inner ℂ u.val (poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy)) = _ at hh
  rwa [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u.val n
      (laplacianHeight_contDiff n hφ).continuous hb (fun _ hy => laplacianHeight_support n φ hcut hy),
    SpectralProbe.surfaceL2_inner_poincare_eq_height hN u.val n hφ.continuous hb hcut] at hh

lemma surfaceEigenvector_fourier_weakODE_conj {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
      conj (heightFourierCoefficient (surfaceL2Lift u.val) n y)) =
      ∫ y in Ioi (0 : ℝ),
        ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * φ y) *
          conj (heightFourierCoefficient (surfaceL2Lift u.val) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  have hi0 : IntegrableOn (fun y => ((k : ℂ) * φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (continuous_const.mul hφ.continuous).continuousOn
      (fun y hy => hcut y (right_ne_zero_of_mul hy))
  have hi2 : IntegrableOn (fun y => iteratedDeriv 2 φ y * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (contDiff_iteratedDeriv_two hφ).continuous.continuousOn
      (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have hquot : ContinuousOn (fun y : ℝ => r / y ^ 2) (Icc b B) := by
    apply continuousOn_const.div (continuous_id.pow 2).continuousOn
    intro y hy
    exact pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1))
  have hir : IntegrableOn (fun y => (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      ((Complex.continuous_ofReal.comp_continuousOn hquot).mul hφ.continuous.continuousOn)
      (fun y hy => hcut y (right_ne_zero_of_mul hy))
  have heL : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y))) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * φ y) * conj (c y)) -
        (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (c y)) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y)) = _
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, k]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  have heR : (r : ℂ) * (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (c y))) =
      ∫ y in Ioi (0 : ℝ), (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  have hh := surfaceEigenvector_height_test hN u r heig n hφ hb hcut
  change (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y))) = _ at hh
  rw [heL, heR] at hh
  have htarget : (∫ y in Ioi (0 : ℝ),
        ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * φ y) * conj (c y)) -
        (∫ y in Ioi (0 : ℝ), (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) := by
    rw [← integral_sub hi0 hir]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.ofReal_sub, k]
    ring
  rw [htarget]
  linear_combination -hh

lemma iteratedDeriv_two_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => (φ x : ℂ)) y = ((iteratedDeriv 2 φ y : ℝ) : ℂ) := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hd : deriv (fun x : ℝ => (φ x : ℂ)) = fun x => ((deriv φ x : ℝ) : ℂ) := by
    funext x
    exact ((hφ.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv
  have hreal : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [iteratedDeriv_two_eq, hd, hreal]
  exact ((hdφ.differentiable (by simp) y).hasDerivAt.ofReal_comp).deriv

lemma surfaceEigenvector_fourier_weakODE {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
      ∫ y : ℝ, φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) *
          heightFourierCoefficient (surfaceL2Lift u.val) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, (φ y : ℂ) ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    exact hcut y (Complex.ofReal_ne_zero.mp hy)
  have hh := surfaceEigenvector_fourier_weakODE_conj hN u r heig n hΦ hb hΦcut
  simp_rw [iteratedDeriv_two_ofReal hφ] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  rw [← integral_conj, ← integral_conj] at hc
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y • c y) =
      ∫ y in Ioi (0 : ℝ), φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) * c y) := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), ((iteratedDeriv 2 φ y : ℝ) : ℂ) * c y := by
        simp only [Complex.real_smul]
      _ = ∫ y in Ioi (0 : ℝ),
          ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * (φ y : ℂ)) * c y := hc
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [Complex.real_smul]
        ring
  have hdercut : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
    exact real_deriv_support_height_interval (deriv φ)
      (fun _ h => real_deriv_support_height_interval φ hcut h) hy
  rw [setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hdercut y (left_ne_zero_of_smul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))] at hp
  exact hp

lemma surfaceEigenvector_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ))) * c y := by
  have hV : ContinuousOn (fun y : ℝ =>
      (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)))) (Ioi (0 : ℝ)) := by
    have hquot : ContinuousOn (fun y : ℝ => r / y ^ 2) (Ioi (0 : ℝ)) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hquot)
  apply exists_contDiff_two_rep_of_weak_ode
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n) hV
  intro φ hφ hcut
  obtain ⟨b, B, hb, hcut⟩ := hcut
  exact surfaceEigenvector_fourier_weakODE hN u r heig n hφ hb hcut

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/KuznetsovRadial/SpectralPackets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate


namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dominatingOrbit_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hTu : scalarMeasure R hR (T u) ≤ ν) :
    dominatingOrbit R hR (T u) hTu =
      (T.restrictScalars ℝ).comp (dominatingOrbit R hR u hu) := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (T u) hTu : Lp ℝ 2 ν → H) =
      (fun f => T (dominatingOrbit R hR u hu f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (T u) hTu).continuous
    · exact T.continuous.comp (dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      have hm : cfcHom hR f * T = T * cfcHom hR f :=
        (hR.commute_cfcHom hR hRT f).eq
      exact congrArg (fun S : H →L[ℂ] H => S u) hm
  exact congrFun heq

theorem boundedBorelCalculus_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f (T u) = T (boundedBorelCalculus R hR f u) := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (T u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hTu : scalarMeasure R hR (T u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun S : Lp ℝ 2 ν →L[ℝ] H => S ((f.memLp ν).toLp f))
    (dominatingOrbit_commuting R hR T hRT u hu hTu)
  simp only [ContinuousLinearMap.comp_apply, dominatingOrbit_bounded] at he
  exact he

theorem realProjection_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T) (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    realProjection R hR B hB (T u) = T (realProjection R hR B hB u) := by
  exact boundedBorelCalculus_commuting R hR T hRT
    (.indicator (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)) u

theorem spectral_parameter_resolvent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (f g : BoundedBorelFunction ℝ)
    (hfg : ∀ r, g r = r * f r) (u : H) :
    R (realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction g) u) =
      realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction f) u -
        R (realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction f) u) := by
  let μ := scalarMeasure R hR u
  let c : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  let F := (MaassPoincare.surfaceParameterFunction f).restrictSpectrum R
  let G := (MaassPoincare.surfaceParameterFunction g).restrictSpectrum R
  let fLp : Lp ℝ 2 μ := (F.memLp μ).toLp F
  let gLp : Lp ℝ 2 μ := (G.memLp μ).toLp G
  have hmul : continuousMultiplier μ c gLp = fLp - continuousMultiplier μ c fLp := by
    apply Lp.ext
    filter_upwards [continuousMultiplier_coeFn μ c gLp,
      continuousMultiplier_coeFn μ c fLp, (F.memLp μ).coeFn_toLp,
      (G.memLp μ).coeFn_toLp, Lp.coeFn_sub fLp (continuousMultiplier μ c fLp),
      scalarMeasure_ae_ne_zero R hR hinj u] with t hG hF hf hg hsub ht
    rw [hG, hsub]
    dsimp only [Pi.sub_apply]
    rw [hF, show fLp t = F t from hf, show gLp t = G t from hg]
    change (t : ℝ) * g (operatorParameter t) = f (operatorParameter t) -
      (t : ℝ) * f (operatorParameter t)
    rw [hfg]
    unfold operatorParameter
    field_simp [ht]
  have hi := congrArg (cyclicIsometry R hR u) hmul
  rw [map_sub, cyclicIsometry_multiplier, cyclicIsometry_multiplier, cfcHom_id] at hi
  exact hi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem spectral_packet_graph (D : HilbertResolvent.EnergyEmbedding H V)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r) (u : H) :
    (realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
        (surfaceParameterFunction f) u,
      realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
        (surfaceParameterFunction g) u) ∈ D.operator.graph := by
  let F := realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
    (surfaceParameterFunction f) u
  let G := realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
    (surfaceParameterFunction g) u
  have hR : D.resolvent G = F - D.resolvent F :=
    spectral_parameter_resolvent D.resolvent D.resolvent_isSelfAdjoint D.resolvent_injective f g hfg u
  have hRF : D.resolvent (F + G) = F := by rw [map_add, hR]; abel
  have hdom : F ∈ D.operator.domain := ⟨F + G, hRF⟩
  apply (LinearPMap.image_iff hdom).mp
  apply D.resolvent_injective
  have hc := D.operator_coordinates ⟨F, hdom⟩
  change D.resolvent (D.operator ⟨F, hdom⟩ + F) = F at hc
  rw [map_add] at hc
  change D.resolvent G = D.resolvent (D.operator ⟨F, hdom⟩)
  rw [hR]
  exact (eq_sub_iff_add_eq.mpr hc).symm

end Abstract

theorem surfaceBorelCalculus_commuting {N : ℕ} (hN : 0 < N)
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N))
    (hRT : Commute (surfaceResolvent hN) T) (f : BoundedBorelFunction ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN f (T u) = T (surfaceBorelCalculus hN f u) :=
  boundedBorelCalculus_commuting _ _ T hRT _ u

theorem surfaceSpectralProjection_commuting {N : ℕ} (hN : 0 < N)
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N))
    (hRT : Commute (surfaceResolvent hN) T) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (T u) = T (surfaceSpectralProjection hN B hB u) :=
  realProjection_commuting _ _ T hRT (operatorParameter ⁻¹' B)
    (hB.preimage operatorParameter_measurable) u

def spectralBand (T : ℝ) : BoundedBorelFunction ℝ :=
  .indicator (Icc 0 T) measurableSet_Icc

def spectralBandMoment (T : ℝ) : BoundedBorelFunction ℝ where
  toFun := (Icc 0 T).indicator (fun r => r)
  measurable := measurable_id.indicator measurableSet_Icc
  bound := Real.nnabs T
  norm_le r := by
    by_cases hr : r ∈ Icc 0 T
    · simp only [Set.indicator_of_mem hr, Real.coe_nnabs, Real.norm_eq_abs]
      exact (abs_of_nonneg hr.1).symm ▸ (hr.2.trans (le_abs_self T))
    · simp only [Set.indicator_of_notMem hr, norm_zero]
      exact (Real.nnabs T).property

lemma spectralBandMoment_eq (T r : ℝ) : spectralBandMoment T r = r * spectralBand T r := by
  by_cases hr : r ∈ Icc 0 T <;> simp [spectralBandMoment, spectralBand,
    BoundedBorelFunction.indicator, Set.indicator, hr]

theorem surface_packet_graph {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceBorelCalculus hN f u, surfaceBorelCalculus hN g u) ∈ (surfaceLaplacian hN).graph :=
  spectral_packet_graph (surfaceEnergyEmbedding hN) f g hfg u

theorem surface_domain_height_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y))) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y)) := by
  have hg := poincare_mem_surfaceLaplacian_graph hN n hφ hb hcut
  have hp := LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨_, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN n hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [hAp] at hh
  change inner ℂ (surfaceLaplacian hN u) (poincareL2 hN n hφ.continuous hb hcut) =
    inner ℂ u.val (poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
      (fun _ hy => laplacianHeight_support n φ hcut hy)) at hh
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN _ n hφ.continuous hb hcut,
    SpectralProbe.surfaceL2_inner_poincare_eq_height hN _ n
      (laplacianHeight_contDiff n hφ).continuous hb
      (fun _ hy => laplacianHeight_support n φ hcut hy)] at hh
  exact hh.symm

theorem surface_domain_fourier_weakODE {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
      ∫ y : ℝ, φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) *
            heightFourierCoefficient (surfaceL2Lift u.val) n y -
          (1 / y ^ 2 : ℝ) •
            heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  let d := heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let Φ : ℝ → ℂ := fun y => (φ y : ℂ)
  have hΦ : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, Φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hi0 : IntegrableOn (fun y => ((k : ℂ) * Φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (continuous_const.mul hΦ.continuous).continuousOn
      (fun y hy => hΦcut y (right_ne_zero_of_mul hy))
  have hi2 : IntegrableOn (fun y => iteratedDeriv 2 Φ y * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (contDiff_iteratedDeriv_two hΦ).continuous.continuousOn
      (fun _ hy => secondDeriv_support_height_interval Φ hΦcut hy)
  have hiD : IntegrableOn (fun y => (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y)) (Ioi (0 : ℝ)) := by
    have hq : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Icc b B) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1)))
    exact integrable_liftFourier_height_product hN (surfaceLaplacian hN u) n hb
      ((Complex.continuous_ofReal.comp_continuousOn hq).mul hΦ.continuous.continuousOn)
      (fun y hy => hΦcut y (right_ne_zero_of_mul hy))
  have hL : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n Φ y * conj (c y))) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * Φ y) * conj (c y)) -
        ∫ y in Ioi (0 : ℝ), iteratedDeriv 2 Φ y * conj (c y) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, k]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  have hR : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (Φ y * conj (d y))) =
      ∫ y in Ioi (0 : ℝ), (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.real_smul]
    ring
  have hh := surface_domain_height_test hN u n hΦ hb hΦcut
  change (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n Φ y * conj (c y))) =
    ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (Φ y * conj (d y)) at hh
  rw [hL, hR] at hh
  have hc : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 Φ y * conj (c y)) =
      ∫ y in Ioi (0 : ℝ), ((k : ℂ) * Φ y) * conj (c y) -
        (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y) := by
    rw [integral_sub hi0 hiD]
    linear_combination -hh
  dsimp only [Φ] at hc
  simp_rw [iteratedDeriv_two_ofReal hφ] at hc
  have ht := congrArg (starRingEnd ℂ) hc
  rw [← integral_conj, ← integral_conj] at ht
  simp only [map_sub, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at ht
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y • c y) =
      ∫ y in Ioi (0 : ℝ), φ y • ((k : ℂ) * c y - (1 / y ^ 2 : ℝ) • d y) := by
    simpa only [Φ, Complex.real_smul, mul_sub, mul_left_comm, mul_assoc] using ht
  have hdercut : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
    exact real_deriv_support_height_interval (deriv φ)
      (fun _ h => real_deriv_support_height_interval φ hcut h) hy
  rw [setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hdercut y (left_ne_zero_of_smul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))] at hp
  exact hp

lemma surfaceBorelCalculus_band {N : ℕ} (hN : 0 < N) (T : ℝ) :
    surfaceBorelCalculus hN (spectralBand T) =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  rfl

theorem surface_band_graph {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u,
      surfaceBorelCalculus hN (spectralBandMoment T) u) ∈ (surfaceLaplacian hN).graph := by
  rw [← surfaceBorelCalculus_band]
  exact surface_packet_graph hN (spectralBand T) (spectralBandMoment T)
    (spectralBandMoment_eq T) u

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/MaassPoincare/FourierODE/Growth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

lemma exists_norm_le_unit_integral {c : ℝ → ℂ} {a : ℝ}
    (hc : ContinuousOn c (Icc a (a + 1))) :
    ∃ t ∈ Icc a (a + 1), ‖c t‖ ≤ ∫ x in a..a + 1, ‖c x‖ := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a (a + 1)).Nonempty from ⟨a, by constructor <;> linarith⟩) hc.norm
  refine ⟨t, ht, ?_⟩
  have hI := intervalIntegral.integral_mono_on (by linarith : a ≤ a + 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖c t‖) volume a (a + 1))
    (hc.norm.intervalIntegrable_of_Icc (by linarith)) (fun x hx => hmin hx)
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hI

theorem ode_local_cauchy_bound {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi 0))
    {y C : ℝ} (hy : 0 < y) (hC : 0 ≤ C)
    (hdd : ∀ t ∈ Icc y (y + 3), ‖deriv (deriv c) t‖ ≤ C * ‖c t‖) :
    ‖c y‖ + ‖deriv c y‖ ≤ (5 + 7 * C) * (∫ t in y..y + 3, ‖c t‖) := by
  let J : ℝ := ∫ t in y..y + 3, ‖c t‖
  have hpos {t : ℝ} (ht : t ∈ Icc y (y + 3)) : 0 < t := hy.trans_le ht.1
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) :=
    hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddc : ContDiffOn ℝ 0 (deriv (deriv c)) (Ioi 0) :=
    hdc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hc0 : ContinuousOn c (Icc y (y + 3)) := hc.continuousOn.mono (fun _ h => hpos h)
  have hc1 : ContinuousOn (deriv c) (Icc y (y + 3)) := hdc.continuousOn.mono (fun _ h => hpos h)
  have hc2 : ContinuousOn (deriv (deriv c)) (Icc y (y + 3)) := hddc.continuousOn.mono (fun _ h => hpos h)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hsub {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      uIcc a b ⊆ Icc y (y + 3) := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.1 hb.2
  have hFTC {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      (∫ t in a..b, deriv c t) = c b - c a := by
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht => (hc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub ha hb hab ht)))).differentiableAt (by norm_num))
      (hc1.mono (hsub ha hb hab)).intervalIntegrable
  have hvar {t : ℝ} (ht : t ∈ Icc y (y + 3)) : ‖deriv c t - deriv c y‖ ≤ C * J := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hI := intervalIntegral.integral_deriv_eq_sub
      (fun x hx => (hdc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub hyy ht ht.1 hx)))).differentiableAt (by norm_num))
      (hc2.mono (hsub hyy ht ht.1)).intervalIntegrable
    rw [← hI]
    calc
      _ ≤ ∫ x in y..t, ‖deriv (deriv c) x‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ x in y..t, C * ‖c x‖ := by
        apply intervalIntegral.integral_mono_on ht.1
          (hc2.norm.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
          ((continuousOn_const.mul hc0.norm).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        intro x hx
        exact hdd x ⟨hx.1, hx.2.trans ht.2⟩
      _ = C * (∫ x in y..t, ‖c x‖) := intervalIntegral.integral_const_mul C _
      _ ≤ C * J := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith))) hC
  obtain ⟨a, ha, hca⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc y (y + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc le_rfl (by linarith)))
  obtain ⟨b, hb, hcb⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc (y + 2) (y + 2 + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc (by linarith) (by linarith)))
  have ha' : a ∈ Icc y (y + 3) := ⟨ha.1, by linarith [ha.2]⟩
  have hb' : b ∈ Icc y (y + 3) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hgap : 1 ≤ b - a := by linarith [ha.2, hb.1]
  have hgap3 : b - a ≤ 3 := by linarith [ha'.1, hb'.2]
  have hcaJ : ‖c a‖ ≤ J := hca.trans
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hcbJ : ‖c b‖ ≤ J := hcb.trans
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hder : ‖deriv c y‖ ≤ (2 + 3 * C) * J := by
    have hErr : ‖∫ t in a..b, deriv c t - deriv c y‖ ≤ C * J * (b - a) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => hvar (hsub ha' hb' hab (uIoc_subset_uIcc ht)))
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
    have hEq : (b - a : ℝ) • deriv c y = (c b - c a) - ∫ t in a..b, deriv c t - deriv c y := by
      rw [intervalIntegral.integral_sub (hc1.mono (hsub ha' hb' hab)).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, hFTC ha' hb' hab]
      abel
    have hbound : (b - a) * ‖deriv c y‖ ≤ 2 * J + C * J * (b - a) := by
      calc
        _ = ‖(b - a : ℝ) • deriv c y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ ‖c b - c a‖ + ‖∫ t in a..b, deriv c t - deriv c y‖ := hEq ▸ norm_sub_le _ _
        _ ≤ (‖c b‖ + ‖c a‖) + C * J * (b - a) := add_le_add (norm_sub_le _ _) hErr
        _ ≤ 2 * J + C * J * (b - a) := by linarith
    have hCJ : 0 ≤ C * J := mul_nonneg hC hJ
    nlinarith [mul_le_mul_of_nonneg_left hgap3 hCJ,
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (deriv c y))]
  have hvalue : ‖c y‖ ≤ (3 + 4 * C) * J := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hlocal : ∀ t ∈ uIoc y a, ‖deriv c t‖ ≤ (2 + 3 * C) * J + C * J := by
      intro t ht
      have hh := hvar (hsub hyy ha' ha.1 (uIoc_subset_uIcc ht))
      calc
        _ ≤ ‖deriv c t - deriv c y‖ + ‖deriv c y‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hlocal
    rw [hFTC hyy ha' ha.1] at hI
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at hI
    have h1 : a - y ≤ 1 := by linarith [ha.2]
    have hnonneg : 0 ≤ (2 + 3 * C) * J + C * J := by positivity
    have hbound := mul_le_mul_of_nonneg_left h1 hnonneg
    have hh : ‖c y‖ ≤ ‖c a‖ + ‖c a - c y‖ := by
      exact norm_le_norm_add_norm_sub (c a) (c y)
    nlinarith
  nlinarith

lemma local_norm_integral_le_weighted_square_mass {c : ℝ → ℂ}
    {Y y : ℝ} (hy : 1 ≤ y) (hYy : Y ≤ y)
    (hc : ContinuousOn c (Icc y (y + 3)))
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    (∫ t in y..y + 3, ‖c t‖) ≤
      (y + 3) * (3 + ∫ t in Ici Y, ‖c t / (t : ℂ)‖ ^ 2) := by
  let w : ℝ → ℝ := fun t => ‖c t / (t : ℂ)‖ ^ 2
  have hwy : IntervalIntegrable w volume y (y + 3) :=
    (hL2.mono_set (show uIcc y (y + 3) ⊆ Ici Y by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      exact hYy.trans ht.1)).intervalIntegrable
  have hnonneg : ∀ t, 0 ≤ w t := fun _ => sq_nonneg _
  have hpoint : ∀ t ∈ Icc y (y + 3), ‖c t‖ ≤ (y + 3) * (1 + w t) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htpos)
    have he : ‖c t‖ = t * ‖c t / (t : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      field_simp
    have hz : ‖c t / (t : ℂ)‖ ≤ 1 + w t := by
      dsimp only [w]
      nlinarith [sq_nonneg (‖c t / (t : ℂ)‖ - 1 / 2)]
    calc
      _ = t * ‖c t / (t : ℂ)‖ := he
      _ ≤ (y + 3) * ‖c t / (t : ℂ)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by linarith)
  have hi := intervalIntegral.integral_mono_on (by linarith : y ≤ y + 3)
    (hc.norm.intervalIntegrable_of_Icc (by linarith))
    ((intervalIntegrable_const.add hwy).const_mul (y + 3)) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hwy, intervalIntegral.integral_const] at hi
  have hmass : (∫ t in y..y + 3, w t) ≤ ∫ t in Ici Y, w t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hL2 (ae_of_all _ hnonneg)
      (show Ioc y (y + 3) ⊆ Ici Y from fun t ht => hYy.trans ht.1.le).eventuallySubset
  have hi' : (∫ t in y..y + 3, ‖c t‖) ≤ (y + 3) * (3 + ∫ t in y..y + 3, w t) := by
    convert hi using 1
    norm_num
  have hmass' : 3 + (∫ t in y..y + 3, w t) ≤ 3 + ∫ t in Ici Y, w t := by linarith
  exact hi'.trans (mul_le_mul_of_nonneg_left hmass' (by linarith))

theorem ode_cauchy_linear_growth_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {Y C : ℝ} (hC : 0 ≤ C)
    (hdd : ∀ t, max Y 1 ≤ t → ‖deriv (deriv c) t‖ ≤ C * ‖c t‖)
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, max Y 1 ≤ y →
      ‖c y‖ + ‖deriv c y‖ ≤ D * (y + 3) := by
  let M := ∫ t in Ici Y, ‖c t / (t : ℂ)‖ ^ 2
  refine ⟨(5 + 7 * C) * (3 + M), by dsimp [M]; positivity, ?_⟩
  intro y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hyY : Y ≤ y := (le_max_left Y 1).trans hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlocal := ode_local_cauchy_bound hc hypos hC
    (fun t ht => hdd t (hy.trans ht.1))
  have hmass := local_norm_integral_le_weighted_square_mass hy1 hyY
    (hc.continuousOn.mono (fun t ht => hypos.trans_le ht.1)) hL2
  calc
    _ ≤ (5 + 7 * C) * (∫ t in y..y + 3, ‖c t‖) := hlocal
    _ ≤ (5 + 7 * C) * ((y + 3) * (3 + M)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

theorem physical_ode_linear_growth_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {Y a d : ℝ}
    (hODE : ∀ y, 0 < y → deriv (deriv c) y =
      (((a ^ 2 + d / y ^ 2 : ℝ) : ℂ)) * c y)
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, max Y 1 ≤ y →
      ‖c y‖ + ‖deriv c y‖ ≤ D * (y + 3) := by
  apply ode_cauchy_linear_growth_of_weighted_square_integrable hc
    (show 0 ≤ a ^ 2 + |d| by positivity) ?_ hL2
  intro y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hy2pos : 0 < y ^ 2 := sq_pos_of_pos hypos
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hq : |d| / y ^ 2 ≤ |d| := (div_le_iff₀ hy2pos).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy2 (abs_nonneg d))
  have hV : |a ^ 2 + d / y ^ 2| ≤ a ^ 2 + |d| := by
    calc
      _ ≤ |a ^ 2| + |d / y ^ 2| := abs_add_le _ _
      _ = a ^ 2 + |d| / y ^ 2 := by rw [abs_of_nonneg (sq_nonneg a), abs_div, abs_of_pos hy2pos]
      _ ≤ _ := by linarith
  rw [hODE y hypos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hV (norm_nonneg _)

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LiftFourierTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

lemma surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ := H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2)
  let c := heightFourierCoefficient (surfaceL2Lift u) n
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2)) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact surfaceL2Lift_integrable_sq_highStrip hN u hb
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have heval (x y : ℝ) (hy : 0 < y) :
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then (1 / y ^ 2 : ℝ) * ‖coordinateL2Lift u (x, y)‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    change (1 / y ^ 2 : ℝ) • (f (UpperHalfPlane.ofComplex ⟨x, y⟩) : ℂ) = _
    change (1 / y ^ 2 : ℝ) •
      ((if b ≤ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im then
        ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) = _
    rw [him]
    split_ifs <;> simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero, coordinateL2Lift]
  let g : ℝ → ℝ := fun y => if b ≤ y then
    (1 / y ^ 2 : ℝ) * ∫ x in Ico (0 : ℝ) 1, ‖coordinateL2Lift u (x, y)‖ ^ 2 else 0
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x y hy), integral_complex_ofReal]
    dsimp only [g]
    split_ifs
    · rw [← integral_const_mul]
    · simp only [integral_zero, Complex.ofReal_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  let w : ℝ → ℝ := fun y => (1 / y ^ 2 : ℝ) * ‖c y‖ ^ 2
  let q := (Ici b).indicator w
  have hw : Measurable w := by
    exact (measurable_const.div (measurable_id.pow_const 2)).mul ((surfaceL2Lift_fourier_measurable u n).norm.pow_const 2)
  have hdom : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖q y‖ ≤ g y := by
    filter_upwards [hcoord.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y hy hypos
    have hy0 : y ≠ 0 := ne_of_gt hypos
    have hqnonneg : 0 ≤ q y := by
      change 0 ≤ (if b ≤ y then (1 / y ^ 2 : ℝ) * ‖c y‖ ^ 2 else 0)
      split_ifs <;> positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hqnonneg]
    by_cases hby : b ≤ y
    · have hslice : Integrable (fun x : ℝ => (1 / y ^ 2 : ℝ) * ‖coordinateL2Lift u (x, y)‖ ^ 2)
          (volume.restrict (Ico (0 : ℝ) 1)) := by
        have hr := hy.re
        apply hr.congr
        filter_upwards [] with x
        rw [RCLike.re_to_complex, heval x y hypos]
        simp only [hby, ↓reduceIte, Complex.ofReal_re]
      have hsq : Integrable (fun x : ℝ => ‖coordinateL2Lift u (x, y)‖ ^ 2)
          (volume.restrict (Ico (0 : ℝ) 1)) := by
        convert hslice.const_mul (y ^ 2) using 1
        funext x
        field_simp
      have hmem : MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
          2 (volume.restrict (Ico (0 : ℝ) 1)) := by
        apply (memLp_two_iff_integrable_sq_norm ?_).mpr hsq
        exact ((coordinateL2Lift_measurable u).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      change (Ici b).indicator w y ≤ g y
      rw [Set.indicator_of_mem (show y ∈ Ici b from hby)]
      dsimp only [w, g]
      simp only [hby, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (norm_heightFourierCoefficient_sq_le (surfaceL2Lift u) n y hmem) (by positivity)
    · change (Ici b).indicator w y ≤ g y
      rw [Set.indicator_of_notMem (show y ∉ Ici b from hby)]
      dsimp only [g]
      simp only [hby, ↓reduceIte]
      exact le_rfl
  have hq : IntegrableOn q (Ioi (0 : ℝ)) :=
    hg.mono' (hw.indicator measurableSet_Ici).aestronglyMeasurable hdom
  have htail : IntegrableOn w (Ici b) := by
    change Integrable ((Ici b).indicator w) (volume.restrict (Ioi (0 : ℝ))) at hq
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (show Ici b ⊆ Ioi (0 : ℝ) from fun y hy => hb.trans_le hy)] at hq
    exact hq
  have heq : (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) = w := by
    funext y
    change ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2 =
      (1 / y ^ 2 : ℝ) * ‖heightFourierCoefficient (surfaceL2Lift u) n y‖ ^ 2
    have hn := norm_div (heightFourierCoefficient (surfaceL2Lift u) n y) (y : ℂ)
    have hn' : ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ =
        ‖heightFourierCoefficient (surfaceL2Lift u) n y‖ / |y| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using! hn
    rw [hn', div_pow, sq_abs]
    ring
  rw [heq]
  refine ⟨htail, ?_⟩
  have hqi : (∫ y in Ioi (0 : ℝ), q y) = ∫ y in Ici b, w y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator w y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (show Ici b ⊆ Ioi (0 : ℝ) from fun y hy => hb.trans_le hy)]
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ z in standardStrip, f z := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
      (integral_standardStrip_eq_iterated hfc).symm
  have hfi : (∫ z in standardStrip, f z) = ∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2 := by
    change (∫ z in standardStrip, H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2) z) = _
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  calc
    _ = ∫ y in Ioi (0 : ℝ), q y := hqi.symm
    _ ≤ ∫ y in Ioi (0 : ℝ), g y := integral_mono_ae hq hg
      (hdom.mono (fun y hy => (le_abs_self (q y)).trans hy))
    _ = ∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2 := hgi.trans hfi
    _ ≤ _ := surfaceL2Lift_highStrip_square_mass_le hN u hb

lemma surfaceL2Lift_fourier_integrable_quotient_sq {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) (Ici b) :=
  (surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le hN u n hb).1

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/SpectralProbe/ComplexPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

def complexProbeAverage (g : ℝ → ℂ) (k : ℝ → ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (1 / s : ℝ) • (g s * (k s : ℂ))

lemma complex_logIntegral_dilate (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F (a * y)) =
      ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F y := by
  have hpoint {y : ℝ} (hy : 0 < y) :
      (1 / y : ℝ) • F (a * y) = a • ((1 / (a * y) : ℝ) • F (a * y)) := by
    rw [smul_smul]
    congr 1
    field_simp
  calc
    _ = ∫ y in Ioi (0 : ℝ), a • ((1 / (a * y) : ℝ) • F (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hpoint hy)
    _ = a • ∫ y in Ioi (0 : ℝ), (1 / (a * y) : ℝ) • F (a * y) := integral_smul _ _
    _ = a • (a⁻¹ • ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F y) := by
      rw [integral_comp_mul_left_Ioi (fun y => (1 / y : ℝ) • F y) 0 ha]
      simp only [mul_zero]
    _ = _ := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma complex_sqrtProfile_pairing_integrand (g : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ) (a : ℝ)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) •
        (sqrtProfile g a y * conj ((Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ))) =
      conj ρ * ((1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) := by
  have hreal : Real.sqrt y ^ 2 / y ^ 2 = 1 / y := by rw [Real.sq_sqrt hy.le]; field_simp
  calc
    _ = conj ρ * ((Real.sqrt y ^ 2 / y ^ 2 : ℝ) : ℂ) * (g (a * y) * (k (a * y) : ℂ)) := by
      simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Algebra.smul_def]
      push_cast
      ring_nf <;> ac_rfl
    _ = _ := by rw [hreal]; simp only [Complex.real_smul]; ring

theorem complex_logProbe_pairing_of_ae (c : ℝ → ℂ) (g : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ)
    {a : ℝ} (ha : 0 < a)
    (hcoef : c =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ)) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile g a y * conj (c y))) =
      conj ρ * complexProbeAverage g k := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), conj ρ * ((1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) := by
      apply integral_congr_ae
      filter_upwards [hcoef, ae_restrict_mem measurableSet_Ioi] with y hy hypos
      rw [hy]
      exact complex_sqrtProfile_pairing_integrand g k ρ a hypos
    _ = conj ρ * (∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) :=
      integral_const_mul _ _
    _ = _ := by rw [complex_logIntegral_dilate (fun s => g s * (k s : ℂ)) ha]; rfl

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/ComplexSynthesis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/HolomorphicSieve/CoefficientBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare

def coefficientMass {N m : ℕ} (f : Forms N (m + 2)) (I : Finset ℕ) : ℝ :=
  ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 / (4 * Real.pi * n) ^ (m + 1)

lemma coefficientMass_gamma_bound {N m : ℕ} [NeZero N] (hN : 0 < N)
    (f : Forms N (m + 2)) (I : Finset ℕ) (hn : ∀ n ∈ I, 0 < n)
    {b : ℝ} (hb : 0 < b) (hab : ∀ n ∈ I, (4 * Real.pi * n) * b ≤ 1) :
    Real.exp (-1) * m.factorial * coefficientMass f I ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector f‖ ^ 2 := by
  have hpos (n : ℕ) (hnI : n ∈ I) : 0 < (4 * Real.pi * n : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hn n hnI)
  have hint (n : ℕ) (hnI : n ∈ I) :
      IntegrableOn (fun y : ℝ => ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y)))) (Ici b) :=
    (scaled_powerExp_integrable m (hpos n hnI) hb).const_mul _
  have hmass := weighted_highStrip_integrable_and_bound hN f hb
  have hheight := heightDensity_integrable_and_integral hb hmass.1
  calc
    _ = ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 *
        (Real.exp (-1) * m.factorial / (4 * Real.pi * n) ^ (m + 1)) := by
      unfold coefficientMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hnI
      ring
    _ ≤ ∑ n ∈ I, ∫ y in Ici b, ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y))) := by
      apply Finset.sum_le_sum
      intro n hnI
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (scaled_powerExp_tail_lower m (hpos n hnI) hb (hab n hnI)) (sq_nonneg _)
    _ = ∫ y in Ici b, ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y))) := (integral_finsetSum I hint).symm
    _ ≤ ∫ y in Ici b, heightDensity (weighted (m + 2) f) y := by
      apply integral_mono_ae (integrable_finsetSum I hint) hheight.1
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact finite_qCoefficient_height_le f I (hb.trans_le hy)
    _ = ∫ z in highStrip b, ‖weighted (m + 2) f z‖ ^ 2 := hheight.2
    _ ≤ _ := hmass.2

lemma coefficientMass_fixed_bound {N m : ℕ} [NeZero N] (hN : 0 < N)
    (f : Forms N (m + 2)) (I : Finset ℕ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (m.factorial : ℝ) * coefficientMass f I ≤
      400 * (1 + P / N) * ‖peterssonVector f‖ ^ 2 := by
  let b : ℝ := 1 / (8 * Real.pi * P)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hab (n : ℕ) (hnI : n ∈ I) : (4 * Real.pi * n) * b ≤ 1 := by
    dsimp only [b]
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [Real.pi_pos, hnP n hnI]
  have hh := coefficientMass_gamma_bound hN f I hn hb hab
  have he : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hx := mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le
  simp only [← mul_assoc] at hx
  rw [he, one_mul] at hx
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hgeom : 1 + Real.pi / ((N : ℝ) * b) ≤ 129 * (1 + P / N) := by
    have heq : Real.pi / ((N : ℝ) * b) = 8 * Real.pi ^ 2 * (P / N) := by
      dsimp only [b]
      field_simp
    rw [heq]
    have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have hq : 0 ≤ P / N := div_nonneg hP.le hNreal.le
    nlinarith
  calc
    _ ≤ Real.exp 1 * ((1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector f‖ ^ 2) := by simpa only [mul_assoc] using hx
    _ ≤ Real.exp 1 * (129 * (1 + P / N) * ‖peterssonVector f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)) (Real.exp_pos 1).le
    _ ≤ _ := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hq : 0 ≤ (1 + P / N) * ‖peterssonVector f‖ ^ 2 := by positivity
      nlinarith

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicSieve/Fixed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory MaassPoincare
open scoped ComplexConjugate

lemma peterssonLinear_norm_sum_sq {ι : Type*} {N k : ℕ} [NeZero N]
    (f : ι → Forms N k) (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (b : ι → ℂ) :
    ‖peterssonVector (∑ j ∈ J, b j • f j)‖ ^ 2 = ∑ j ∈ J, ‖b j‖ ^ 2 := by
  have hm : peterssonVector (∑ j ∈ J, b j • f j) = ∑ j ∈ J, b j • peterssonVector (f j) := by
    change peterssonLinear (∑ j ∈ J, b j • f j) = _
    rw [map_sum]
    simp only [map_smul, peterssonLinear]
    rfl
  rw [hm, norm_sq_eq_re_inner (𝕜 := ℂ), horth.inner_sum b b J]
  simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]

theorem fixed_holomorphic_large_sieve_factorial {ι : Type*} {N m : ℕ} [NeZero N]
    (hN : 0 < N) (f : ι → Forms N (m + 2))
    (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (m.factorial : ℝ) * ∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ ^ 2 ≤
      400 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hfact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hC : 0 ≤ 400 * (1 + P / N) / m.factorial := by positivity
  have hbound (b : ι → ℂ) :
      (∑ n ∈ I, ‖∑ j ∈ J, b j * normalizedCoefficient (f j) n‖ ^ 2) ≤
        (400 * (1 + P / N) / m.factorial) * ∑ j ∈ J, ‖b j‖ ^ 2 := by
    let F : Forms N (m + 2) := ∑ j ∈ J, b j • f j
    have hnorm : ‖peterssonVector F‖ ^ 2 = ∑ j ∈ J, ‖b j‖ ^ 2 :=
      peterssonLinear_norm_sum_sq f horth J b
    have hcoef (n : ℕ) : normalizedCoefficient F n = ∑ j ∈ J, b j * normalizedCoefficient (f j) n := by
      change normalizedCoefficientLinear n (∑ j ∈ J, b j • f j) = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, normalizedCoefficientLinear]
      rfl
    have hmass : coefficientMass F I = ∑ n ∈ I, ‖∑ j ∈ J, b j * normalizedCoefficient (f j) n‖ ^ 2 := by
      unfold coefficientMass
      apply Finset.sum_congr rfl
      intro n hnI
      rw [← normalizedCoefficient_norm_sq F (hn n hnI), hcoef n]
    have hh := coefficientMass_fixed_bound hN F I hP hn hnP
    rw [hnorm, hmass] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hfact).mpr
    convert hh using 1; ring
  have hh := finite_matrix_duality I J (fun j n => normalizedCoefficient (f j) n) hC hbound a
  have hx := mul_le_mul_of_nonneg_left hh hfact.le
  convert hx using 1; field_simp [ne_of_gt hfact]

theorem fixed_holomorphic_large_sieve {ι : Type*} {N m : ℕ} [NeZero N]
    (hN : 0 < N) (f : ι → Forms N (m + 2))
    (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((m + 1).factorial : ℝ) * ∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ ^ 2 ≤
      1000 * (m + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left
    (fixed_holomorphic_large_sieve_factorial hN f horth J I a hP hn hnP)
    (by positivity : (0 : ℝ) ≤ m + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  have hcoeff : (m : ℝ) + 1 ≤ (m + 2 : ℕ) := by push_cast; linarith
  nlinarith

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Quotient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped MatrixGroups

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

lemma exists_effective_conjugate (g : effectiveGamma0 (u * v)) :
    ∃ δ : effectiveGamma0 (u * v), ∀ z : UpperHalfPlane,
      δ • (w.element hu • z) = w.element hu • (g • z) := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (u * v) g
  obtain ⟨δ, hδ, hconj⟩ := w.conjugate_exists hu γ.val γ.property
  refine ⟨gammaEffectiveProjection (u * v) ⟨δ, hδ⟩, fun z => ?_⟩
  rw [gammaEffectiveProjection_smul, gammaEffectiveProjection_smul,
    ← CuspNormalizer.realEmbedding_smul δ, ← hconj]
  simp only [mul_smul, inv_smul_smul, CuspNormalizer.realEmbedding_smul]

def effectiveConjugate (g : effectiveGamma0 (u * v)) : effectiveGamma0 (u * v) :=
  (exists_effective_conjugate w hu g).choose

lemma effectiveConjugate_smul (g : effectiveGamma0 (u * v)) (z : UpperHalfPlane) :
    effectiveConjugate w hu g • (w.element hu • z) = w.element hu • (g • z) :=
  (exists_effective_conjugate w hu g).choose_spec z

lemma effectiveConjugate_apply (g : effectiveGamma0 (u * v)) (z : UpperHalfPlane) :
    effectiveConjugate w hu g • z = w.element hu • (g • ((w.element hu)⁻¹ • z)) := by
  simpa only [smul_inv_smul] using effectiveConjugate_smul w hu g ((w.element hu)⁻¹ • z)

def effectiveConjugateEquiv : effectiveGamma0 (u * v) ≃ effectiveGamma0 (u * v) where
  toFun := effectiveConjugate w hu
  invFun := effectiveConjugate w.inverse hu
  left_inv g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro z
    simp only [effectiveConjugate_apply, Data.element_inverse, inv_inv, inv_smul_smul]
  right_inv g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro z
    simp only [effectiveConjugate_apply, Data.element_inverse, inv_inv, smul_inv_smul]

def halfPlaneEquiv : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun := fun z => w.element hu • z
  invFun := fun z => (w.element hu)⁻¹ • z
  left_inv := inv_smul_smul (w.element hu)
  right_inv := smul_inv_smul (w.element hu)
  measurable_toFun := (w.measurePreserving hu).measurable
  measurable_invFun := by
    change Measurable (fun z : UpperHalfPlane => (w.element hu)⁻¹ • z)
    simpa only [Data.element_inverse] using! (w.inverse.measurePreserving hu).measurable

def surfaceMap : CongruenceSurface (u * v) → CongruenceSurface (u * v) :=
  Quotient.lift (fun z => surfaceProjection (u * v) (w.element hu • z)) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    apply Quotient.sound
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨effectiveConjugate w hu g, ?_⟩
    rw [effectiveConjugate_smul, hg])

@[simp] lemma surfaceMap_projection (z : UpperHalfPlane) :
    surfaceMap w hu (surfaceProjection (u * v) z) =
      surfaceProjection (u * v) (w.element hu • z) := rfl

lemma surfaceMap_measurable : Measurable (surfaceMap w hu) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp (w.measurePreserving hu).measurable

def surfaceEquiv : CongruenceSurface (u * v) ≃ᵐ CongruenceSurface (u * v) where
  toFun := surfaceMap w hu
  invFun := surfaceMap w.inverse hu
  left_inv q := by
    induction q using Quotient.inductionOn with | h z =>
      change surfaceProjection (u * v) (w.inverse.element hu • (w.element hu • z)) = _
      rw [Data.element_inverse, inv_smul_smul]
      rfl
  right_inv q := by
    induction q using Quotient.inductionOn with | h z =>
      change surfaceProjection (u * v) (w.element hu • (w.inverse.element hu • z)) = _
      rw [Data.element_inverse, smul_inv_smul]
      rfl
  measurable_toFun := surfaceMap_measurable w hu
  measurable_invFun := surfaceMap_measurable w.inverse hu

@[simp] lemma surfaceEquiv_projection (z : UpperHalfPlane) :
    surfaceEquiv w hu (surfaceProjection (u * v) z) =
      surfaceProjection (u * v) (w.element hu • z) := rfl

lemma surfaceEquiv_inverse_apply (q : CongruenceSurface (u * v)) :
    surfaceEquiv w.inverse hu q = (surfaceEquiv w hu).symm q := rfl

lemma isFundamentalDomain_image : IsFundamentalDomain (effectiveGamma0 (u * v))
    (halfPlaneEquiv w hu '' congruenceDomain (u * v)) volume := by
  apply (isFundamentalDomain_congruenceDomain (u * v)).image_of_equiv
    (halfPlaneEquiv w hu).toEquiv
    (show QuasiMeasurePreserving (halfPlaneEquiv w hu).symm volume volume by
      change QuasiMeasurePreserving (fun z : UpperHalfPlane => (w.element hu)⁻¹ • z) volume volume
      simpa only [Data.element_inverse] using! (w.inverse.measurePreserving hu).quasiMeasurePreserving)
    (effectiveConjugateEquiv w hu).symm
  intro g z
  have hh := effectiveConjugate_smul w hu ((effectiveConjugateEquiv w hu).symm g) z
  change effectiveConjugateEquiv w hu ((effectiveConjugateEquiv w hu).symm g) •
    (w.element hu • z) = _ at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm

lemma surfaceEquiv_measurePreserving : MeasurePreserving (surfaceEquiv w hu)
    (quotientArea (u * v)) (quotientArea (u * v)) where
  measurable := (surfaceEquiv w hu).measurable
  map_eq := by
    have hπ : Measurable (surfaceProjection (u * v)) := measurable_quotient_mk''
    have hσ : MeasurePreserving (halfPlaneEquiv w hu)
        (volume.restrict (congruenceDomain (u * v)))
        (volume.restrict (halfPlaneEquiv w hu '' congruenceDomain (u * v))) :=
      (w.measurePreserving hu).restrict_image_emb (halfPlaneEquiv w hu).measurableEmbedding _
    calc
      _ = (volume.restrict (congruenceDomain (u * v))).map
          (surfaceEquiv w hu ∘ surfaceProjection (u * v)) := by
        rw [quotientArea, Measure.map_map (surfaceEquiv w hu).measurable hπ]
      _ = (volume.restrict (congruenceDomain (u * v))).map
          (surfaceProjection (u * v) ∘ halfPlaneEquiv w hu) := rfl
      _ = ((volume.restrict (congruenceDomain (u * v))).map (halfPlaneEquiv w hu)).map
          (surfaceProjection (u * v)) :=
        (Measure.map_map hπ (halfPlaneEquiv w hu).measurable).symm
      _ = (volume.restrict (halfPlaneEquiv w hu '' congruenceDomain (u * v))).map
          (surfaceProjection (u * v)) := by rw [hσ.map_eq]
      _ = quotientArea (u * v) :=
        (isFundamentalDomain_image w hu).projection_respects_measure (quotientArea (u * v)) |>.symm

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/HolomorphicSieve/CuspTransport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane CuspNormalizer ConjAct
open scoped MatrixGroups Pointwise ModularForm

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

def normalizerGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu)

lemma mapGL_realEmbedding (g : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ (CuspNormalizer.realEmbedding g) =
      Matrix.SpecialLinearGroup.mapGL ℝ g := by
  ext i j
  simp [CuspNormalizer.realEmbedding, Matrix.SpecialLinearGroup.mapGL]

lemma nAtiveGamma_le_conjugate :
    (CongruenceSubgroup.Gamma0 (u * v) : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (normalizerGL w hu)⁻¹ •
        (CongruenceSubgroup.Gamma0 (u * v) : Subgroup (GL (Fin 2) ℝ)) := by
  intro γ hγ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨δ, hδ, he⟩ := w.conjugate_exists hu g hg
  refine ⟨δ, hδ, ?_⟩
  have hh := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) he
  simpa only [map_mul, map_inv, mapGL_realEmbedding, normalizerGL] using hh.symm

def cuspTranslate {k : ℕ} (f : Forms (u * v) k) : Forms (u * v) k :=
  CuspForm.restrict (nAtiveGamma_le_conjugate w hu) (CuspForm.translate f (normalizerGL w hu))

lemma cuspTranslate_coe {k : ℕ} (f : Forms (u * v) k) :
    (cuspTranslate w hu f : UpperHalfPlane → ℂ) = (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] normalizerGL w hu := rfl

lemma petersson_cuspTranslate {k : ℕ} (f g : Forms (u * v) k) (z : UpperHalfPlane) :
    petersson (k : ℤ) (cuspTranslate w hu f) (cuspTranslate w hu g) z =
      petersson (k : ℤ) f g (w.element hu • z) := by
  rw [cuspTranslate_coe, cuspTranslate_coe, petersson_slash]
  simp [normalizerGL, UpperHalfPlane.σ, -Matrix.SpecialLinearGroup.map_apply_coe]
  rfl

lemma petersson_invariant {N k : ℕ} (f g : Forms N k) (γ : effectiveGamma0 N) (z : UpperHalfPlane) :
    petersson (k : ℤ) f g (γ • z) = petersson (k : ℤ) f g z := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N γ
  rw [gammaEffectiveProjection_smul]
  have hmem : (γ.val : GL (Fin 2) ℝ) ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨γ.val, γ.property, rfl⟩
  exact SlashInvariantFormClass.petersson_smul (f := f) (f' := g) (τ := z) hmem

lemma integral_petersson_cuspTranslate {k : ℕ} (f g : Forms (u * v) k) :
    (∫ z in congruenceDomain (u * v),
      petersson (k : ℤ) (cuspTranslate w hu f) (cuspTranslate w hu g) z) =
        ∫ z in congruenceDomain (u * v), petersson (k : ℤ) f g z := by
  simp_rw [petersson_cuspTranslate]
  change (∫ z in congruenceDomain (u * v), petersson (k : ℤ) f g
    (CuspTransport.halfPlaneEquiv w hu z)) = _
  have hmp : MeasurePreserving (CuspTransport.halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  rw [← hmp.setIntegral_image_emb (CuspTransport.halfPlaneEquiv w hu).measurableEmbedding]
  exact (CuspTransport.isFundamentalDomain_image w hu).setIntegral_eq
    (isFundamentalDomain_congruenceDomain (u * v)) (petersson_invariant f g)

lemma peterssonVector_inner {N k : ℕ} [NeZero N] (f g : Forms N k) :
    inner ℂ (peterssonVector f) (peterssonVector g) =
      ∫ z in congruenceDomain N, petersson (k : ℤ) f g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [peterssonVector_ae f, peterssonVector_ae g] with z hf hg
  rw [hf, hg, weighted_inner]

lemma peterssonVector_inner_cuspTranslate {k : ℕ} [NeZero (u * v)] (f g : Forms (u * v) k) :
    inner ℂ (peterssonVector (cuspTranslate w hu f)) (peterssonVector (cuspTranslate w hu g)) =
      inner ℂ (peterssonVector f) (peterssonVector g) := by
  rw [peterssonVector_inner, peterssonVector_inner, integral_petersson_cuspTranslate]

theorem orthonormal_cuspTranslate {ι : Type*} {k : ℕ} [NeZero (u * v)]
    (f : ι → Forms (u * v) k) (horth : Orthonormal ℂ (fun j => peterssonVector (f j))) :
    Orthonormal ℂ (fun j => peterssonVector (cuspTranslate w hu (f j))) := by
  classical
  rw [orthonormal_iff_ite] at horth ⊢
  intro i j
  rw [peterssonVector_inner_cuspTranslate]
  exact horth i j

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Unitary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

lemma surfaceEquiv_symm_measurePreserving : MeasurePreserving (surfaceEquiv w hu).symm
    (quotientArea (u * v)) (quotientArea (u * v)) :=
  MeasurePreserving.symm _ (surfaceEquiv_measurePreserving w hu)

def unitary : Lp ℂ 2 (quotientArea (u * v)) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea (u * v)) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (surfaceEquiv w hu) (surfaceEquiv_measurePreserving w hu)
  invFun := Lp.compMeasurePreserving (surfaceEquiv w hu).symm (surfaceEquiv_symm_measurePreserving w hu)
  left_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv w hu).symm _
      (Lp.compMeasurePreserving (surfaceEquiv w hu) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv w hu) ∘ (surfaceEquiv w hu).symm = id :=
      funext (surfaceEquiv w hu).apply_symm_apply
    simp only [he, Lp.compMeasurePreserving_id_apply]
  right_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv w hu) _
      (Lp.compMeasurePreserving (surfaceEquiv w hu).symm _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv w hu).symm ∘ (surfaceEquiv w hu) = id :=
      funext (surfaceEquiv w hu).symm_apply_apply
    simp only [he, Lp.compMeasurePreserving_id_apply]
  norm_map' := fun f => Lp.norm_compMeasurePreserving f (surfaceEquiv_measurePreserving w hu)

lemma unitary_apply_def (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w hu f = Lp.compMeasurePreserving (surfaceEquiv w hu)
      (surfaceEquiv_measurePreserving w hu) f := rfl

lemma unitary_symm_apply_def (f : Lp ℂ 2 (quotientArea (u * v))) :
    (unitary w hu).symm f = Lp.compMeasurePreserving (surfaceEquiv w hu).symm
      (surfaceEquiv_symm_measurePreserving w hu) f := rfl

lemma unitary_coe_ae (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w hu f =ᵐ[quotientArea (u * v)] f ∘ surfaceEquiv w hu :=
  Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving w hu)

@[simp] lemma unitary_norm (f : Lp ℂ 2 (quotientArea (u * v))) : ‖unitary w hu f‖ = ‖f‖ :=
  (unitary w hu).norm_map f

@[simp] lemma unitary_inner (f g : Lp ℂ 2 (quotientArea (u * v))) :
    inner ℂ (unitary w hu f) (unitary w hu g) = inner ℂ f g :=
  (unitary w hu).inner_map_map f g

lemma unitary_inner_left (f g : Lp ℂ 2 (quotientArea (u * v))) :
    inner ℂ (unitary w hu f) g = inner ℂ f ((unitary w hu).symm g) :=
  (unitary w hu).inner_map_eq_flip f g

lemma unitary_rep_ae {F : CongruenceSurface (u * v) → ℂ}
    (hF : MemLp F 2 (quotientArea (u * v))) :
    unitary w hu (hF.toLp F) =ᵐ[quotientArea (u * v)] F ∘ surfaceEquiv w hu := by
  filter_upwards [unitary_coe_ae w hu (hF.toLp F),
    (surfaceEquiv_measurePreserving w hu).quasiMeasurePreserving.ae hF.coeFn_toLp] with q hq hrep
  exact hq.trans hrep

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/SpectralProbe/CalculusNorm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare SpectralResolution

theorem surfaceBorelCalculus_norm_sq {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBorelCalculus hN f u‖ ^ 2 = ∫ r : ℝ, f r ^ 2 ∂surfaceSpectralMeasure hN u := by
  rw [surfaceBorelCalculus, realBoundedBorelCalculus_norm_sq,
    surfaceSpectralMeasure, operatorScalarMeasure,
    integral_map_of_stronglyMeasurable (f := fun r => f r ^ 2) operatorParameter_measurable
      (f.measurable.pow_const 2).stronglyMeasurable]
  rfl

end

end Erdos287.SpectralProbe
end
end

