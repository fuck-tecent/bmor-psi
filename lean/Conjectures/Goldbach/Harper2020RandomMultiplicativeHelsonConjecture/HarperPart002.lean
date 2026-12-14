import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.GaussianEstimates -/
section HarperUnit10
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

lemma gaussianPDFReal_le (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (√(2 * π * v))⁻¹ := by
  have hexp : rexp (-(x - m) ^ 2 / (2 * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hc : (0 : ℝ) ≤ (√(2 * π * v))⁻¹ := by positivity
  calc gaussianPDFReal m v x = (√(2 * π * v))⁻¹ * rexp (-(x - m) ^ 2 / (2 * v)) := rfl
    _ ≤ (√(2 * π * v))⁻¹ * 1 := by gcongr
    _ = (√(2 * π * v))⁻¹ := mul_one _

lemma le_gaussianPDFReal_of_abs_le {v : ℝ≥0} {c x : ℝ} (hx : |x| ≤ c) :
    (√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v)) ≤ gaussianPDFReal 0 v x := by
  have hxc : x ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hexp : rexp (-c ^ 2 / (2 * v)) ≤ rexp (-(x - 0) ^ 2 / (2 * v)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero]
    rcases eq_or_ne v 0 with hv | hv
    · simp [hv]
    · have hv2 : (0 : ℝ) < 2 * (v : ℝ) := by positivity
      gcongr
  calc (√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v))
      ≤ (√(2 * π * v))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * v)) := by gcongr
    _ = gaussianPDFReal 0 v x := rfl

lemma gaussianReal_map_sqrt_mul (V : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => √(V : ℝ) * z) = gaussianReal 0 V := by
  have hc := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(V : ℝ))
  rw [mul_zero] at hc
  convert hc using 2
  ext
  simp [Real.sq_sqrt V.coe_nonneg]

lemma measure_Icc_gaussianReal_le_ofReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (b c : ℝ) :
    gaussianReal m v (Set.Icc b (b + c)) ≤ ENNReal.ofReal (c / √(2 * π * v)) := by
  have hpos : (0 : ℝ) < √(2 * π * v) := by
    have : (0 : ℝ) < (v : ℝ) := by positivity
    positivity
  rw [gaussianReal_apply _ hv]
  calc ∫⁻ x in Set.Icc b (b + c), gaussianPDF m v x
      ≤ ∫⁻ _ in Set.Icc b (b + c), ENNReal.ofReal ((√(2 * π * v))⁻¹) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (gaussianPDFReal_le m v x)
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹) * volume (Set.Icc b (b + c)) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (c / √(2 * π * v)) := by
        rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

lemma measure_Icc_gaussianReal_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal m v (Set.Icc b (b + c))).toReal ≤ c / √(2 * π * v) := by
  have hpos : (0 : ℝ) < √(2 * π * v) := by
    have : (0 : ℝ) < (v : ℝ) := by positivity
    positivity
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (measure_Icc_gaussianReal_le_ofReal m hv b c)

lemma measure_collar_gaussianReal_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (gaussianReal m v (Set.Icc (a - δ) (a + δ) ∪ Set.Icc (b - δ) (b + δ))).toReal
      ≤ 4 * δ / √(2 * π * v) := by
  have hpos : (0 : ℝ) < √(2 * π * v) := by
    have : (0 : ℝ) < (v : ℝ) := by positivity
    positivity
  have hrwa : Set.Icc (a - δ) (a + δ) = Set.Icc (a - δ) ((a - δ) + 2 * δ) := by
    congr 1; ring
  have hrwb : Set.Icc (b - δ) (b + δ) = Set.Icc (b - δ) ((b - δ) + 2 * δ) := by
    congr 1; ring
  have hA := measure_Icc_gaussianReal_le m hv (a - δ) (c := 2 * δ) (by linarith)
  have hB := measure_Icc_gaussianReal_le m hv (b - δ) (c := 2 * δ) (by linarith)
  rw [← hrwa] at hA
  rw [← hrwb] at hB
  have hle := measure_union_le (μ := gaussianReal m v)
    (Set.Icc (a - δ) (a + δ)) (Set.Icc (b - δ) (b + δ))
  have htop : gaussianReal m v (Set.Icc (a - δ) (a + δ))
      + gaussianReal m v (Set.Icc (b - δ) (b + δ)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  refine le_trans (ENNReal.toReal_mono htop hle) ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have : 2 * δ / √(2 * π * v) + 2 * δ / √(2 * π * v) = 4 * δ / √(2 * π * v) := by ring
  linarith

lemma measure_add_mem_Icc_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X M : Ω → ℝ} {V : ℝ≥0} (hV : V ≠ 0)
    (hX : Measurable X) (hM : Measurable M) (hindep : IndepFun X M μ)
    (hlaw : μ.map X = gaussianReal 0 V) (b c : ℝ) :
    μ {ω | X ω + M ω ∈ Set.Icc b (b + c)} ≤ ENNReal.ofReal (c / √(2 * π * V)) := by
  have : IsProbabilityMeasure (μ.map M) := inferInstance
  set S : Set (ℝ × ℝ) := {p | p.2 + p.1 ∈ Set.Icc b (b + c)} with hSdef
  have hS : MeasurableSet S := (measurable_snd.add measurable_fst) measurableSet_Icc
  have hset : {ω | X ω + M ω ∈ Set.Icc b (b + c)} = (fun ω => (M ω, X ω)) ⁻¹' S := rfl
  rw [hset, ← Measure.map_apply (hM.prodMk hX) hS,
    hindep.symm.map_prod_eq_prod_map_map hM.aemeasurable hX.aemeasurable,
    Measure.prod_apply hS, hlaw]
  calc ∫⁻ m, gaussianReal 0 V (Prod.mk m ⁻¹' S) ∂(μ.map M)
      ≤ ∫⁻ _, ENNReal.ofReal (c / √(2 * π * V)) ∂(μ.map M) := by
        refine lintegral_mono fun m => ?_
        have hslice : Prod.mk m ⁻¹' S = Set.Icc (b - m) ((b - m) + c) := by
          ext x
          simp only [hSdef, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hslice]
        exact measure_Icc_gaussianReal_le_ofReal 0 hV _ c
    _ = ENNReal.ofReal (c / √(2 * π * V)) := by simp

lemma measure_Ioc_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) (c : ℝ) :
    gaussianReal 0 v (Set.Ioc b (b + c)) ≤ ENNReal.ofReal ((√(2 * π * v))⁻¹ * c) := by
  rw [gaussianReal_apply _ hv, ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ x in Set.Ioc b (b + c), gaussianPDF 0 v x
      ≤ ∫⁻ _ in Set.Ioc b (b + c), ENNReal.ofReal ((√(2 * π * v))⁻¹) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (gaussianPDFReal_le 0 v x)
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹) * ENNReal.ofReal c := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left]

lemma le_measure_Icc_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ENNReal.ofReal (2 * c * rexp (-c ^ 2 / (2 * v)) / √(2 * π * v))
      ≤ gaussianReal 0 v (Set.Icc (-c) c) := by
  have hpos : (0 : ℝ) < √(2 * π * v) := by
    have : (0 : ℝ) < (v : ℝ) := by positivity
    positivity
  rw [gaussianReal_apply _ hv]
  calc ENNReal.ofReal (2 * c * rexp (-c ^ 2 / (2 * v)) / √(2 * π * v))
      = ENNReal.ofReal ((√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v))) * ENNReal.ofReal (c - -c) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = ∫⁻ _ in Set.Icc (-c) c,
          ENNReal.ofReal ((√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    _ ≤ ∫⁻ x in Set.Icc (-c) c, gaussianPDF 0 v x := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (le_gaussianPDFReal_of_abs_le (abs_le.mpr ⟨hx.1, hx.2⟩))

lemma le_measure_Icc_gaussianReal_shift {v : ℝ≥0} (hv : v ≠ 0) {b h c : ℝ}
    (hb : -c ≤ b) (hbh : b + h ≤ c) :
    ENNReal.ofReal (h * rexp (-c ^ 2 / (2 * v)) / √(2 * π * v))
      ≤ gaussianReal 0 v (Set.Icc b (b + h)) := by
  have hpos : (0 : ℝ) < √(2 * π * v) := by
    have : (0 : ℝ) < (v : ℝ) := by positivity
    positivity
  rw [gaussianReal_apply _ hv]
  calc ENNReal.ofReal (h * rexp (-c ^ 2 / (2 * v)) / √(2 * π * v))
      = ENNReal.ofReal ((√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v)))
          * ENNReal.ofReal (b + h - b) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = ∫⁻ _ in Set.Icc b (b + h),
          ENNReal.ofReal ((√(2 * π * v))⁻¹ * rexp (-c ^ 2 / (2 * v))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    _ ≤ ∫⁻ x in Set.Icc b (b + h), gaussianPDF 0 v x := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        refine ENNReal.ofReal_le_ofReal (le_gaussianPDFReal_of_abs_le ?_)
        exact abs_le.mpr ⟨le_trans hb hx.1, le_trans hx.2 hbh⟩

lemma le_measure_Icc_gaussianReal_envelope {v : ℝ≥0} (hv : v ≠ 0) {b h : ℝ} (hh : 0 ≤ h) :
    ENNReal.ofReal (h * rexp (-(|b| + h) ^ 2 / (2 * v)) / √(2 * π * v))
      ≤ gaussianReal 0 v (Set.Icc b (b + h)) :=
  le_measure_Icc_gaussianReal_shift hv
    (by linarith [neg_abs_le b, abs_nonneg b]) (by linarith [le_abs_self b])

lemma rpow_le_exp_neg_sq_div_of_slope {V c C x A B κ E : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * V) (hV₂ : 2 * V ≤ B) (hx : 1 ≤ x) (hc0 : 0 ≤ c)
    (hc : c ≤ κ * √(Real.log x) + C)
    (hthr : 2 * A * κ * C * √(Real.log x) + A * C ^ 2 + Real.log (π * B) / 2
      ≤ (E - A * κ ^ 2) * Real.log x) :
    x ^ (-E) ≤ rexp (-c ^ 2 / (2 * V)) / √(2 * π * V) := by
  have hL : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have ht : √(Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hL
  have ht0 : (0 : ℝ) ≤ √(Real.log x) := Real.sqrt_nonneg _
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hV0 : (0 : ℝ) < V := by
    have : (0 : ℝ) < 1 / A := by positivity
    linarith
  
  have hcsq : c ^ 2 ≤ κ ^ 2 * Real.log x + 2 * κ * C * √(Real.log x) + C ^ 2 := by
    have := pow_le_pow_left₀ hc0 hc 2
    nlinarith [ht]
  
  have hexp : rexp (-(A * c ^ 2)) ≤ rexp (-c ^ 2 / (2 * V)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
    have hsq0 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg _
    have hinv : (1 : ℝ) ≤ A * (2 * V) := by
      have hmul := mul_le_mul_of_nonneg_left hV₁ hA.le
      rwa [mul_one_div, div_self hA.ne'] at hmul
    nlinarith
  
  have hden : √(2 * π * V) ≤ √(π * B) := by
    refine Real.sqrt_le_sqrt ?_
    have hrw : (2 : ℝ) * π * V = π * (2 * V) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hV₂ hpi.le
  have hden0 : (0 : ℝ) < √(2 * π * V) := Real.sqrt_pos.2 (by positivity)
  have hlhs : x ^ (-E) = rexp (-E * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  rw [hlhs, le_div_iff₀ hden0]
  calc rexp (-E * Real.log x) * √(2 * π * V)
      ≤ rexp (-E * Real.log x) * √(π * B) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    _ = rexp (-E * Real.log x + Real.log (π * B) / 2) := by
        have hsp : rexp (Real.log (π * B) / 2) = √(π * B) := by
          rw [← Real.log_sqrt (by positivity), Real.exp_log (Real.sqrt_pos.2 (by positivity))]
        rw [Real.exp_add, hsp]
    _ ≤ rexp (-(A * c ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [hcsq, hA, mul_le_mul_of_nonneg_left hcsq hA.le]
    _ ≤ rexp (-c ^ 2 / (2 * V)) := hexp

lemma rpow_le_exp_neg_sq_div_of_bounds {V b h C x A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * V) (hV₂ : 2 * V ≤ B) (hx : 1 ≤ x)
    (hc : |b| + h ≤ 1 / 40 * √(Real.log x) + C) (hc0 : 0 ≤ |b| + h)
    (hthr : A / 20 * C * √(Real.log x) + A * C ^ 2 + Real.log (π * B) / 2
      ≤ (9 - A) / 1600 * Real.log x) :
    x ^ (-(9 : ℝ) / 1600) ≤ rexp (-(|b| + h) ^ 2 / (2 * V)) / √(2 * π * V) := by
  have h := rpow_le_exp_neg_sq_div_of_slope (κ := 1 / 40) (E := 9 / 1600) hA hB hV₁ hV₂ hx
    hc0 hc (by
      rw [show (9 : ℝ) / 1600 - A * (1 / 40 : ℝ) ^ 2 = (9 - A) / 1600 from by ring,
        show 2 * A * (1 / 40 : ℝ) * C = A / 20 * C from by ring]
      exact hthr)
  rw [show (-(9 : ℝ) / 1600) = -((9 : ℝ) / 1600) from by ring]
  exact h

lemma le_measure_Icc_gaussianReal_normalised_of_bounds {v : ℝ≥0} (hv : v ≠ 0) {b h C x A B : ℝ}
    (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x)
    (hc : |b| + h ≤ 1 / 40 * √(Real.log x) + C)
    (hthr : A / 20 * C * √(Real.log x) + A * C ^ 2 + Real.log (π * B) / 2
      ≤ (9 - A) / 1600 * Real.log x) :
    ENNReal.ofReal (h * x ^ (-(9 : ℝ) / 1600)) ≤ gaussianReal 0 v (Set.Icc b (b + h)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_measure_Icc_gaussianReal_envelope hv hh)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  exact rpow_le_exp_neg_sq_div_of_bounds hA hB hV₁ hV₂ hx hc (by linarith [abs_nonneg b]) hthr

lemma measure_Ioc_gaussianReal_eq_Icc {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    gaussianReal m v (Set.Ioc a b) = gaussianReal m v (Set.Icc a b) := by
  have hsingle : gaussianReal m v {a} = 0 :=
    gaussianReal_absolutelyContinuous m hv (by simp)
  refine le_antisymm (measure_mono Set.Ioc_subset_Icc_self) ?_
  have hsub : Set.Icc a b ⊆ Set.Ioc a b ∪ {a} := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with hz' | hz'
    · exact Or.inr (Set.mem_singleton_iff.2 hz'.symm)
    · exact Or.inl ⟨hz', hz.2⟩
  calc gaussianReal m v (Set.Icc a b)
      ≤ gaussianReal m v (Set.Ioc a b ∪ {a}) := measure_mono hsub
    _ ≤ gaussianReal m v (Set.Ioc a b) + gaussianReal m v {a} := measure_union_le _ _
    _ = gaussianReal m v (Set.Ioc a b) := by rw [hsingle, add_zero]

lemma le_measure_Ioc_gaussianReal_normalised_of_bounds {v : ℝ≥0} (hv : v ≠ 0)
    {b h C x A B : ℝ} (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x)
    (hc : |b| + h ≤ 1 / 40 * √(Real.log x) + C)
    (hthr : A / 20 * C * √(Real.log x) + A * C ^ 2 + Real.log (π * B) / 2
      ≤ (9 - A) / 1600 * Real.log x) :
    ENNReal.ofReal (h * x ^ (-(9 : ℝ) / 1600)) ≤ gaussianReal 0 v (Set.Ioc b (b + h)) := by
  rw [measure_Ioc_gaussianReal_eq_Icc hv]
  exact le_measure_Icc_gaussianReal_normalised_of_bounds hv hh hA hB hV₁ hV₂ hx hc hthr

lemma measure_Ioc_gaussianReal_shift (m : ℝ) (v : ℝ≥0) (c h : ℝ) :
    gaussianReal m v (Set.Ioc c (c + h))
      = gaussianReal 0 v (Set.Ioc (c - m) ((c - m) + h)) := by
  have hmap : gaussianReal m v = (gaussianReal 0 v).map (· + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hmap, Measure.map_apply (by fun_prop) measurableSet_Ioc]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

theorem le_toReal_measure_Ioc_gaussianReal_of_bounds {v : ℝ≥0} (hv : v ≠ 0)
    {m c h C x A B M : ℝ} (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x)
    (hc : |c| ≤ M) (henv : M + |m| + h ≤ 1 / 40 * √(Real.log x) + C)
    (hthr : A / 20 * C * √(Real.log x) + A * C ^ 2 + Real.log (π * B) / 2
      ≤ (9 - A) / 1600 * Real.log x) :
    h * x ^ (-(9 : ℝ) / 1600) ≤ (gaussianReal m v (Set.Ioc c (c + h))).toReal := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hnn : (0 : ℝ) ≤ h * x ^ (-(9 : ℝ) / 1600) := by positivity
  
  have hshift : |c - m| + h ≤ 1 / 40 * √(Real.log x) + C := by
    have : |c - m| ≤ |c| + |m| := by
      simpa using abs_sub (a := c) (b := m)
    linarith
  have hkey := le_measure_Ioc_gaussianReal_normalised_of_bounds hv hh hA hB hV₁ hV₂ hx hshift hthr
  rw [← measure_Ioc_gaussianReal_shift] at hkey
  have hfin : gaussianReal m v (Set.Ioc c (c + h)) ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hkey
  rwa [ENNReal.toReal_ofReal hnn] at this

lemma rpow_le_exp_neg_sq_div_of_thr {V u x A B τ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * V) (hV₂ : 2 * V ≤ B) (hx : 1 ≤ x)
    (hthr : A * u ^ 2 + Real.log (π * B) / 2 ≤ τ * Real.log x) :
    x ^ (-τ) ≤ rexp (-u ^ 2 / (2 * V)) / √(2 * π * V) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hV0 : (0 : ℝ) < V := by
    have : (0 : ℝ) < 1 / A := by positivity
    linarith
  
  have hexp : rexp (-(A * u ^ 2)) ≤ rexp (-u ^ 2 / (2 * V)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
    have hsq0 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    have hinv : (1 : ℝ) ≤ A * (2 * V) := by
      have hmul := mul_le_mul_of_nonneg_left hV₁ hA.le
      rwa [mul_one_div, div_self hA.ne'] at hmul
    nlinarith
  
  have hden : √(2 * π * V) ≤ √(π * B) := by
    refine Real.sqrt_le_sqrt ?_
    have hrw : (2 : ℝ) * π * V = π * (2 * V) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hV₂ hpi.le
  have hden0 : (0 : ℝ) < √(2 * π * V) := Real.sqrt_pos.2 (by positivity)
  have hlhs : x ^ (-τ) = rexp (-τ * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  rw [hlhs, le_div_iff₀ hden0]
  calc rexp (-τ * Real.log x) * √(2 * π * V)
      ≤ rexp (-τ * Real.log x) * √(π * B) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    _ = rexp (-τ * Real.log x + Real.log (π * B) / 2) := by
        have hsp : rexp (Real.log (π * B) / 2) = √(π * B) := by
          rw [← Real.log_sqrt (by positivity), Real.exp_log (Real.sqrt_pos.2 (by positivity))]
        rw [Real.exp_add, hsp]
    _ ≤ rexp (-(A * u ^ 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ rexp (-u ^ 2 / (2 * V)) := hexp

lemma le_measure_Icc_gaussianReal_normalised_of_thr {v : ℝ≥0} (hv : v ≠ 0) {b h x A B τ : ℝ}
    (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x)
    (hthr : A * (|b| + h) ^ 2 + Real.log (π * B) / 2 ≤ τ * Real.log x) :
    ENNReal.ofReal (h * x ^ (-τ)) ≤ gaussianReal 0 v (Set.Icc b (b + h)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_measure_Icc_gaussianReal_envelope hv hh)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  exact rpow_le_exp_neg_sq_div_of_thr hA hB hV₁ hV₂ hx hthr

lemma le_measure_Ioc_gaussianReal_normalised_of_thr {v : ℝ≥0} (hv : v ≠ 0) {b h x A B τ : ℝ}
    (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x)
    (hthr : A * (|b| + h) ^ 2 + Real.log (π * B) / 2 ≤ τ * Real.log x) :
    ENNReal.ofReal (h * x ^ (-τ)) ≤ gaussianReal 0 v (Set.Ioc b (b + h)) := by
  rw [measure_Ioc_gaussianReal_eq_Icc hv]
  exact le_measure_Icc_gaussianReal_normalised_of_thr hv hh hA hB hV₁ hV₂ hx hthr

theorem le_toReal_measure_Ioc_gaussianReal_of_thr {v : ℝ≥0} (hv : v ≠ 0)
    {m c h x A B M τ : ℝ} (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hV₁ : 1 / A ≤ 2 * (v : ℝ)) (hV₂ : 2 * (v : ℝ) ≤ B) (hx : 1 ≤ x) (hc : |c| ≤ M)
    (hthr : A * (M + |m| + h) ^ 2 + Real.log (π * B) / 2 ≤ τ * Real.log x) :
    h * x ^ (-τ) ≤ (gaussianReal m v (Set.Ioc c (c + h))).toReal := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hnn : (0 : ℝ) ≤ h * x ^ (-τ) := by positivity
  
  have hshift : |c - m| + h ≤ M + |m| + h := by
    have : |c - m| ≤ |c| + |m| := by simpa using abs_sub (a := c) (b := m)
    linarith
  have hthr' : A * (|c - m| + h) ^ 2 + Real.log (π * B) / 2 ≤ τ * Real.log x := by
    have hmono : A * (|c - m| + h) ^ 2 ≤ A * (M + |m| + h) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      exact pow_le_pow_left₀ (by linarith [abs_nonneg (c - m)]) hshift 2
    linarith
  have hkey := le_measure_Ioc_gaussianReal_normalised_of_thr hv hh hA hB hV₁ hV₂ hx hthr'
  rw [← measure_Ioc_gaussianReal_shift] at hkey
  have hfin : gaussianReal m v (Set.Ioc c (c + h)) ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hkey
  rwa [ENNReal.toReal_ofReal hnn] at this

lemma mem_tilted_box_of_mem_prod {ρ s u h₁ v h₂ h' z w : ℝ} (hs : 0 < s)
    (hh' : 2 * |ρ| * h₁ + s * h' ≤ h₂)
    (hz : z ∈ Set.Icc u (u + h₁))
    (hw : w ∈ Set.Icc ((v + |ρ| * h₁ - ρ * u) / s)
      ((v + |ρ| * h₁ - ρ * u) / s + h')) :
    ρ * z + s * w ∈ Set.Icc v (v + h₂) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hw1, hw2⟩ := hw
  have hzu : ρ * (z - u) ≤ |ρ| * h₁ := by
    have habs : |ρ * (z - u)| ≤ |ρ| * h₁ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ z - u)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ρ)
    exact le_trans (le_abs_self _) habs
  have hzu' : -(|ρ| * h₁) ≤ ρ * (z - u) := by
    have habs : |ρ * (z - u)| ≤ |ρ| * h₁ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ z - u)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ρ)
    linarith [neg_abs_le (ρ * (z - u))]
  have hsw1 : v + |ρ| * h₁ - ρ * u ≤ s * w := by
    rw [div_le_iff₀ hs] at hw1
    linarith
  have hsw2 : s * w ≤ v + |ρ| * h₁ - ρ * u + s * h' := by
    have hw2' : w - h' ≤ (v + |ρ| * h₁ - ρ * u) / s := by linarith
    rw [le_div_iff₀ hs] at hw2'
    linarith
  constructor
  · nlinarith
  · nlinarith

lemma le_measure_tilted_box {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z W : Ω → ℝ} {V₁ V₂ : ℝ≥0} (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    (hZ : μ.map Z = gaussianReal 0 V₁) (hW : μ.map W = gaussianReal 0 V₂)
    (hZm : Measurable Z) (hWm : Measurable W) (hind : IndepFun Z W μ)
    {ρ s u h₁ v h₂ h' c₁ c₂ : ℝ} (hs : 0 < s)
    (hh' : 2 * |ρ| * h₁ + s * h' ≤ h₂)
    (hu : -c₁ ≤ u) (huh : u + h₁ ≤ c₁)
    (ha : -c₂ ≤ (v + |ρ| * h₁ - ρ * u) / s)
    (hah : (v + |ρ| * h₁ - ρ * u) / s + h' ≤ c₂) :
    ENNReal.ofReal (h₁ * rexp (-c₁ ^ 2 / (2 * V₁)) / √(2 * π * V₁))
        * ENNReal.ofReal (h' * rexp (-c₂ ^ 2 / (2 * V₂)) / √(2 * π * V₂))
      ≤ μ {ω | Z ω ∈ Set.Icc u (u + h₁) ∧ ρ * Z ω + s * W ω ∈ Set.Icc v (v + h₂)} := by
  set a : ℝ := (v + |ρ| * h₁ - ρ * u) / s with hadef
  
  have hsub : Z ⁻¹' Set.Icc u (u + h₁) ∩ W ⁻¹' Set.Icc a (a + h')
      ⊆ {ω | Z ω ∈ Set.Icc u (u + h₁) ∧ ρ * Z ω + s * W ω ∈ Set.Icc v (v + h₂)} := by
    rintro ω ⟨hz, hw⟩
    exact ⟨hz, mem_tilted_box_of_mem_prod hs hh' hz hw⟩
  refine le_trans ?_ (measure_mono hsub)
  
  rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Icc measurableSet_Icc]
  have hZI : μ (Z ⁻¹' Set.Icc u (u + h₁)) = gaussianReal 0 V₁ (Set.Icc u (u + h₁)) := by
    rw [← hZ, Measure.map_apply hZm measurableSet_Icc]
  have hWI : μ (W ⁻¹' Set.Icc a (a + h')) = gaussianReal 0 V₂ (Set.Icc a (a + h')) := by
    rw [← hW, Measure.map_apply hWm measurableSet_Icc]
  rw [hZI, hWI]
  exact mul_le_mul' (le_measure_Icc_gaussianReal_shift hV₁ hu huh)
    (le_measure_Icc_gaussianReal_shift hV₂ ha hah)

lemma le_measure_box_shifted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z W : Ω → ℝ} {V₁ V₂ : ℝ≥0} (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    (hZ : μ.map Z = gaussianReal 0 V₁) (hW : μ.map W = gaussianReal 0 V₂)
    (hZm : Measurable Z) (hWm : Measurable W) (hind : IndepFun Z W μ)
    {m₁ m₂ ρ s u₁ h₁ v₁ h₂ h' c₁ c₂ : ℝ} (hs : 0 < s)
    (hh' : 2 * |ρ| * h₁ + s * h' ≤ h₂)
    (hu : -c₁ ≤ u₁ - m₁) (huh : u₁ - m₁ + h₁ ≤ c₁)
    (ha : -c₂ ≤ (v₁ - m₂ + |ρ| * h₁ - ρ * (u₁ - m₁)) / s)
    (hah : (v₁ - m₂ + |ρ| * h₁ - ρ * (u₁ - m₁)) / s + h' ≤ c₂) :
    ENNReal.ofReal (h₁ * rexp (-c₁ ^ 2 / (2 * V₁)) / √(2 * π * V₁))
        * ENNReal.ofReal (h' * rexp (-c₂ ^ 2 / (2 * V₂)) / √(2 * π * V₂))
      ≤ μ {ω | m₁ + Z ω ∈ Set.Icc u₁ (u₁ + h₁)
          ∧ m₂ + (ρ * Z ω + s * W ω) ∈ Set.Icc v₁ (v₁ + h₂)} := by
  refine le_trans
    (le_measure_tilted_box hV₁ hV₂ hZ hW hZm hWm hind hs hh' hu huh ha hah) ?_
  refine measure_mono fun ω hω => ?_
  obtain ⟨h1, h2⟩ := hω
  rw [Set.mem_Icc] at h1 h2
  exact ⟨Set.mem_Icc.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    Set.mem_Icc.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

lemma half_le_gaussianReal_Ici (v : ℝ≥0) : 1 / 2 ≤ gaussianReal 0 v (Set.Ici (0 : ℝ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    simp
  · have hsymm : gaussianReal 0 v (Set.Iic (0 : ℝ)) = gaussianReal 0 v (Set.Ici (0 : ℝ)) := by
      have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
        rw [gaussianReal_map_neg, neg_zero]
      calc gaussianReal 0 v (Set.Iic (0 : ℝ))
          = ((gaussianReal 0 v).map (fun x : ℝ => -x)) (Set.Ici (0 : ℝ)) := by
            rw [Measure.map_apply measurable_neg measurableSet_Ici]
            congr 1
            ext x
            simp
        _ = gaussianReal 0 v (Set.Ici (0 : ℝ)) := by rw [hmap]
    have hcover : gaussianReal 0 v (Set.Iic (0 : ℝ)) + gaussianReal 0 v (Set.Ici (0 : ℝ))
        = 1 + gaussianReal 0 v {(0 : ℝ)} := by
      rw [← measure_union_add_inter₀ _ (measurableSet_Ici.nullMeasurableSet),
        show Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ by ext x; simp,
        show Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {(0 : ℝ)} by ext x; simp [le_antisymm_iff],
        measure_univ]
    have hatom : gaussianReal 0 v {(0 : ℝ)} = 0 := by
      rw [gaussianReal_apply _ hv]
      simp
    rw [hatom, add_zero, hsymm] at hcover
    have hne : gaussianReal 0 v (Set.Ici (0 : ℝ)) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.add_halves 1] at hcover
    by_contra hcon
    rw [not_le] at hcon
    have : gaussianReal 0 v (Set.Ici (0 : ℝ)) + gaussianReal 0 v (Set.Ici (0 : ℝ))
        < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hcon hcon
    rw [hcover] at this
    exact lt_irrefl _ this

lemma half_le_gaussianReal_Iic (v : ℝ≥0) : 1 / 2 ≤ gaussianReal 0 v (Set.Iic (0 : ℝ)) := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsymm : gaussianReal 0 v (Set.Iic (0 : ℝ)) = gaussianReal 0 v (Set.Ici (0 : ℝ)) := by
    calc gaussianReal 0 v (Set.Iic (0 : ℝ))
        = ((gaussianReal 0 v).map (fun x : ℝ => -x)) (Set.Ici (0 : ℝ)) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ici]
          congr 1
          ext x
          simp
      _ = gaussianReal 0 v (Set.Ici (0 : ℝ)) := by rw [hmap]
  rw [hsymm]
  exact half_le_gaussianReal_Ici v

lemma gaussianReal_Iio_neg_eq_Ioi (v : ℝ≥0) (c : ℝ) :
    gaussianReal 0 v (Set.Iio (-c)) = gaussianReal 0 v (Set.Ioi c) := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  calc gaussianReal 0 v (Set.Iio (-c))
      = ((gaussianReal 0 v).map (fun x : ℝ => -x)) (Set.Ioi c) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 1
        ext x
        simp
    _ = gaussianReal 0 v (Set.Ioi c) := by rw [hmap]

noncomputable def absMomentConst (p : ℕ) : ℝ := ∫ z, |z| ^ p ∂(gaussianReal 0 1)

lemma integrable_abs_pow_gaussianReal (V : ℝ≥0) (p : ℕ) :
    Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 V) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := V) (p : ℝ≥0∞) (by simp)).integrable_norm_rpow'
  simpa [Real.rpow_natCast, Real.norm_eq_abs] using h

lemma absMomentConst_nonneg (p : ℕ) : 0 ≤ absMomentConst p :=
  integral_nonneg fun _ => by positivity

private lemma deriv_expHalfSq :
    deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
  ext t
  rw [deriv_exp (by fun_prop)]
  simp [mul_comm]

private lemma deriv_q1 :
    deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2))
      = fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_expHalfSq]
  simp
  ring

private lemma deriv_q2 :
    deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2))
      = fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_expHalfSq]
  simp
  ring

private lemma deriv_cubic :
    deriv (fun u : ℝ => 3 * u + u ^ 3) = fun u : ℝ => 3 + 3 * u ^ 2 := by
  ext u
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop), deriv_id'']
  simp

private lemma deriv_q3 :
    deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2))
      = fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_expHalfSq, deriv_cubic]
  simp
  ring

private lemma mgf_std_gaussian :
    mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]
  funext t
  norm_num

private lemma zero_mem_interior_integrableExpSet :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
  simp

lemma integral_sq_gaussianReal : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
    zero_mem_interior_integrableExpSet 2
  rw [mgf_std_gaussian, iteratedDeriv_succ, iteratedDeriv_one, deriv_expHalfSq, deriv_q1] at h
  simpa using h.symm

lemma integral_pow_four_gaussianReal : ∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
    zero_mem_interior_integrableExpSet 4
  rw [mgf_std_gaussian, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, deriv_expHalfSq, deriv_q1, deriv_q2, deriv_q3] at h
  simpa using h.symm

lemma abs_cube_le_half (z : ℝ) : |z| ^ 3 ≤ (z ^ 4 + z ^ 2) / 2 := by
  have habs : |z| ^ 2 = z ^ 2 := sq_abs z
  have hcube : |z| ^ 3 = z ^ 2 * |z| := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, habs]
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (|z| - 1)), habs, hcube, abs_nonneg z,
    sq_nonneg z]

theorem absMomentConst_three_le : absMomentConst 3 ≤ 2 := by
  have hi : Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 1) :=
    integrable_abs_pow_gaussianReal 1 3
  have habs4 : ∀ z : ℝ, |z| ^ 4 = z ^ 4 := fun z => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hi4 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussianReal 1 4).congr (Filter.Eventually.of_forall habs4)
  have hi2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussianReal 1 2).congr (Filter.Eventually.of_forall fun z => sq_abs z)
  have hb : Integrable (fun z : ℝ => (z ^ 4 + z ^ 2) / 2) (gaussianReal 0 1) :=
    (hi4.add hi2).div_const 2
  have hmono : absMomentConst 3 ≤ ∫ z, (z ^ 4 + z ^ 2) / 2 ∂(gaussianReal 0 1) := by
    rw [absMomentConst]
    exact integral_mono hi hb abs_cube_le_half
  rw [integral_div, integral_add hi4 hi2, integral_pow_four_gaussianReal,
    integral_sq_gaussianReal] at hmono
  norm_num at hmono
  exact hmono

lemma integral_abs_pow_gaussianReal (V : ℝ≥0) (p : ℕ) :
    ∫ x, |x| ^ p ∂(gaussianReal 0 V) = absMomentConst p * √(V : ℝ) ^ p := by
  calc ∫ x, |x| ^ p ∂(gaussianReal 0 V)
      = ∫ z, |√(V : ℝ) * z| ^ p ∂(gaussianReal 0 1) := by
        rw [← gaussianReal_map_sqrt_mul V, integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ z, √(V : ℝ) ^ p * |z| ^ p ∂(gaussianReal 0 1) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    _ = absMomentConst p * √(V : ℝ) ^ p := by
        rw [integral_const_mul, absMomentConst, mul_comm]

lemma integrable_posPart_sub_gaussianReal (V : ℝ≥0) (a : ℝ) :
    Integrable (fun x : ℝ => max (x - a) 0) (gaussianReal 0 V) := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 V) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  exact (hid.sub (integrable_const a)).sup (integrable_const 0)

lemma le_measure_Ioc_gaussianReal_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal ((b - a) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
        * rexp (-b ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))))
      ≤ gaussianReal 0 1 (Set.Ioc a b) := by
  have hc0 : 0 ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * rexp (-b ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    positivity
  rw [gaussianReal_apply _ one_ne_zero]
  calc ENNReal.ofReal ((b - a) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
          * rexp (-b ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))))
      = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
          * rexp (-b ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
          ← ENNReal.ofReal_mul hc0, mul_comm]
    _ ≤ ∫⁻ x in Set.Ioc a b, gaussianPDF 0 1 x :=
        setLIntegral_mono' measurableSet_Ioc fun x hx =>
          ENNReal.ofReal_le_ofReal
            (le_gaussianPDFReal_of_abs_le (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))

lemma measure_Ioc_eq_sum_Ioc (ν : Measure ℝ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    ν (Set.Ioc a (a + n * h))
      = ∑ k ∈ Finset.range n, ν (Set.Ioc (a + k * h) (a + (k + 1) * h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : a ≤ a + n * h := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh
      linarith
    have h2 : a + n * h ≤ a + (n + 1) * h := by nlinarith
    rw [← measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc h1 h2]
    push_cast
    rfl

lemma le_measure_Ioi_one_gaussianReal_eighth :
    ENNReal.ofReal (1 / 8) ≤ gaussianReal 0 1 (Set.Ioi 1) := by
  have hsplit := measure_Ioc_eq_sum_Ioc (gaussianReal 0 1) 1 (h := 1 / 4) (by norm_num) 12
  have hpiece : ∀ k ∈ Finset.range 12,
      ENNReal.ofReal ((1 / 4) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
        * rexp (-(1 + ((k : ℝ) + 1) * (1 / 4)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))))
      ≤ gaussianReal 0 1 (Set.Ioc (1 + (k : ℝ) * (1 / 4)) (1 + ((k : ℝ) + 1) * (1 / 4))) := by
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h := le_measure_Ioc_gaussianReal_one (a := 1 + (k : ℝ) * (1 / 4))
      (b := 1 + ((k : ℝ) + 1) * (1 / 4)) (by positivity) (by linarith)
    have hlen : (1 + ((k : ℝ) + 1) * (1 / 4)) - (1 + (k : ℝ) * (1 / 4)) = 1 / 4 := by ring
    rwa [hlen] at h
  
  have hsq : √(2 * π * ((1 : ℝ≥0) : ℝ)) ≤ 2.5067 := by
    rw [NNReal.coe_one, mul_one, show (2.5067 : ℝ) = √(2.5067 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d4])
  have hsq0 : 0 < √(2 * π * ((1 : ℝ≥0) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hexp : ∀ k : ℕ, ((31 : ℝ) / 32) ^ ((5 + k) ^ 2)
      ≤ rexp (-(1 + ((k : ℝ) + 1) * (1 / 4)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    intro k
    have h1 : (31 : ℝ) / 32 ≤ rexp (-1 / 32) := by
      have := Real.add_one_le_exp (-1 / 32 : ℝ)
      linarith
    have hpow : ((31 : ℝ) / 32) ^ ((5 + k) ^ 2) ≤ rexp (-1 / 32) ^ ((5 + k) ^ 2) :=
      pow_le_pow_left₀ (by norm_num) h1 _
    refine le_trans hpow (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hterm : ∀ k ∈ Finset.range 12, (1 / 4) * ((1 / 2.5067) * ((31 : ℝ) / 32) ^ ((5 + k) ^ 2))
      ≤ (1 / 4) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
        * rexp (-(1 + ((k : ℝ) + 1) * (1 / 4)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by
    intro k _
    have hinv : (1 / 2.5067 : ℝ) ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hsq0 hsq
    gcongr
    exact hexp k
  have hnum : (1 / 8 : ℝ)
      ≤ ∑ k ∈ Finset.range 12, (1 / 4) * ((1 / 2.5067) * ((31 : ℝ) / 32) ^ ((5 + k) ^ 2)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  calc ENNReal.ofReal (1 / 8)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range 12, (1 / 4) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
          * rexp (-(1 + ((k : ℝ) + 1) * (1 / 4)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) :=
        ENNReal.ofReal_le_ofReal (le_trans hnum (Finset.sum_le_sum hterm))
    _ = ∑ k ∈ Finset.range 12, ENNReal.ofReal ((1 / 4) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
          * rexp (-(1 + ((k : ℝ) + 1) * (1 / 4)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity
    _ ≤ ∑ k ∈ Finset.range 12,
          gaussianReal 0 1 (Set.Ioc (1 + (k : ℝ) * (1 / 4)) (1 + ((k : ℝ) + 1) * (1 / 4))) :=
        Finset.sum_le_sum hpiece
    _ = gaussianReal 0 1 (Set.Ioc 1 (1 + (12 : ℕ) * (1 / 4))) := hsplit.symm
    _ ≤ gaussianReal 0 1 (Set.Ioi 1) := measure_mono Set.Ioc_subset_Ioi_self

lemma le_measure_Ioi_gaussianReal_of {ρ : ℝ}
    (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1)) {V : ℝ≥0} {y : ℝ}
    (hy : 0 < y) (hV1 : y ^ 2 ≤ (V : ℝ)) :
    ENNReal.ofReal ρ ≤ gaussianReal 0 V (Set.Ioi y) := by
  have hVpos : (0 : ℝ) < (V : ℝ) := lt_of_lt_of_le (by positivity) hV1
  have hsqV : (0 : ℝ) < √(V : ℝ) := Real.sqrt_pos.2 hVpos
  have hyV : y ≤ √(V : ℝ) := by
    rw [show y = √(y ^ 2) from (Real.sqrt_sq hy.le).symm]
    exact Real.sqrt_le_sqrt hV1
  have hpre : (fun z : ℝ => √(V : ℝ) * z) ⁻¹' Set.Ioi y = Set.Ioi (y / √(V : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hsqV]
    constructor
    · intro hz; linarith
    · intro hz; linarith
  calc ENNReal.ofReal ρ
      ≤ gaussianReal 0 1 (Set.Ioi 1) := hρ
    _ ≤ gaussianReal 0 1 (Set.Ioi (y / √(V : ℝ))) :=
        measure_mono (Set.Ioi_subset_Ioi (by rw [div_le_one hsqV]; exact hyV))
    _ = gaussianReal 0 V (Set.Ioi y) := by
        rw [← gaussianReal_map_sqrt_mul V, Measure.map_apply (by fun_prop) measurableSet_Ioi,
          hpre]

lemma le_exp_mul_div {t : ℝ} (ht : 0 < t) (x : ℝ) : x ≤ rexp (t * x) / (rexp 1 * t) := by
  rw [le_div_iff₀ (by positivity)]
  have h := Real.add_one_le_exp (t * x - 1)
  rw [Real.exp_sub] at h
  have he : 0 < rexp 1 := Real.exp_pos 1
  have h2 : rexp 1 * (t * x) ≤ rexp (t * x) := by
    have h3 : t * x ≤ rexp (t * x) / rexp 1 := by linarith
    rwa [le_div_iff₀ he, mul_comm] at h3
  linarith

lemma posPart_sub_le_exp {t : ℝ} (ht : 0 < t) (x a : ℝ) :
    max (x - a) 0 ≤ rexp (t * (x - a)) / (rexp 1 * t) :=
  max_le (le_exp_mul_div ht _) (by positivity)

lemma integral_posPart_sub_le_mgf (V : ℝ≥0) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, max (x - a) 0 ∂(gaussianReal 0 V)
      ≤ rexp ((V : ℝ) * t ^ 2 / 2 - t * a) / (rexp 1 * t) := by
  have hmgf : ∫ x, rexp (t * x) ∂(gaussianReal 0 V) = rexp ((V : ℝ) * t ^ 2 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := V)) t
    rw [mgf] at h
    simpa using h
  have hpt : ∀ x : ℝ, rexp (t * (x - a)) / (rexp 1 * t)
      = rexp (-(t * a)) / (rexp 1 * t) * rexp (t * x) := by
    intro x
    rw [mul_sub, sub_eq_add_neg, Real.exp_add]
    ring
  have hint : Integrable (fun x : ℝ => rexp (t * (x - a)) / (rexp 1 * t)) (gaussianReal 0 V) := by
    simp_rw [hpt]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  calc ∫ x, max (x - a) 0 ∂(gaussianReal 0 V)
      ≤ ∫ x, rexp (t * (x - a)) / (rexp 1 * t) ∂(gaussianReal 0 V) :=
        integral_mono (integrable_posPart_sub_gaussianReal V a) hint
          fun x => posPart_sub_le_exp ht x a
    _ = rexp (-(t * a)) / (rexp 1 * t) * ∫ x, rexp (t * x) ∂(gaussianReal 0 V) := by
        simp_rw [hpt]
        exact integral_const_mul _ _
    _ = rexp ((V : ℝ) * t ^ 2 / 2 - t * a) / (rexp 1 * t) := by
        rw [hmgf, sub_eq_add_neg, Real.exp_add]
        ring

lemma lintegral_tail_one_add_abs_le (V : ℝ≥0) {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ u in {u : ℝ | T ≤ |u|}, ENNReal.ofReal (1 + |u|) ∂(gaussianReal 0 V)
      ≤ ENNReal.ofReal (2 * absMomentConst 8 * (V : ℝ) ^ 4 / T ^ 7) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hpt : ∀ u ∈ {u : ℝ | T ≤ |u|},
      ENNReal.ofReal (1 + |u|) ≤ ENNReal.ofReal (2 * |u| ^ 8 / T ^ 7) := by
    intro u hu
    simp only [Set.mem_setOf_eq] at hu
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ |u| := le_trans hT hu
    have h7 : T ^ 7 ≤ |u| ^ 7 := pow_le_pow_left₀ hT0.le hu 7
    rw [le_div_iff₀ (by positivity)]
    calc (1 + |u|) * T ^ 7 ≤ (2 * |u|) * |u| ^ 7 :=
          mul_le_mul (by linarith) h7 (by positivity) (by positivity)
      _ = 2 * |u| ^ 8 := by ring
  calc ∫⁻ u in {u : ℝ | T ≤ |u|}, ENNReal.ofReal (1 + |u|) ∂(gaussianReal 0 V)
      ≤ ∫⁻ u in {u : ℝ | T ≤ |u|}, ENNReal.ofReal (2 * |u| ^ 8 / T ^ 7)
          ∂(gaussianReal 0 V) := setLIntegral_mono (by fun_prop) hpt
    _ ≤ ∫⁻ u, ENNReal.ofReal (2 * |u| ^ 8 / T ^ 7) ∂(gaussianReal 0 V) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * absMomentConst 8 * (V : ℝ) ^ 4 / T ^ 7) := by
        have hint : Integrable (fun u : ℝ => 2 * |u| ^ 8 / T ^ 7) (gaussianReal 0 V) :=
          ((integrable_abs_pow_gaussianReal V 8).const_mul 2).div_const _
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun u => by positivity)]
        congr 1
        rw [integral_div, integral_const_mul, integral_abs_pow_gaussianReal]
        have hV8 : √(V : ℝ) ^ 8 = (V : ℝ) ^ 4 := by
          rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt V.coe_nonneg]
        rw [hV8]
        ring

end RMF
end HarperUnit10

/- Source: RMF.Probability.Grouping -/
section HarperUnit11
open MeasureTheory MeasurableSpace

namespace RMF

open ProbabilityTheory

variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem iIndep_biSup_of_pairwiseDisjoint {m : ι → MeasurableSpace Ω}
    (h_le : ∀ i, m i ≤ ‹MeasurableSpace Ω›) (h_indep : iIndep m μ) {S : κ → Set ι}
    (hS : Pairwise fun k l => Disjoint (S k) (S l)) :
    iIndep (fun k => ⨆ i ∈ S k, m i) μ := by
  classical
  rw [iIndep_iff]
  intro s A
  induction s using Finset.induction_on with
  | empty =>
    
    intro _
    simpa using (iIndep_iff m μ).1 h_indep ∅ (f := fun _ => Set.univ)
      (fun i hi => by simp at hi)
  | insert k₀ s' hk₀ ih =>
    intro hA
    
    have hdisj : Disjoint (S k₀) (⋃ k ∈ s', S k) := by
      refine Set.disjoint_iUnion_right.2 fun k => Set.disjoint_iUnion_right.2 fun hk => ?_
      exact hS (fun h => hk₀ (h ▸ hk))
    have hind := indep_iSup_of_disjoint h_le h_indep hdisj
    
    have hsub : ∀ k ∈ s', (⨆ i ∈ S k, m i) ≤ ⨆ i ∈ (⋃ l ∈ s', S l), m i := by
      intro k hk
      refine iSup₂_le fun i hi => ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ ⋃ l ∈ s', S l) => m i) i
        (Set.mem_biUnion hk hi)
    have hmeas₂ : MeasurableSet[⨆ i ∈ (⋃ l ∈ s', S l), m i] (⋂ k ∈ s', A k) := by
      refine MeasurableSet.biInter (Set.to_countable _) fun k hk => ?_
      exact hsub k hk _ (hA k (Finset.mem_insert_of_mem hk))
    
    rw [Finset.set_biInter_insert, Finset.prod_insert hk₀,
      (Indep_iff _ _ _).1 hind _ _ (hA k₀ (Finset.mem_insert_self _ _)) hmeas₂,
      ih fun k hk => hA k (Finset.mem_insert_of_mem hk)]

variable {M : Type*} [MeasurableSpace M] [AddCommMonoid M] [MeasurableAdd₂ M]

theorem iIndepFun_finsetSum_of_pairwiseDisjoint {f : ι → Ω → M} (hf : ∀ i, Measurable (f i))
    (h_indep : iIndepFun f μ) {S : κ → Finset ι}
    (hS : Pairwise fun k l => Disjoint (S k) (S l)) :
    iIndepFun (fun k ω => ∑ i ∈ S k, f i ω) μ := by
  classical
  have hle : ∀ i, MeasurableSpace.comap (f i) ‹MeasurableSpace M› ≤ ‹MeasurableSpace Ω› :=
    fun i => (hf i).comap_le
  have hSset : Pairwise fun k l => Disjoint ((S k : Set ι)) ((S l : Set ι)) := by
    intro k l hkl
    exact Finset.disjoint_coe.2 (hS hkl)
  have hgroup := iIndep_biSup_of_pairwiseDisjoint hle h_indep.iIndep hSset
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hgroup fun k => ?_
  refine Measurable.comap_le (Finset.measurable_sum _ fun i hi => ?_)
  refine Measurable.of_comap_le ?_
  exact le_iSup₂ (f := fun i (_ : i ∈ (S k : Set ι)) =>
    MeasurableSpace.comap (f i) ‹MeasurableSpace M›) i hi

end RMF
end HarperUnit11

/- Source: RMF.Analysis.IteratedLog -/
section HarperUnit12
open Real

namespace RMF

noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | (k + 1), x => Real.log (iterLog k x)

@[simp] lemma iterLog_zero (x : ℝ) : iterLog 0 x = x := rfl

@[simp] lemma iterLog_succ (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) := rfl

lemma iterLog_one (x : ℝ) : iterLog 1 x = Real.log x := rfl

def IterLogGood (k : ℕ) (x : ℝ) : Prop := ∀ i ≤ k, 1 ≤ iterLog i x

lemma IterLogGood.mono {k i : ℕ} {x : ℝ} (hik : i ≤ k) (h : IterLogGood k x) :
    IterLogGood i x := fun j hj => h j (hj.trans hik)

lemma IterLogGood.one_le {k i : ℕ} {x : ℝ} (h : IterLogGood k x) (hik : i ≤ k) :
    1 ≤ iterLog i x := h i hik

lemma IterLogGood.pos {k i : ℕ} {x : ℝ} (h : IterLogGood k x) (hik : i ≤ k) :
    0 < iterLog i x := lt_of_lt_of_le one_pos (h i hik)

lemma iterLog_succ_le {k : ℕ} {x : ℝ} (h : IterLogGood (k + 1) x) :
    iterLog (k + 1) x ≤ iterLog k x := by
  rw [iterLog_succ]
  linarith [Real.log_le_sub_one_of_pos (h.pos (Nat.le_succ k))]

lemma iterLog_le_iterLog {k i : ℕ} {x : ℝ} (hik : i ≤ k) (h : IterLogGood k x) :
    iterLog k x ≤ iterLog i x := by
  induction k with
  | zero => rw [Nat.le_zero.1 hik]
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hik) with hlt | heq
      · exact le_trans (iterLog_succ_le h)
          (ih (Nat.lt_succ_iff.1 hlt) (h.mono (Nat.le_succ k)))
      · rw [heq]

lemma le_exp_natCast_of_le_pow {N c : ℝ} {k : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ Real.exp 1)
    (h : N ≤ c ^ k) : N ≤ Real.exp (k : ℝ) := by
  refine h.trans ((pow_le_pow_left₀ hc0 hc k).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul]
  ring_nf

lemma exp_natCast_le_of_pow_le {N c : ℝ} {k : ℕ} (hc : Real.exp 1 ≤ c) (h : c ^ k ≤ N) :
    Real.exp (k : ℝ) ≤ N := by
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (Real.exp_pos 1).le hc k).trans h)
  rw [← Real.exp_nat_mul]
  ring_nf

lemma exp_one_mul_le_exp (y : ℝ) : Real.exp 1 * y ≤ Real.exp y := by
  have h : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  calc Real.exp 1 * y ≤ Real.exp 1 * Real.exp (y - 1) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
    _ = Real.exp y := by rw [← Real.exp_add]; ring_nf

lemma exp_one_mul_iterLog_succ_le {k : ℕ} {x : ℝ} (h : IterLogGood (k + 1) x) :
    Real.exp 1 * iterLog (k + 1) x ≤ iterLog k x := by
  have hpos : 0 < iterLog k x := h.pos (Nat.le_succ k)
  calc Real.exp 1 * iterLog (k + 1) x ≤ Real.exp (iterLog (k + 1) x) := exp_one_mul_le_exp _
    _ = iterLog k x := by rw [iterLog_succ, Real.exp_log hpos]

lemma pow_exp_one_mul_iterLog_le {k : ℕ} {x : ℝ} (h : IterLogGood k x) :
    ∀ m ≤ k, Real.exp 1 ^ m * iterLog k x ≤ iterLog (k - m) x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have hstep := ih (by omega)
      have hidx : k - m = (k - (m + 1)) + 1 := by omega
      have hgood : IterLogGood ((k - (m + 1)) + 1) x := by
        rw [← hidx]; exact h.mono (by omega)
      have hone := exp_one_mul_iterLog_succ_le hgood
      rw [← hidx] at hone
      calc Real.exp 1 ^ (m + 1) * iterLog k x
          = Real.exp 1 * (Real.exp 1 ^ m * iterLog k x) := by ring
        _ ≤ Real.exp 1 * iterLog (k - m) x :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos 1).le
        _ ≤ iterLog (k - (m + 1)) x := hone

lemma one_sub_inv_exp_sq_pos : (0 : ℝ) < 1 - (Real.exp 1 ^ 2)⁻¹ := by
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlt : (Real.exp 1 ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact one_lt_pow₀ he1 (by norm_num)
  linarith

lemma sum_inv_sq_iterLog_le {k : ℕ} {x : ℝ} (h : IterLogGood k x) :
    ∑ i ∈ Finset.range (k + 1), 1 / iterLog i x ^ 2
      ≤ (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / iterLog k x ^ 2 := by
  have hr0 : (0 : ℝ) < (Real.exp 1 ^ 2)⁻¹ := by positivity
  have hr1 : (Real.exp 1 ^ 2)⁻¹ < 1 := by linarith [one_sub_inv_exp_sq_pos]
  have htk : 1 ≤ iterLog k x := h.one_le le_rfl
  have htkpos : (0 : ℝ) < iterLog k x := by linarith
  set r : ℝ := (Real.exp 1 ^ 2)⁻¹ with hrdef
  
  have hterm : ∀ i ∈ Finset.range (k + 1),
      1 / iterLog i x ^ 2 ≤ r ^ (k - i) / iterLog k x ^ 2 := by
    intro i hi
    have hik : i ≤ k := by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hdec := pow_exp_one_mul_iterLog_le h (k - i) (by omega)
    rw [show k - (k - i) = i from by omega] at hdec
    have hlow : (0 : ℝ) < Real.exp 1 ^ (k - i) * iterLog k x := by positivity
    have hipos : (0 : ℝ) < iterLog i x := lt_of_lt_of_le hlow hdec
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (Real.exp 1 ^ (k - i) * iterLog k x) ^ 2 ≤ iterLog i x ^ 2 := by
      exact pow_le_pow_left₀ hlow.le hdec 2
    have hrpow : r ^ (k - i) * (Real.exp 1 ^ (k - i)) ^ 2 = 1 := by
      have h2 : (Real.exp 1 ^ (k - i)) ^ 2 = (Real.exp 1 ^ 2) ^ (k - i) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hrdef, h2, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have hmul : r ^ (k - i) * ((Real.exp 1 ^ (k - i) * iterLog k x) ^ 2)
        ≤ r ^ (k - i) * iterLog i x ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hexpand : r ^ (k - i) * ((Real.exp 1 ^ (k - i) * iterLog k x) ^ 2)
        = (r ^ (k - i) * (Real.exp 1 ^ (k - i)) ^ 2) * iterLog k x ^ 2 := by ring
    rw [hexpand, hrpow, one_mul] at hmul
    linarith
  calc ∑ i ∈ Finset.range (k + 1), 1 / iterLog i x ^ 2
      ≤ ∑ i ∈ Finset.range (k + 1), r ^ (k - i) / iterLog k x ^ 2 := Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k + 1), r ^ (k - i)) / iterLog k x ^ 2 := by
        simp [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (∑ i ∈ Finset.range (k + 1), r ^ i) / iterLog k x ^ 2 := by
        congr 1
        simpa using Finset.sum_range_reflect (fun i => r ^ i) (k + 1)
    _ ≤ (1 - r)⁻¹ / iterLog k x ^ 2 := by
        have h1r : (0 : ℝ) < 1 - r := by linarith
        have hgeo : ∑ i ∈ Finset.range (k + 1), r ^ i = (1 - r ^ (k + 1)) / (1 - r) := by
          rw [geom_sum_eq (by linarith : r ≠ 1),
            div_eq_div_iff (ne_of_lt (by linarith : r - 1 < 0)) (ne_of_gt h1r)]
          ring
        have hle : ∑ i ∈ Finset.range (k + 1), r ^ i ≤ (1 - r)⁻¹ := by
          rw [hgeo, inv_eq_one_div, div_le_div_iff_of_pos_right h1r]
          linarith [pow_nonneg hr0.le (k + 1)]
        exact div_le_div_of_nonneg_right hle (by positivity)

lemma exists_maximal_iterLog_ge {x b : ℝ} (hb : 1 ≤ b) (hx : b ≤ x) :
    ∃ k : ℕ, (∀ i ≤ k, b ≤ iterLog i x) ∧ iterLog (k + 1) x < b := by
  classical
  set P : ℕ → Prop := fun K => ∀ i ≤ K, b ≤ iterLog i x with hPdef
  have hP0 : P 0 := by
    intro i hi
    rw [Nat.le_zero.1 hi, iterLog_zero]
    exact hx
  
  have hbound : ∀ K, P K → (K : ℝ) < x := by
    intro K hK
    have hgood : IterLogGood K x := fun i hi => le_trans hb (hK i hi)
    have hstep := pow_exp_one_mul_iterLog_le hgood K le_rfl
    rw [Nat.sub_self, iterLog_zero] at hstep
    have h1 : (1 : ℝ) ≤ iterLog K x := hgood.one_le le_rfl
    have h2 : Real.exp 1 ^ K ≤ Real.exp 1 ^ K * iterLog K x :=
      le_mul_of_one_le_right (by positivity) h1
    have h3 : (K : ℝ) + 1 ≤ Real.exp 1 ^ K := by
      have hE : Real.exp ((K : ℝ)) = Real.exp 1 ^ K := by
        rw [← Real.exp_nat_mul, mul_one]
      calc (K : ℝ) + 1 ≤ Real.exp ((K : ℝ)) := Real.add_one_le_exp _
        _ = Real.exp 1 ^ K := hE
    linarith
  set B : ℕ := ⌈x⌉₊ with hBdef
  refine ⟨Nat.findGreatest P B, ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le B) hP0
  · have hPk : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) hP0
    have hkB : Nat.findGreatest P B < B := by
      have h1 := hbound _ hPk
      have h2 : x ≤ (B : ℝ) := Nat.le_ceil x
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hnot : ¬P (Nat.findGreatest P B + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hkB
    have hnot2 : ¬ ∀ i ≤ Nat.findGreatest P B + 1, b ≤ iterLog i x := hnot
    push Not at hnot2
    obtain ⟨i, hi, hlt⟩ := hnot2
    rcases Nat.lt_or_ge i (Nat.findGreatest P B + 1) with hcase | hcase
    · exact absurd (hPk i (by omega)) (not_le.2 hlt)
    · rwa [show i = Nat.findGreatest P B + 1 from by omega] at hlt

end RMF
end HarperUnit12

/- Source: RMF.Analysis.TruncPow -/
section HarperUnit13
namespace RMF

noncomputable def truncPow (n : ℕ) (x : ℝ) : ℝ := max x 0 ^ n

@[simp]
lemma truncPow_zero (x : ℝ) : truncPow 0 x = 1 := pow_zero _

lemma truncPow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : truncPow n x = x ^ n := by
  rw [truncPow, max_eq_left hx]

lemma truncPow_of_nonpos {x : ℝ} (hx : x ≤ 0) {n : ℕ} (hn : n ≠ 0) : truncPow n x = 0 := by
  rw [truncPow, max_eq_right hx, zero_pow hn]

lemma truncPow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ truncPow n x := pow_nonneg (le_max_right x 0) n

lemma truncPow_le_abs_pow (n : ℕ) (x : ℝ) : truncPow n x ≤ |x| ^ n :=
  pow_le_pow_left₀ (le_max_right x 0) (max_le (le_abs_self x) (abs_nonneg x)) n

lemma continuous_truncPow (n : ℕ) : Continuous (truncPow n) :=
  (continuous_id.max continuous_const).pow n

lemma hasDerivAt_truncPow (n : ℕ) (x : ℝ) :
    HasDerivAt (truncPow (n + 2)) ((n + 2 : ℝ) * truncPow (n + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : truncPow (n + 2) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact truncPow_of_nonpos hy.le (by omega)
    rw [truncPow_of_nonpos hx.le (by omega), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [truncPow_of_nonpos le_rfl (by omega), mul_zero, hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ y : ℝ, ‖slope (truncPow (n + 2)) 0 y‖ ≤ |y| ^ (n + 1) := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [slope_def_field, truncPow_of_nonpos le_rfl (by omega), sub_zero, sub_zero,
          Real.norm_eq_abs, abs_div]
        rw [div_le_iff₀ (abs_pos.2 hy)]
        calc |truncPow (n + 2) y| = truncPow (n + 2) y := abs_of_nonneg (truncPow_nonneg _ _)
          _ ≤ |y| ^ (n + 2) := truncPow_le_abs_pow _ _
          _ = |y| ^ (n + 1) * |y| := by ring
    refine squeeze_zero_norm (fun y => hbound y) ?_
    have : Filter.Tendsto (fun y : ℝ => |y| ^ (n + 1)) (nhds 0) (nhds 0) := by
      have hc : Continuous fun y : ℝ => |y| ^ (n + 1) := (continuous_abs.pow _)
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  · have hev : truncPow (n + 2) =ᶠ[nhds x] fun y => y ^ (n + 2) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact truncPow_of_nonneg hy.le _
    rw [truncPow_of_nonneg hx.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using hasDerivAt_pow (n + 2) x

lemma differentiable_truncPow (n : ℕ) : Differentiable ℝ (truncPow (n + 2)) :=
  fun x => (hasDerivAt_truncPow n x).differentiableAt

lemma deriv_truncPow (n : ℕ) :
    deriv (truncPow (n + 2)) = fun x => (n + 2 : ℝ) * truncPow (n + 1) x :=
  funext fun x => (hasDerivAt_truncPow n x).deriv

lemma contDiff_truncPow (n : ℕ) : ContDiff ℝ n (truncPow (n + 1)) := by
  induction n with
  | zero => simpa [contDiff_zero] using continuous_truncPow 1
  | succ n ih =>
      have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; ring
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨differentiable_truncPow n, by simp, ?_⟩
      rw [deriv_truncPow n]
      have hconst : ContDiff ℝ (n : WithTop ℕ∞) (fun _ : ℝ => (n : ℝ) + 2) := contDiff_const
      exact ContDiff.mul hconst ih

end RMF
end HarperUnit13

/- Source: RMF.Probability.PrimeValues -/
section HarperUnit14
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

structure IsRMFPrimeValues (X : ℕ → Ω → ℂ) (μ : Measure Ω) : Prop where
  
  measurable : ∀ p : ℕ, p.Prime → Measurable (X p)
  
  iIndep : iIndepFun (fun p : Nat.Primes => X (p : ℕ)) μ
  
  identDistrib : ∀ p q : ℕ, p.Prime → q.Prime → IdentDistrib (X p) (X q) μ μ
  
  centered : ∀ p : ℕ, p.Prime → ∫ ω, X p ω ∂μ = 0
  
  memLp : ∀ p : ℕ, p.Prime → MemLp (X p) 2 μ

structure IsIIDPrimeValues (X : ℕ → Ω → ℂ) (ν : Measure ℂ) (μ : Measure Ω) : Prop where
  
  measurable : ∀ p : ℕ, p.Prime → Measurable (X p)
  
  iIndep : iIndepFun (fun p : Nat.Primes => X (p : ℕ)) μ
  
  hasLaw : ∀ p : ℕ, p.Prime → HasLaw (X p) ν μ

abbrev IsRademacherPrimeValues (X : ℕ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  IsIIDPrimeValues X rademacherLaw μ

abbrev IsSteinhausPrimeValues (X : ℕ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  IsIIDPrimeValues X steinhausLaw μ

theorem IsIIDPrimeValues.mul_const {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, 0 < p → Measure.map (fun z : ℂ => c p * z) ν = ν) :
    IsIIDPrimeValues (fun p ω => c p * X p ω) ν μ := by
  refine ⟨fun p hp => (hX.measurable p hp).const_mul (c p), ?_, fun p hp => ?_⟩
  · exact hX.iIndep.comp (fun p : Nat.Primes => fun z : ℂ => c (p : ℕ) * z)
      (fun _ => measurable_id.const_mul _)
  · refine ⟨((hX.measurable p hp).const_mul (c p)).aemeasurable, ?_⟩
    have hcomp : (fun ω => c p * X p ω) = (fun z : ℂ => c p * z) ∘ X p := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (hX.measurable p hp), (hX.hasLaw p hp).map_eq,
      hc p hp.pos]

theorem IsSteinhausPrimeValues.mul_unimodular {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {c : ℕ → ℂ} (hc : ∀ p, 0 < p → ‖c p‖ = 1) :
    IsSteinhausPrimeValues (fun p ω => c p * X p ω) μ :=
  hX.mul_const fun p hp => map_mul_left_steinhausLaw (hc p hp)

lemma IsIIDPrimeValues.isProbabilityMeasure {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure ν] (hX : IsIIDPrimeValues X ν μ) : IsProbabilityMeasure μ := by
  have hae := (hX.hasLaw 2 Nat.prime_two).aemeasurable
  have h : μ.map (X 2) Set.univ = 1 := by rw [(hX.hasLaw 2 Nat.prime_two).map_eq]; simp
  rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ] at h
  exact ⟨by simpa using h⟩

theorem IsIIDPrimeValues.isRMFPrimeValues {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hmem : MemLp id 2 ν) (hcent : ∫ z, z ∂ν = 0)
    (hX : IsIIDPrimeValues X ν μ) : IsRMFPrimeValues X μ where
  measurable := hX.measurable
  iIndep := hX.iIndep
  identDistrib p q hp hq :=
    ⟨(hX.hasLaw p hp).aemeasurable, (hX.hasLaw q hq).aemeasurable,
      by rw [(hX.hasLaw p hp).map_eq, (hX.hasLaw q hq).map_eq]⟩
  centered p hp := by rw [(hX.hasLaw p hp).integral_eq, hcent]
  memLp p hp := by
    have hmap : μ.map (X p) = ν := (hX.hasLaw p hp).map_eq
    have := (memLp_map_measure_iff (g := (id : ℂ → ℂ)) (f := X p) (p := 2)
      (by rw [hmap]; exact aestronglyMeasurable_id) (hX.hasLaw p hp).aemeasurable).1
      (by rwa [hmap])
    simpa [Function.comp_def] using this

theorem IsRademacherPrimeValues.isRMFPrimeValues {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) : IsRMFPrimeValues X μ :=
  IsIIDPrimeValues.isRMFPrimeValues memLp_two_rademacherLaw integral_rademacherLaw hX

lemma IsIIDPrimeValues.measurable_compMultExtension {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (n : ℕ) :
    Measurable fun ω => compMultExtension (fun p => X p ω) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [compMultExtension_apply_of_ne_zero _ hn, Finsupp.prod, Nat.support_factorization]
    exact Finset.measurable_prod _ fun p hp =>
      (hX.measurable p (Nat.prime_of_mem_primeFactors hp)).pow_const _

theorem IsIIDPrimeValues.integral_prod {𝕜 : Type*} [RCLike 𝕜] {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (g : ℕ → ℂ → 𝕜) (hg : ∀ p ∈ S, AEStronglyMeasurable (g p) ν) :
    (∫ ω, ∏ p ∈ S, g p (X p ω) ∂μ) = ∏ p ∈ S, ∫ z, g p z ∂ν := by
  have hinj : Function.Injective (fun i : S => (⟨(i : ℕ), hS i i.2⟩ : Nat.Primes)) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun p : Nat.Primes => (p : ℕ)) hab)
  have hindep : iIndepFun (fun i : S => X (i : ℕ)) μ := hX.iIndep.precomp hinj
  have hmeas : ∀ i : S, AEMeasurable (X (i : ℕ)) μ :=
    fun i => (hX.measurable i (hS i i.2)).aemeasurable
  have hgm : ∀ i : S, AEStronglyMeasurable (g i) (μ.map (X (i : ℕ))) := by
    intro i
    rw [(hX.hasLaw i (hS i i.2)).map_eq]
    exact hg i i.2
  calc (∫ ω, ∏ p ∈ S, g p (X p ω) ∂μ)
      = ∫ ω, ∏ i : S, g i (X (i : ℕ) ω) ∂μ := by
        exact integral_congr_ae (.of_forall fun ω => (Finset.prod_coe_sort S _).symm)
    _ = ∏ i : S, ∫ ω, g i (X (i : ℕ) ω) ∂μ := hindep.integral_fun_prod_comp hmeas hgm
    _ = ∏ i : S, ∫ z, g i z ∂ν :=
        Finset.prod_congr rfl fun i _ =>
          (hX.hasLaw i (hS i i.2)).integral_comp (f := g i) (hg i i.2)
    _ = ∏ p ∈ S, ∫ z, g p z ∂ν := Finset.prod_coe_sort _ fun p => ∫ z, g p z ∂ν

theorem IsIIDPrimeValues.integral_compMultExtension_mul_conj {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ ω, compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) n) ∂μ)
      = ∏ p ∈ (m * n).primeFactors,
          ∫ z, z ^ m.factorization p * (starRingEnd ℂ) (z ^ n.factorization p) ∂ν := by
  have hSp : ∀ p ∈ (m * n).primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hmS : m.primeFactors ⊆ (m * n).primeFactors := by
    rw [Nat.primeFactors_mul hm hn]; exact Finset.subset_union_left
  have hnS : n.primeFactors ⊆ (m * n).primeFactors := by
    rw [Nat.primeFactors_mul hm hn]; exact Finset.subset_union_right
  have hpt : ∀ ω : Ω, compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) n)
        = ∏ p ∈ (m * n).primeFactors,
            (X p ω ^ m.factorization p * (starRingEnd ℂ) (X p ω ^ n.factorization p)) := by
    intro ω
    rw [compMultExtension_apply_eq_prod _ hm hmS, compMultExtension_apply_eq_prod _ hn hnS,
      map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  exact hX.integral_prod hSp
    (fun p z => z ^ m.factorization p * (starRingEnd ℂ) (z ^ n.factorization p))
    fun p _ => Continuous.aestronglyMeasurable (by fun_prop)

lemma IsIIDPrimeValues.measurable_squarefreeExtension {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (n : ℕ) :
    Measurable fun ω => squarefreeExtension (fun p => X p ω) n := by
  by_cases hn : Squarefree n
  · simp only [squarefreeExtension_apply_of_squarefree _ hn]
    exact Finset.measurable_prod _ fun p hp => hX.measurable p (Nat.prime_of_mem_primeFactors hp)
  · simp only [squarefreeExtension_apply_of_not_squarefree _ hn]
    exact measurable_const

theorem IsIIDPrimeValues.identDistrib_family {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℕ → Ω → ℂ} {Y : ℕ → Ω' → ℂ} {ν : Measure ℂ} {μ : Measure Ω} {μ' : Measure Ω'}
    (hX : IsIIDPrimeValues X ν μ) (hY : IsIIDPrimeValues Y ν μ') :
    ProbabilityTheory.IdentDistrib (fun ω (p : Nat.Primes) => X (p : ℕ) ω)
      (fun ω (p : Nat.Primes) => Y (p : ℕ) ω) μ μ' :=
  ProbabilityTheory.IdentDistrib.pi
    (fun p => (hX.hasLaw (p : ℕ) p.2).identDistrib (hY.hasLaw (p : ℕ) p.2))
    hX.iIndep hY.iIndep

theorem IsIIDPrimeValues.integral_comp_eq {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℕ → Ω → ℂ} {Y : ℕ → Ω' → ℂ} {ν : Measure ℂ} {μ : Measure Ω} {μ' : Measure Ω'}
    (hX : IsIIDPrimeValues X ν μ) (hY : IsIIDPrimeValues Y ν μ')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : (Nat.Primes → ℂ) → E} (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun p => X (p : ℕ) ω) ∂μ = ∫ ω, Φ (fun p => Y (p : ℕ) ω) ∂μ' :=
  ((hX.identDistrib_family hY).comp hΦ).integral_eq

theorem IsIIDPrimeValues.integral_comp_mul_const {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, 0 < p → Measure.map (fun z : ℂ => c p * z) ν = ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : (Nat.Primes → ℂ) → E} (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun p => c (p : ℕ) * X (p : ℕ) ω) ∂μ = ∫ ω, Φ (fun p => X (p : ℕ) ω) ∂μ :=
  (hX.mul_const hc).integral_comp_eq hX hΦ

theorem IsSteinhausPrimeValues.integral_comp_rotate {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {c : ℕ → ℂ} (hc : ∀ p, 0 < p → ‖c p‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : (Nat.Primes → ℂ) → E} (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun p => c (p : ℕ) * X (p : ℕ) ω) ∂μ = ∫ ω, Φ (fun p => X (p : ℕ) ω) ∂μ :=
  hX.integral_comp_mul_const (fun p hp => map_mul_left_steinhausLaw (hc p hp)) hΦ

end RMF
end HarperUnit14

/- Source: RMF.Analysis.PartialSumBounds -/
section HarperUnit15
open MeasureTheory

open scoped ENNReal FourierTransform

namespace RMF

variable (σ : ℝ) (a : ℕ → ℂ)

noncomputable def coeffWeight (n : ℕ) : ℝ := ‖a n‖ / (n : ℝ) ^ σ

lemma coeffWeight_nonneg (n : ℕ) : 0 ≤ coeffWeight σ a n := by
  unfold coeffWeight
  positivity

lemma rpow_sq_eq {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) ^ σ) ^ 2 = (n : ℝ) ^ (2 * σ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ σ) 2, ← Real.rpow_mul hn0.le]
  norm_num
  rw [mul_comm]

lemma sqrt_coeffWeight_mul_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (coeffWeight σ a n) * Real.sqrt (coeffWeight σ a n * (n : ℝ) ^ (2 * σ))
      = ‖a n‖ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) ^ σ) ≠ 0 := (Real.rpow_pos_of_pos hn0 σ).ne'
  rw [← Real.sqrt_mul (coeffWeight_nonneg σ a n)]
  have hval : coeffWeight σ a n * (coeffWeight σ a n * (n : ℝ) ^ (2 * σ)) = ‖a n‖ ^ 2 := by
    rw [← rpow_sq_eq σ hn]
    unfold coeffWeight
    field_simp
  rw [hval, Real.sqrt_sq (norm_nonneg _)]

lemma norm_sum_Icc_sq_le (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2
      ≤ (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n)
        * ∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n * (n : ℝ) ^ (2 * σ) := by
  have hnn : ∀ n : ℕ, 0 ≤ coeffWeight σ a n * (n : ℝ) ^ (2 * σ) := fun n =>
    mul_nonneg (coeffWeight_nonneg σ a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖a n‖
      ≤ Real.sqrt (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n)
        * Real.sqrt (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n * (n : ℝ) ^ (2 * σ)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
      (Real.sum_sqrt_mul_sqrt_le _ (coeffWeight_nonneg σ a) hnn)
    exact (sqrt_coeffWeight_mul_sqrt σ a n (Finset.mem_Icc.1 hn).1).symm
  calc ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2
      ≤ (∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Real.sqrt (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n)
          * Real.sqrt (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n * (n : ℝ) ^ (2 * σ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum 2
    _ = (∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n)
          * ∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n * (n : ℝ) ^ (2 * σ) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun n _ => coeffWeight_nonneg σ a n),
          Real.sq_sqrt (Finset.sum_nonneg fun n _ => hnn n)]

lemma sum_coeffWeight_le_tsum (ha : Summable (coeffWeight σ a)) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n ≤ ∑' n, coeffWeight σ a n :=
  ha.sum_le_tsum _ (fun n _ => coeffWeight_nonneg σ a n)

lemma norm_sum_Icc_sq_le_tsum_mul (ha : Summable (coeffWeight σ a)) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2
      ≤ (∑' n, coeffWeight σ a n) * ∑ n ∈ Finset.Icc 1 N, coeffWeight σ a n * (n : ℝ) ^ (2 * σ) :=
  le_trans (norm_sum_Icc_sq_le σ a N)
    (mul_le_mul_of_nonneg_right (sum_coeffWeight_le_tsum σ a ha N)
      (Finset.sum_nonneg fun n _ =>
        mul_nonneg (coeffWeight_nonneg σ a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))

lemma integrableOn_div_rpow {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => k / u ^ (1 + ρ)) (Set.Ioi c) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (a := -(1 + ρ)) (by linarith) hc).const_mul k)
    (fun u hu => ?_) measurableSet_Ioi
  have hu0 : (0 : ℝ) < u := lt_trans hc (Set.mem_Ioi.1 hu)
  rw [Real.rpow_neg hu0.le]
  ring

lemma integral_div_rpow {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ} {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi c, k / u ^ (1 + ρ) = k * c ^ (-ρ) / ρ := by
  have hcongr : ∀ u ∈ Set.Ioi c, k / u ^ (1 + ρ) = k * u ^ (-(1 + ρ) : ℝ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans hc (Set.mem_Ioi.1 hu)
    rw [Real.rpow_neg hu0.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hc, show -(1 + ρ) + 1 = -ρ by ring]
  field_simp

lemma lintegral_ofReal_div_rpow {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ} (hk : 0 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi c, ENNReal.ofReal (k / u ^ (1 + ρ))
      = ENNReal.ofReal (k * c ^ (-ρ) / ρ) := by
  rw [← integral_div_rpow hρ (k := k) hc]
  refine (ofReal_integral_eq_lintegral_ofReal (integrableOn_div_rpow hρ hc) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact div_nonneg hk (Real.rpow_nonneg (lt_trans hc hu).le _)

theorem lintegral_normSq_partialSum_le (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ))
      ≤ ENNReal.ofReal ((∑' n, coeffWeight σ a n) ^ 2 / (2 * σ)) := by
  have hσ2 : (0 : ℝ) < 2 * σ := by linarith
  have hS0 : 0 ≤ ∑' n, coeffWeight σ a n := tsum_nonneg (coeffWeight_nonneg σ a)
  set S : ℝ := ∑' n, coeffWeight σ a n with hSdef
  set F : ℕ → ℝ → ℝ≥0∞ := fun n u => Set.indicator (Set.Ici (n : ℝ))
    (fun u => ENNReal.ofReal (S * (coeffWeight σ a n * (n : ℝ) ^ (2 * σ)) / u ^ (1 + 2 * σ))) u
    with hFdef
  have hnn : ∀ n : ℕ, 0 ≤ S * (coeffWeight σ a n * (n : ℝ) ^ (2 * σ)) := fun n =>
    mul_nonneg hS0 (mul_nonneg (coeffWeight_nonneg σ a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hmeas : ∀ n, AEMeasurable (F n) (volume : Measure ℝ) := fun n =>
    (Measurable.indicator (ENNReal.measurable_ofReal.comp (by fun_prop))
      measurableSet_Ici).aemeasurable
  
  have hval : ∀ n : ℕ, ∫⁻ u, F n u = ENNReal.ofReal (S * coeffWeight σ a n / (2 * σ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hFdef, coeffWeight, Real.zero_rpow hσ.ne']
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnne : ((n : ℝ) ^ (2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      simp only [hFdef]
      rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
        lintegral_ofReal_div_rpow hσ2 (hnn n) hn0]
      congr 1
      rw [Real.rpow_neg hn0.le]
      field_simp
  
  have hdom : ∀ u : ℝ,
      ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ)) ≤ ∑' n, F n u := by
    intro u
    rcases le_or_gt u 0 with hu | hu
    · have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
      simp [hfl]
    · have hsupp : ∀ n ∉ Finset.range (⌊u⌋₊ + 1), F n u = 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        push Not at hn
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_Ici, not_le]
        have hlt : (⌊u⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.lt_floor_add_one u]
      have hmem : ∀ n ∈ Finset.range (⌊u⌋₊ + 1),
          F n u = ENNReal.ofReal
            (S * (coeffWeight σ a n * (n : ℝ) ^ (2 * σ)) / u ^ (1 + 2 * σ)) := by
        intro n hn
        rw [Finset.mem_range] at hn
        refine Set.indicator_of_mem ?_ _
        exact Set.mem_Ici.2 ((Nat.le_floor_iff hu.le).1 (by omega))
      have hsplit : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, coeffWeight σ a n * (n : ℝ) ^ (2 * σ)
          = ∑ n ∈ Finset.range (⌊u⌋₊ + 1), coeffWeight σ a n * (n : ℝ) ^ (2 * σ) := by
        refine Finset.sum_subset (fun n hn => ?_) (fun n hnt hns => ?_)
        · rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at hnt
          simp only [Finset.mem_Icc, not_and, not_le] at hns
          have hz : n = 0 := by by_contra h; exact absurd (hns (by omega)) (by omega)
          simp [hz, coeffWeight, Real.zero_rpow hσ.ne']
      rw [tsum_eq_sum hsupp, Finset.sum_congr rfl hmem,
        ← ENNReal.ofReal_sum_of_nonneg
          (fun n _ => div_nonneg (hnn n) (Real.rpow_nonneg hu.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hsplit]
      exact div_le_div_of_nonneg_right (norm_sum_Icc_sq_le_tsum_mul σ a ha ⌊u⌋₊)
        (Real.rpow_nonneg hu.le _)
  calc ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ))
      ≤ ∫⁻ u, ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ u, ∑' n, F n u := lintegral_mono hdom
    _ = ∑' n, ∫⁻ u, F n u := lintegral_tsum hmeas
    _ = ∑' n, ENNReal.ofReal (S * coeffWeight σ a n / (2 * σ)) := by simp_rw [hval]
    _ = ENNReal.ofReal (∑' n, S * coeffWeight σ a n / (2 * σ)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => div_nonneg (mul_nonneg hS0 (coeffWeight_nonneg σ a n)) hσ2.le)
          (((ha.mul_left S).div_const (2 * σ)))).symm
    _ = ENNReal.ofReal (S ^ 2 / (2 * σ)) := by
        simp_rw [div_eq_mul_inv, tsum_mul_right, tsum_mul_left, ← hSdef, sq]

lemma measurable_normSq_partialSum :
    Measurable fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ) := by
  refine Measurable.div ?_ (by fun_prop)
  exact ((measurable_from_top (f := fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2)).comp
    (Nat.measurable_floor : Measurable (Nat.floor : ℝ → ℕ)))

lemma nonneg_normSq_partialSum {u : ℝ} (hu : 0 < u) :
    0 ≤ ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ) :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg hu.le _)

theorem integrableOn_normSq_partialSum (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    IntegrableOn (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ))
      (Set.Ioi (0 : ℝ)) := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact nonneg_normSq_partialSum σ a hu
  refine ⟨(measurable_normSq_partialSum σ a).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hae]
  exact lt_of_le_of_lt (lintegral_normSq_partialSum_le σ a hσ ha) ENNReal.ofReal_lt_top

lemma norm_eq_coeffWeight_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    coeffWeight σ a n * (n : ℝ) ^ σ = ‖a n‖ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) ^ σ) ≠ 0 := (Real.rpow_pos_of_pos hn0 σ).ne'
  unfold coeffWeight
  field_simp

theorem lintegral_norm_partialSum_le (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ))
      ≤ ENNReal.ofReal ((∑' n, coeffWeight σ a n) / σ) := by
  have hS0 : 0 ≤ ∑' n, coeffWeight σ a n := tsum_nonneg (coeffWeight_nonneg σ a)
  set G : ℕ → ℝ → ℝ≥0∞ := fun n u => Set.indicator (Set.Ici (n : ℝ))
    (fun u => ENNReal.ofReal (coeffWeight σ a n * (n : ℝ) ^ σ / u ^ (1 + σ))) u with hGdef
  have hnn : ∀ n : ℕ, 0 ≤ coeffWeight σ a n * (n : ℝ) ^ σ := fun n =>
    mul_nonneg (coeffWeight_nonneg σ a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hmeas : ∀ n, AEMeasurable (G n) (volume : Measure ℝ) := fun n =>
    (Measurable.indicator (ENNReal.measurable_ofReal.comp (by fun_prop))
      measurableSet_Ici).aemeasurable
  have hval : ∀ n : ℕ, ∫⁻ u, G n u = ENNReal.ofReal (coeffWeight σ a n / σ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hGdef, coeffWeight, Real.zero_rpow hσ.ne']
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnne : ((n : ℝ) ^ σ) ≠ 0 := (Real.rpow_pos_of_pos hn0 σ).ne'
      simp only [hGdef]
      rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
        lintegral_ofReal_div_rpow hσ (hnn n) hn0]
      congr 1
      rw [Real.rpow_neg hn0.le]
      field_simp
  have hdom : ∀ u : ℝ,
      ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ)) ≤ ∑' n, G n u := by
    intro u
    rcases le_or_gt u 0 with hu | hu
    · have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
      simp [hfl]
    · have hsupp : ∀ n ∉ Finset.range (⌊u⌋₊ + 1), G n u = 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        push Not at hn
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_Ici, not_le]
        have hlt : (⌊u⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.lt_floor_add_one u]
      have hmem : ∀ n ∈ Finset.range (⌊u⌋₊ + 1),
          G n u = ENNReal.ofReal (coeffWeight σ a n * (n : ℝ) ^ σ / u ^ (1 + σ)) := by
        intro n hn
        rw [Finset.mem_range] at hn
        refine Set.indicator_of_mem ?_ _
        exact Set.mem_Ici.2 ((Nat.le_floor_iff hu.le).1 (by omega))
      have hsplit : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, coeffWeight σ a n * (n : ℝ) ^ σ
          = ∑ n ∈ Finset.range (⌊u⌋₊ + 1), coeffWeight σ a n * (n : ℝ) ^ σ := by
        refine Finset.sum_subset (fun n hn => ?_) (fun n hnt hns => ?_)
        · rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at hnt
          simp only [Finset.mem_Icc, not_and, not_le] at hns
          have hz : n = 0 := by by_contra h; exact absurd (hns (by omega)) (by omega)
          simp [hz, coeffWeight, Real.zero_rpow hσ.ne']
      rw [tsum_eq_sum hsupp, Finset.sum_congr rfl hmem,
        ← ENNReal.ofReal_sum_of_nonneg
          (fun n _ => div_nonneg (hnn n) (Real.rpow_nonneg hu.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_div, ← hsplit]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _)
      refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
      exact (norm_eq_coeffWeight_mul_rpow σ a (Finset.mem_Icc.1 hn).1).symm
  calc ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ))
      ≤ ∫⁻ u, ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ u, ∑' n, G n u := lintegral_mono hdom
    _ = ∑' n, ∫⁻ u, G n u := lintegral_tsum hmeas
    _ = ∑' n, ENNReal.ofReal (coeffWeight σ a n / σ) := by simp_rw [hval]
    _ = ENNReal.ofReal (∑' n, coeffWeight σ a n / σ) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => div_nonneg (coeffWeight_nonneg σ a n) hσ.le) (ha.div_const σ)).symm
    _ = ENNReal.ofReal ((∑' n, coeffWeight σ a n) / σ) := by
        simp_rw [div_eq_mul_inv, tsum_mul_right]

lemma measurable_norm_partialSum :
    Measurable fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ) := by
  refine Measurable.div ?_ (by fun_prop)
  exact (measurable_from_top (f := fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, a n‖)).comp
    Nat.measurable_floor

lemma nonneg_norm_partialSum {u : ℝ} (hu : 0 < u) :
    0 ≤ ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ) :=
  div_nonneg (norm_nonneg _) (Real.rpow_nonneg hu.le _)

theorem integrableOn_norm_partialSum (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    IntegrableOn (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ))
      (Set.Ioi (0 : ℝ)) := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact nonneg_norm_partialSum σ a hu
  refine ⟨(measurable_norm_partialSum σ a).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hae]
  exact lt_of_le_of_lt (lintegral_norm_partialSum_le σ a hσ ha) ENNReal.ofReal_lt_top

noncomputable def mellinTerm (s : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  if n = 0 then 0 else Set.indicator (Set.Ici (n : ℝ)) (fun u => a n * (u : ℂ) ^ (-s - 1)) u

lemma integral_Ioi_cpow_neg_sub_one {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi c, (u : ℂ) ^ (-s - 1) = (c : ℂ) ^ (-s) / s := by
  have hre : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  rw [integral_Ioi_cpow_of_lt hre hc, show -s - 1 + 1 = -s by ring, neg_div_neg_eq]

lemma integral_mellinTerm {s : ℂ} (hs : 0 < s.re) (hs0 : s ≠ 0) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), mellinTerm a s n u = a n / (n : ℂ) ^ s / s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mellinTerm, Complex.zero_cpow hs0]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ici (n : ℝ) = Set.Ici (n : ℝ) :=
      Set.inter_eq_right.2 (fun u hu => lt_of_lt_of_le hn0 (Set.mem_Ici.1 hu))
    simp only [mellinTerm, if_neg hn.ne']
    rw [setIntegral_indicator measurableSet_Ici, hsub,
      setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul,
      integral_Ioi_cpow_neg_sub_one hs hn0, Complex.cpow_neg, Complex.ofReal_natCast]
    field_simp

lemma lintegral_enorm_mellinTerm (hσ : 0 < σ) {s : ℂ} (hs : s.re = σ) (n : ℕ) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ‖mellinTerm a s n u‖ₑ
      = ENNReal.ofReal (coeffWeight σ a n / σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mellinTerm, coeffWeight, Real.zero_rpow hσ.ne']
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnne : ((n : ℝ) ^ σ) ≠ 0 := (Real.rpow_pos_of_pos hn0 σ).ne'
    have hsub : Set.Ici (n : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ici (n : ℝ) :=
      Set.inter_eq_left.2 (fun u hu => lt_of_lt_of_le hn0 (Set.mem_Ici.1 hu))
    have hpt : ∀ u ∈ Set.Ici (n : ℝ),
        ‖a n * (u : ℂ) ^ (-s - 1)‖ₑ = ENNReal.ofReal (‖a n‖ / u ^ (1 + σ)) := by
      intro u hu
      have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hn0 (Set.mem_Ici.1 hu)
      rw [← ofReal_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
        show (-s - 1).re = -(1 + σ) by
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, hs]; ring,
        Real.rpow_neg hu0.le]
      ring_nf
    have henorm : (fun u : ℝ =>
        ‖Set.indicator (Set.Ici (n : ℝ)) (fun u => a n * (u : ℂ) ^ (-s - 1)) u‖ₑ)
        = Set.indicator (Set.Ici (n : ℝ)) (fun u => ‖a n * (u : ℂ) ^ (-s - 1)‖ₑ) :=
      (Set.indicator_comp_of_zero (g := fun z : ℂ => ‖z‖ₑ) (by simp)).symm
    simp only [mellinTerm, if_neg hn.ne']
    rw [henorm, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hsub,
      setLIntegral_congr_fun measurableSet_Ici hpt, setLIntegral_congr Ioi_ae_eq_Ici.symm,
      lintegral_ofReal_div_rpow hσ (norm_nonneg _) hn0]
    congr 1
    rw [Real.rpow_neg hn0.le]
    unfold coeffWeight
    field_simp

lemma measurable_mellinTerm (s : ℂ) (n : ℕ) : Measurable (mellinTerm a s n) := by
  unfold mellinTerm
  split
  · exact measurable_const
  · exact Measurable.indicator (by fun_prop) measurableSet_Ici

theorem integral_partialSum_cpow (hσ : 0 < σ) (ha : Summable (coeffWeight σ a))
    {s : ℂ} (hs : s.re = σ) :
    ∫ u in Set.Ioi (0 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * (u : ℂ) ^ (-s - 1)
      = (∑' n : ℕ, a n / (n : ℂ) ^ s) / s := by
  have hsre : 0 < s.re := by rw [hs]; exact hσ
  have hs0 : s ≠ 0 := fun h => by simp [h] at hsre
  
  have hptwise : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * (u : ℂ) ^ (-s - 1)
        = ∑' n, mellinTerm a s n u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hsupp : ∀ n ∉ Finset.Icc 1 ⌊u⌋₊, mellinTerm a s n u = 0 := by
      intro n hn
      simp only [Finset.mem_Icc, not_and, not_le] at hn
      unfold mellinTerm
      split
      · rfl
      · rename_i hne
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_Ici, not_le]
        have hlt : ⌊u⌋₊ < n := hn (Nat.one_le_iff_ne_zero.2 hne)
        have hc : (⌊u⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith [Nat.lt_floor_add_one u]
    have hmem : ∀ n ∈ Finset.Icc 1 ⌊u⌋₊, mellinTerm a s n u = a n * (u : ℂ) ^ (-s - 1) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold mellinTerm
      rw [if_neg (by omega)]
      exact Set.indicator_of_mem (Set.mem_Ici.2 ((Nat.le_floor_iff hu0.le).1 hn.2)) _
    rw [tsum_eq_sum hsupp, Finset.sum_congr rfl hmem, ← Finset.sum_mul]
  
  have hfin : ∑' n, ∫⁻ u in Set.Ioi (0 : ℝ), ‖mellinTerm a s n u‖ₑ ≠ ∞ := by
    simp_rw [lintegral_enorm_mellinTerm σ a hσ hs]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (coeffWeight_nonneg σ a n) hσ.le) (ha.div_const σ)]
    exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ioi hptwise,
    integral_tsum (fun n => (measurable_mellinTerm a s n).aestronglyMeasurable) hfin]
  simp_rw [integral_mellinTerm a hsre hs0]
  exact tsum_div_const

lemma image_exp_univ : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
  rw [Set.image_univ, Real.range_exp]

lemma exp_rpow (v c : ℝ) : Real.exp v ^ c = Real.exp (v * c) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp]

lemma integral_Ioi_eq_integral_exp (φ : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), φ u = ∫ v : ℝ, Real.exp v * φ (Real.exp v) := by
  rw [← image_exp_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp only [abs_of_pos (Real.exp_pos _), smul_eq_mul, Measure.restrict_univ]

lemma integrableOn_Ioi_iff_integrable_exp (φ : ℝ → ℝ) :
    IntegrableOn φ (Set.Ioi (0 : ℝ)) ↔ Integrable fun v : ℝ => Real.exp v * φ (Real.exp v) := by
  rw [← image_exp_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp only [abs_of_pos (Real.exp_pos _), smul_eq_mul, IntegrableOn, Measure.restrict_univ]

noncomputable def logPartialSum (v : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n) * (Real.exp (-σ * v) : ℂ)

lemma norm_logPartialSum (v : ℝ) :
    ‖logPartialSum σ a v‖
      = Real.exp (-σ * v) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ := by
  rw [logPartialSum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  ring

lemma measurable_logPartialSum : Measurable (logPartialSum σ a) := by
  unfold logPartialSum
  refine Measurable.mul ?_ (by fun_prop)
  exact ((measurable_from_top (f := fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a n))).comp
    (Nat.measurable_floor.comp Real.measurable_exp))

lemma exp_mul_norm_eq (v : ℝ) :
    Real.exp v * (‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ / Real.exp v ^ (1 + σ))
      = ‖logPartialSum σ a v‖ := by
  have h : Real.exp v / Real.exp (v * (1 + σ)) = Real.exp (-σ * v) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [norm_logPartialSum, exp_rpow]
  calc Real.exp v * (‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ / Real.exp (v * (1 + σ)))
      = (Real.exp v / Real.exp (v * (1 + σ)))
          * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ := by ring
    _ = Real.exp (-σ * v) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ := by rw [h]

lemma exp_mul_normSq_eq (v : ℝ) :
    Real.exp v * (‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ ^ 2 / Real.exp v ^ (1 + 2 * σ))
      = ‖logPartialSum σ a v‖ ^ 2 := by
  have h : Real.exp v / Real.exp (v * (1 + 2 * σ)) = Real.exp (-σ * v) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [norm_logPartialSum, exp_rpow]
  calc Real.exp v * (‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ ^ 2 / Real.exp (v * (1 + 2 * σ)))
      = (Real.exp v / Real.exp (v * (1 + 2 * σ)))
          * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖ ^ 2 := by ring
    _ = (Real.exp (-σ * v) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n‖) ^ 2 := by
        rw [h]; ring

lemma integral_normSq_logPartialSum :
    ∫ v : ℝ, ‖logPartialSum σ a v‖ ^ 2
      = ∫ u in Set.Ioi (0 : ℝ), ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ) := by
  rw [integral_Ioi_eq_integral_exp]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun v => (exp_mul_normSq_eq σ a v).symm)

lemma integrable_logPartialSum (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    Integrable (logPartialSum σ a) :=
  (integrable_norm_iff (measurable_logPartialSum σ a).aestronglyMeasurable).1
    (((integrableOn_Ioi_iff_integrable_exp
      (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ / u ^ (1 + σ))).1
        (integrableOn_norm_partialSum σ a hσ ha)).congr
      (Filter.Eventually.of_forall (exp_mul_norm_eq σ a)))

lemma memLp_two_logPartialSum (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    MemLp (logPartialSum σ a) 2 :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_logPartialSum σ a).aestronglyMeasurable).2
    (((integrableOn_Ioi_iff_integrable_exp
      (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ))).1
        (integrableOn_normSq_partialSum σ a hσ ha)).congr
      (Filter.Eventually.of_forall (exp_mul_normSq_eq σ a)))

lemma integral_Ioi_eq_integral_exp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F) :
    ∫ u in Set.Ioi (0 : ℝ), φ u = ∫ v : ℝ, Real.exp v • φ (Real.exp v) := by
  rw [← image_exp_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp only [abs_of_pos (Real.exp_pos _), Measure.restrict_univ]

theorem fourier_logPartialSum (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) (ξ : ℝ) :
    𝓕 (logPartialSum σ a) ξ
      = (∑' n : ℕ, a n / (n : ℂ) ^ ((σ : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I))
        / ((σ : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) := by
  set s : ℂ := (σ : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I with hsdef
  have hs : s.re = σ := by simp [hsdef]
  rw [← integral_partialSum_cpow σ a hσ ha hs, integral_Ioi_eq_integral_exp_smul, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hpos : (0 : ℝ) < Real.exp v := Real.exp_pos v
  have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have hlog : Complex.log ((Real.exp v : ℝ) : ℂ) = (v : ℂ) := by
    rw [← Complex.ofReal_log hpos.le, Real.log_exp]
  simp only [logPartialSum]
  have hinner : (inner ℝ v ξ : ℝ) = v * ξ := Real.inner_apply v ξ
  rw [Complex.cpow_def_of_ne_zero hne, hlog, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_exp, hinner]
  simp only [show ∀ z w x : ℂ, Complex.exp z * (w * Complex.exp x) = w * Complex.exp (z + x)
    from fun z w x => by rw [Complex.exp_add]; ring]
  congr 1
  simp only [hsdef]
  push_cast
  ring_nf

theorem integral_normSq_partialSum_eq_line (hσ : 0 < σ) (ha : Summable (coeffWeight σ a)) :
    ∫ u in Set.Ioi (0 : ℝ), ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * σ)
      = (2 * Real.pi)⁻¹ * ∫ t : ℝ,
          ‖(∑' n : ℕ, a n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))
            / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hkey : ∀ t : ℝ,
      ‖(∑' n : ℕ, a n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))
        / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        = ‖𝓕 (logPartialSum σ a) ((2 * Real.pi)⁻¹ * t)‖ ^ 2 := by
    intro t
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have harg : ((σ : ℂ) + 2 * (Real.pi : ℂ) * ((((2 * Real.pi)⁻¹ * t : ℝ)) : ℂ) * Complex.I)
        = (σ : ℂ) + (t : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [fourier_logPartialSum σ a hσ ha, harg]
  rw [← integral_normSq_logPartialSum σ a,
    ← integral_normSq_fourier (integrable_logPartialSum σ a hσ ha)
      (memLp_two_logPartialSum σ a hσ ha)]
  simp_rw [hkey]
  rw [MeasureTheory.Measure.integral_comp_mul_left
    (fun ξ => ‖𝓕 (logPartialSum σ a) ξ‖ ^ 2) (2 * Real.pi)⁻¹, inv_inv,
    abs_of_pos hpi, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]

lemma coeffWeight_half (n : ℕ) : coeffWeight (1 / 2) a n = ‖a n‖ / Real.sqrt n := by
  rw [coeffWeight, Real.sqrt_eq_rpow]

theorem integrableOn_normSq_partialSum_half
    (ha : Summable fun n : ℕ => ‖a n‖ / Real.sqrt n) :
    IntegrableOn (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hw : coeffWeight (1 / 2) a = fun n : ℕ => ‖a n‖ / Real.sqrt n :=
    funext (coeffWeight_half a)
  have haw : Summable (coeffWeight (1 / 2) a) := by rw [hw]; exact ha
  refine (integrableOn_normSq_partialSum (1 / 2) a hσ haw).congr_fun
    (fun u hu => ?_) measurableSet_Ioi
  simp only [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

theorem integral_normSq_partialSum_eq_line_half
    (ha : Summable fun n : ℕ => ‖a n‖ / Real.sqrt n) :
    ∫ u in Set.Ioi (0 : ℝ), ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ 2
      = (2 * Real.pi)⁻¹ * ∫ t : ℝ,
          ‖(∑' n : ℕ, a n / (n : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I))
            / (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hw : coeffWeight (1 / 2) a = fun n : ℕ => ‖a n‖ / Real.sqrt n :=
    funext (coeffWeight_half a)
  have haw : Summable (coeffWeight (1 / 2) a) := by rw [hw]; exact ha
  have hkey := integral_normSq_partialSum_eq_line (1 / 2) a hσ haw
  have hL : ∫ u in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ (1 + 2 * (1 / 2 : ℝ))
      = ∫ u in Set.Ioi (0 : ℝ), ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← hL, hkey]
  norm_num

end RMF
end HarperUnit15

/- Source: RMF.Probability.MatchingGaussian -/
section HarperUnit16
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace RMF

noncomputable def matchingVar (m₁ m₂ : ℝ) : ℝ≥0 := (m₂ - m₁ ^ 2).toNNReal

lemma coe_matchingVar {m₁ m₂ : ℝ} (h : m₁ ^ 2 ≤ m₂) :
    (matchingVar m₁ m₂ : ℝ) = m₂ - m₁ ^ 2 :=
  Real.coe_toNNReal _ (by linarith)

lemma integral_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : Measurable Y) (hlaw : Q.map Y = gaussianReal m v) :
    ∫ ω, Y ω ∂Q = m := by
  have h1 : (∫ y, y ∂(Q.map Y)) = ∫ ω, Y ω ∂Q :=
    integral_map hY.aemeasurable (by fun_prop)
  rw [← h1, hlaw, integral_id_gaussianReal]

lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hY : Measurable Y) (hlaw : Q.map Y = gaussianReal m v) :
    ∫ ω, Y ω * Y ω ∂Q = (v : ℝ) + m ^ 2 := by
  have hmem : MemLp Y 2 Q := by
    have hiff := memLp_map_measure_iff (μ := Q) (f := Y) (g := fun x : ℝ => x) (p := 2)
      (by fun_prop) hY.aemeasurable
    have hgauss : MemLp (fun x : ℝ => x) 2 (Q.map Y) := by
      rw [hlaw]; exact memLp_id_gaussianReal 2
    exact hiff.mp hgauss
  have hvar : Var[Y; Q] = (v : ℝ) := by
    have hmap : Var[fun x : ℝ => x; Q.map Y] = Var[(fun x : ℝ => x) ∘ Y; Q] :=
      variance_map (by fun_prop) hY.aemeasurable
    rw [hlaw, variance_fun_id_gaussianReal] at hmap
    exact hmap.symm
  have hmean : ∫ ω, Y ω ∂Q = m := integral_of_hasLaw_gaussianReal hY hlaw
  have hsub := variance_eq_sub hmem
  rw [hvar, hmean] at hsub
  have hpow : (∫ ω, (Y ^ 2) ω ∂Q) = ∫ ω, Y ω * Y ω ∂Q := by
    simp only [Pi.pow_apply, pow_two]
  rw [hpow] at hsub
  linarith

theorem exists_gaussian_matching_moments {ι : Type u} (m₁ m₂ : ι → ℝ)
    (h : ∀ i, m₁ i ^ 2 ≤ m₂ i) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (Q : Measure Ω') (Y : ι → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ i, Measurable (Y i)) ∧ iIndepFun Y Q ∧
        (∀ i, Q.map (Y i) = gaussianReal (m₁ i) (matchingVar (m₁ i) (m₂ i))) ∧
        (∀ i, ∫ ω, Y i ω ∂Q = m₁ i) ∧
        (∀ i, ∫ ω, Y i ω * Y i ω ∂Q = m₂ i) := by
  obtain ⟨Ω', mΩ', Q, Y, hYm, hYlaw, hYind, hQ⟩ :=
    exists_hasLaw_indepFun (fun _ : ι => ℝ)
      (fun i => gaussianReal (m₁ i) (matchingVar (m₁ i) (m₂ i)))
  refine ⟨Ω', mΩ', Q, Y, hQ, hYm, hYind, fun i => (hYlaw i).map_eq, fun i => ?_, fun i => ?_⟩
  · exact integral_of_hasLaw_gaussianReal (hYm i) (hYlaw i).map_eq
  · rw [integral_sq_of_hasLaw_gaussianReal (hYm i) (hYlaw i).map_eq, coe_matchingVar (h i)]
    ring

lemma sq_integral_le_integral_mul_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω * X ω ∂P := by
  have hnn := variance_nonneg X P
  have hsub := variance_eq_sub hX
  have hpow : (∫ ω, (X ^ 2) ω ∂P) = ∫ ω, X ω * X ω ∂P := by
    simp only [Pi.pow_apply, pow_two]
  rw [hpow] at hsub
  linarith

lemma add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), mul_nonneg ha hb]

lemma integral_abs_cube_gaussianReal_le (m : ℝ) (v : ℝ≥0) :
    ∫ x, |x| ^ 3 ∂(gaussianReal m v) ≤ 4 * (absMomentConst 3 * √(v : ℝ) ^ 3 + |m| ^ 3) := by
  have hshift : gaussianReal m v = (gaussianReal 0 v).map (· + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hint₃ : Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 v) :=
    integrable_abs_pow_gaussianReal v 3
  have hmap : ∫ x, |x| ^ 3 ∂(gaussianReal m v) = ∫ z, |z + m| ^ 3 ∂(gaussianReal 0 v) := by
    rw [hshift, integral_map (by fun_prop) (by fun_prop)]
  have hmaj : Integrable (fun z : ℝ => 4 * (|z| ^ 3 + |m| ^ 3)) (gaussianReal 0 v) :=
    (hint₃.add (integrable_const _)).const_mul 4
  have hpt : ∀ z : ℝ, |z + m| ^ 3 ≤ 4 * (|z| ^ 3 + |m| ^ 3) := by
    intro z
    refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z m) 3) ?_
    exact add_cube_le (abs_nonneg z) (abs_nonneg m)
  have hint : Integrable (fun z : ℝ => |z + m| ^ 3) (gaussianReal 0 v) := by
    refine hmaj.mono' (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt z
  rw [hmap]
  calc ∫ z, |z + m| ^ 3 ∂(gaussianReal 0 v)
      ≤ ∫ z, 4 * (|z| ^ 3 + |m| ^ 3) ∂(gaussianReal 0 v) :=
        integral_mono hint hmaj hpt
    _ = 4 * ((∫ z, |z| ^ 3 ∂(gaussianReal 0 v)) + |m| ^ 3) := by
        rw [integral_const_mul, integral_add hint₃ (integrable_const _)]
        simp
    _ = 4 * (absMomentConst 3 * √(v : ℝ) ^ 3 + |m| ^ 3) := by
        rw [integral_abs_pow_gaussianReal]

lemma integrable_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : Measurable Y) (hlaw : Q.map Y = gaussianReal m v) :
    Integrable Y Q := by
  have h : Integrable id (Q.map Y) := by
    rw [hlaw]; exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  exact h.comp_aemeasurable hY.aemeasurable

lemma integrable_mul_self_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : Measurable Y) (hlaw : Q.map Y = gaussianReal m v) :
    Integrable (fun ω => Y ω * Y ω) Q := by
  have h : Integrable (fun x : ℝ => x * x) (Q.map Y) := by
    rw [hlaw]
    have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
    have h2 := hmem.integrable_mul hmem
    have hfun : ((fun x : ℝ => x) * fun x : ℝ => x) = fun x : ℝ => x * x := by
      funext x; simp
    rwa [hfun] at h2
  exact h.comp_aemeasurable hY.aemeasurable

lemma integrable_abs_cube_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : Measurable Y) (hlaw : Q.map Y = gaussianReal m v) :
    Integrable (fun ω => |Y ω| ^ 3) Q := by
  have h : Integrable (fun x : ℝ => |x| ^ 3) (Q.map Y) := by
    rw [hlaw]
    have hshift : gaussianReal m v = (gaussianReal 0 v).map (· + m) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hshift, integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
    have hint₃ : Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 v) :=
      integrable_abs_pow_gaussianReal v 3
    have hmaj : Integrable (fun z : ℝ => 4 * (|z| ^ 3 + |m| ^ 3)) (gaussianReal 0 v) :=
      (hint₃.add (integrable_const _)).const_mul 4
    refine hmaj.mono' (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z m) 3) ?_
    exact add_cube_le (abs_nonneg z) (abs_nonneg m)
  exact h.comp_aemeasurable hY.aemeasurable

lemma integral_abs_cube_gaussianReal_matching_le {m₁ m₂ : ℝ} (h : m₁ ^ 2 ≤ m₂) :
    ∫ x, |x| ^ 3 ∂(gaussianReal m₁ (matchingVar m₁ m₂))
      ≤ 4 * (absMomentConst 3 * √m₂ ^ 3 + |m₁| ^ 3) := by
  refine le_trans (integral_abs_cube_gaussianReal_le m₁ (matchingVar m₁ m₂)) ?_
  have hle : √((matchingVar m₁ m₂ : ℝ≥0) : ℝ) ≤ √m₂ := by
    rw [coe_matchingVar h]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m₁])
  have hcube : √((matchingVar m₁ m₂ : ℝ≥0) : ℝ) ^ 3 ≤ √m₂ ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3
  have h0 := absMomentConst_nonneg 3
  nlinarith

lemma integral_abs_cube_of_hasLaw_matching {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {m₁ m₂ : ℝ} (hY : Measurable Y) (h : m₁ ^ 2 ≤ m₂)
    (hlaw : Q.map Y = gaussianReal m₁ (matchingVar m₁ m₂)) :
    ∫ ω, |Y ω| ^ 3 ∂Q ≤ 4 * (absMomentConst 3 * √m₂ ^ 3 + |m₁| ^ 3) := by
  have hmap : ∫ x, |x| ^ 3 ∂(Q.map Y) = ∫ ω, |Y ω| ^ 3 ∂Q :=
    integral_map hY.aemeasurable (by fun_prop)
  rw [← hmap, hlaw]
  exact integral_abs_cube_gaussianReal_matching_le h

theorem map_sum_gaussianReal {ι : Type*} {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {G : ι → Ω' → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hGm : ∀ i, Measurable (G i)) (hGi : iIndepFun G Q)
    (hlaw : ∀ i, Q.map (G i) = gaussianReal (m i) (v i)) (s : Finset ι) :
    Q.map (fun ω => ∑ i ∈ s, G i ω) = gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  | insert a t ha ih =>
    have hindep : IndepFun (G a) (fun ω => ∑ i ∈ t, G i ω) Q := by
      have h := (hGi.indepFun_finsetSum_of_notMem hGm ha).symm
      have hfun : (∑ j ∈ t, G j) = fun ω => ∑ i ∈ t, G i ω := by
        funext ω; simp [Finset.sum_apply]
      rwa [hfun] at h
    have hsum : (fun ω => ∑ i ∈ insert a t, G i ω)
        = G a + fun ω => ∑ i ∈ t, G i ω := by
      funext ω
      simp [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha, Finset.sum_insert ha,
      gaussianReal_add_gaussianReal_of_indepFun hindep ⟨(hGm a).aemeasurable, hlaw a⟩
        ⟨(Finset.measurable_sum _ fun i _ => hGm i).aemeasurable, ih⟩]

end RMF
end HarperUnit16
