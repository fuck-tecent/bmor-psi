import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart014
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart016
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart025
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart029
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart030
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Reduction.LowerAssembly -/
section HarperUnit127
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in

lemma sum_log_mul_le_log_mul_sum {x : ℝ} (hx : 1 ≤ x) {S : Finset ℕ}
    (hS : ∀ p ∈ S, (p : ℝ) ≤ x) {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p) :
    ∑ p ∈ S, Real.log p * v p ≤ Real.log x * ∑ p ∈ S, v p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hv p)
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simpa using Real.log_nonneg hx
  · exact Real.log_le_log (by exact_mod_cast hp0) (hS p hp)

lemma rpow_sub_three_le {A P Q R q : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hle : P - Q - R ≤ A) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    P ^ q - Q ^ q - R ^ q ≤ A ^ q := by
  have hsub := Real.rpow_add_le_add_rpow hQ hR hq0 hq1
  rcases le_or_gt P (Q + R) with h | h
  · have h1 : P ^ q ≤ (Q + R) ^ q := Real.rpow_le_rpow hP h hq0
    have h2 : (0 : ℝ) ≤ A ^ q := Real.rpow_nonneg hA q
    linarith
  · have hQR : (0 : ℝ) ≤ Q + R := by linarith
    have h1 : P ^ q - (Q + R) ^ q ≤ (P - (Q + R)) ^ q :=
      rpow_sub_le_sub_rpow hQR h.le hq0 hq1
    have h2 : (P - (Q + R)) ^ q ≤ A ^ q :=
      Real.rpow_le_rpow (by linarith) (by linarith) hq0
    linarith

omit [MeasurableSpace Ω] in

lemma sum_log_smoothing_bound {f : Ω → ArithmeticFunction ℂ} {x X : ℝ} (hx : 0 ≤ x)
    (hX : 0 < X) {S : Finset ℕ} (hSp : ∀ p ∈ S, Nat.Prime p) (ω : Ω) :
    1 / 4 * (∑ p ∈ S, Real.log p * (X / p *
        ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / X)), ‖randomSum f (x / t) ω‖ ^ 2))
      - ∑ p ∈ S, Real.log p * (X / p *
          ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / X)), discrepancy f x p ω t)
      ≤ ∑ p ∈ S, Real.log p * ‖randomSum f (x / p) ω‖ ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSp p hp).pos
  have hbound := smoothing_bound (f := f) hx hX hp0 ω
  have hlog : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  nlinarith [mul_le_mul_of_nonneg_left hbound hlog]

omit [MeasurableSpace Ω] in

lemma measurable_randomSum_snd (f : Ω → ArithmeticFunction ℂ) (ω : Ω) :
    Measurable fun z : ℝ => randomSum f z ω := by
  unfold randomSum
  exact (measurable_from_top (f := fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f ω n)).comp
    Nat.measurable_floor

omit [MeasurableSpace Ω] in

lemma integrableOn_meanSquare_integrand (f : Ω → ArithmeticFunction ℂ) {a b : ℝ} (ha : 1 ≤ a)
    (ω : Ω) : IntegrableOn (fun z => ‖randomSum f z ω‖ ^ 2 / z ^ 2) (Set.Ioc a b) := by
  refine Measure.integrableOn_of_bounded (M := (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖) ^ 2)
    measure_Ioc_lt_top.ne
    ((((measurable_randomSum_snd f ω).norm).pow_const 2).div
      (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz1 : (1 : ℝ) ≤ z := le_trans ha hz.1.le
  have hnum : ‖randomSum f z ω‖ ^ 2 ≤ (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_randomSum_le_of_le f hz.2 ω) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : ‖randomSum f z ω‖ ^ 2 / z ^ 2 ≤ ‖randomSum f z ω‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < z ^ 2)]
    have hz2 : (1 : ℝ) ≤ z ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖randomSum f z ω‖, hz2]
  linarith

noncomputable def sliverIntegral (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) : ℝ :=
  ∫ z in Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x),
    ‖randomSum f z ω‖ ^ 2 / z ^ 2

omit [MeasurableSpace Ω] in
lemma sliverIntegral_nonneg (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) :
    0 ≤ sliverIntegral f x ω :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity

lemma log_scale_facts {x : ℝ} (hx : 4 ≤ x) :
    (0 : ℝ) < x ∧ 1 ≤ Real.log x ∧ (2 : ℝ) ≤ Real.sqrt x ∧
      1 + 1 / Real.log x ≤ 2 ∧ 1 ≤ 1 + 1 / Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    nlinarith [Real.exp_one_lt_d9]
  have hsq : (2 : ℝ) ≤ Real.sqrt x := by
    have h4 : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
  have hinv : 1 / Real.log x ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hinv0 : (0 : ℝ) ≤ 1 / Real.log x := by positivity
  exact ⟨hx0, hlog, hsq, by linarith, by linarith⟩

omit [MeasurableSpace Ω] in

lemma meanSquare_split {f : Ω → ArithmeticFunction ℂ} {x : ℝ} (hx : 4 ≤ x) (ω : Ω) :
    (∫ z in Set.Ioc 1 (Real.sqrt x / (1 + 1 / Real.log x)), ‖randomSum f z ω‖ ^ 2 / z ^ 2)
      = Real.log x * meanSquareIntegral f x ω - sliverIntegral f x ω := by
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx
  have hr0 : (0 : ℝ) < 1 + 1 / Real.log x := by linarith
  have hc1 : (1 : ℝ) ≤ Real.sqrt x / (1 + 1 / Real.log x) := by
    rw [le_div_iff₀ hr0]
    linarith
  have hcs : Real.sqrt x / (1 + 1 / Real.log x) ≤ Real.sqrt x := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by linarith
  have hI1 := integrableOn_meanSquare_integrand f (b := Real.sqrt x /
    (1 + 1 / Real.log x)) le_rfl ω
  have hI2 := integrableOn_meanSquare_integrand f (a := Real.sqrt x / (1 + 1 / Real.log x))
    (b := Real.sqrt x) hc1 ω
  have hunion := setIntegral_union (f := fun z => ‖randomSum f z ω‖ ^ 2 / z ^ 2)
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1 hI2
  rw [Set.Ioc_union_Ioc_eq_Ioc hc1 hcs] at hunion
  have hms : Real.log x * meanSquareIntegral f x ω
      = ∫ z in Set.Ioc 1 (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
    rw [meanSquareIntegral, ← mul_assoc, mul_inv_cancel₀ (by linarith : Real.log x ≠ 0),
      one_mul, intervalIntegral.integral_of_le hsq1]
  rw [hms, sliverIntegral]
  linarith

lemma integrable_meanSquare_prod {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x c : ℝ} (hc : 1 ≤ c) :
    Integrable (Function.uncurry fun (ω : Ω) (z : ℝ) => ‖randomSum f z ω‖ ^ 2 / z ^ 2)
      (μ.prod (volume.restrict (Set.Ioc c (Real.sqrt x)))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc c (Real.sqrt x))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hm : Measurable fun p : Ω × ℝ => ‖randomSum f p.2 p.1‖ ^ 2 / p.2 ^ 2 :=
    (((measurable_randomSum_uncurry hf).norm).pow_const 2).div (measurable_snd.pow_const 2)
  refine integrableOn_univ.1 (Measure.integrableOn_of_bounded
    (M := (⌊Real.sqrt x⌋₊ : ℝ) ^ 2) (measure_ne_top _ _) hm.aestronglyMeasurable ?_)
  rw [Measure.restrict_univ]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2 ?_
  filter_upwards [ae_norm_randomSum_le hf (Real.sqrt x)] with ω hω
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz1 : (1 : ℝ) ≤ z := le_trans hc hz.1.le
  have hn := hω z hz.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖randomSum f z ω‖ ^ 2 ≤ (⌊Real.sqrt x⌋₊ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h2 : ‖randomSum f z ω‖ ^ 2 / z ^ 2 ≤ ‖randomSum f z ω‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < z ^ 2)]
    have hz2 : (1 : ℝ) ≤ z ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖randomSum f z ω‖, hz2]
  linarith

theorem integral_sliverIntegral_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x : ℝ} (hx : 4 ≤ x) :
    (∫ ω, sliverIntegral f x ω ∂μ) ≤ 1 / Real.log x := by
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx
  have hr0 : (0 : ℝ) < 1 + 1 / Real.log x := by linarith
  have hc1 : (1 : ℝ) ≤ Real.sqrt x / (1 + 1 / Real.log x) := by
    rw [le_div_iff₀ hr0]
    linarith
  have hc0 : (0 : ℝ) < Real.sqrt x / (1 + 1 / Real.log x) := by linarith
  have hcs : Real.sqrt x / (1 + 1 / Real.log x) ≤ Real.sqrt x := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have hInt := integrable_meanSquare_prod hf (x := x) hc1
  simp only [sliverIntegral]
  rw [integral_integral_swap hInt]
  have hinner : ∀ z ∈ Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x),
      (∫ ω, ‖randomSum f z ω‖ ^ 2 / z ^ 2 ∂μ) ≤ 1 / z := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ z := le_trans hc1 hz.1.le
    have hz0 : (0 : ℝ) < z := by linarith
    rw [integral_div]
    have hsecond : (∫ ω, ‖randomSum f z ω‖ ^ 2 ∂μ) ≤ (⌊z⌋₊ : ℝ) := by
      simp only [randomSum]
      refine le_trans (integral_normSq_finsetSum hf fun n hn => by
        have := (Finset.mem_Icc.1 hn).1; omega) ?_
      simp
    refine le_trans (div_le_div_of_nonneg_right hsecond (by positivity)) ?_
    have hfl : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
    have h1 : (⌊z⌋₊ : ℝ) / z ^ 2 ≤ z / z ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfl (by positivity)
    have h2 : z / z ^ 2 = 1 / z := by field_simp
    linarith
  have hIone : IntegrableOn (fun z : ℝ => 1 / z)
      (Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x)) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
      (measurable_const.div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz1 : (1 : ℝ) ≤ z := le_trans hc1 hz.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hcmp : (∫ z in Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x),
      ∫ ω, ‖randomSum f z ω‖ ^ 2 / z ^ 2 ∂μ)
      ≤ ∫ z in Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x), 1 / z :=
    setIntegral_mono_on hInt.integral_prod_right hIone measurableSet_Ioc hinner
  have hval : (∫ z in Set.Ioc (Real.sqrt x / (1 + 1 / Real.log x)) (Real.sqrt x), 1 / z)
      = Real.log (1 + 1 / Real.log x) := by
    rw [← intervalIntegral.integral_of_le hcs, integral_one_div_of_pos hc0 (by linarith)]
    congr 1
    field_simp
  have hlogle : Real.log (1 + 1 / Real.log x) ≤ 1 / Real.log x := by
    have h := Real.log_le_sub_one_of_pos hr0
    linarith
  linarith

lemma integrable_normSq_randomSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) (b : ℝ) :
    Integrable (fun ω => ‖randomSum f b ω‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const ((⌊b⌋₊ : ℝ) ^ 2))
    ((hf.measurable_randomSum b).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_norm_randomSum_le hf b] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hω b le_rfl) 2

lemma integrable_sum_normSq_randomSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) (x : ℝ) (S : Finset ℕ) :
    Integrable (fun ω => ∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2) μ :=
  integrable_finsetSum _ fun p _ => integrable_normSq_randomSum hf (x / p)

lemma integrable_meanSquareIntegral {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x : ℝ} (hx : 4 ≤ x) :
    Integrable (fun ω => meanSquareIntegral f x ω) μ := by
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx
  have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by linarith
  have hI := (integrable_meanSquare_prod hf (x := x) (c := 1) le_rfl).integral_prod_left
  have hcongr : (fun ω => meanSquareIntegral f x ω) = fun ω =>
      (Real.log x)⁻¹ * ∫ z in Set.Ioc 1 (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
    funext ω
    rw [meanSquareIntegral, intervalIntegral.integral_of_le hsq1]
  rw [hcongr]
  exact hI.const_mul _

lemma integrable_sliverIntegral {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x : ℝ} (hx : 4 ≤ x) :
    Integrable (fun ω => sliverIntegral f x ω) μ := by
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx
  have hr0 : (0 : ℝ) < 1 + 1 / Real.log x := by linarith
  have hc1 : (1 : ℝ) ≤ Real.sqrt x / (1 + 1 / Real.log x) := by
    rw [le_div_iff₀ hr0]
    linarith
  exact (integrable_meanSquare_prod hf (x := x) hc1).integral_prod_left

lemma integrable_windowDiscrepancySum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x X : ℝ} (hx : 0 ≤ x) {S : Finset ℕ}
    (hSp : ∀ p ∈ S, Nat.Prime p) :
    Integrable (fun ω => ∑ p ∈ S, Real.log p * (X / p *
      ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / X)), discrepancy f x p ω t)) μ :=
  integrable_finsetSum _ fun p hp =>
    integrable_log_mul_window_discrepancy hf hx (by exact_mod_cast (hSp p hp).pos)

omit [MeasurableSpace Ω] in
theorem sum_normSq_ge :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (ω : Ω) (x : ℝ), x₀ ≤ x →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, (p : ℝ) ≤ x) →
        (∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x → p ∈ S) →
        x / 8 * meanSquareIntegral f x ω
            - x / (8 * Real.log x) * sliverIntegral f x ω
            - (∑ p ∈ S, Real.log p * (Real.log x / p *
                ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
                  discrepancy f x p ω t)) / Real.log x
          ≤ ∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2 := by
  obtain ⟨x₀, hL8⟩ := half_meanSquare_le_window_sum (Ω := Ω)
  refine ⟨max x₀ 4, fun f ω x hx S hSp hSx hS => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx4
  have hlog0 : (0 : ℝ) < Real.log x := by linarith
  have hL4 := sum_log_mul_le_log_mul_sum (x := x) (by linarith) hSx
    (v := fun p => ‖randomSum f (x / p) ω‖ ^ 2) fun p => by positivity
  have hL5 := sum_log_smoothing_bound (f := f) (X := Real.log x) hx0.le hlog0 hSp ω
  have h8 := hL8 f ω x hxx₀ S hSp hS
  rw [meanSquare_split hx4 ω] at h8

  set Dsum : ℝ := ∑ p ∈ S, Real.log p * (Real.log x / p *
    ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)), discrepancy f x p ω t) with hDdef
  refine le_of_mul_le_mul_right ?_ hlog0
  have hmul : (x / 8 * meanSquareIntegral f x ω
      - x / (8 * Real.log x) * sliverIntegral f x ω - Dsum / Real.log x) * Real.log x
      = x / 8 * (Real.log x * meanSquareIntegral f x ω) - x / 8 * sliverIntegral f x ω
        - Dsum := by field_simp
  rw [hmul]
  nlinarith [hL4, hL5, h8]

lemma integral_sub_two_le {μ : Measure Ω} {F G H K : Ω → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) (hH : Integrable H μ) (hK : Integrable K μ)
    (h : ∀ ω, F ω - G ω - H ω ≤ K ω) :
    (∫ ω, F ω ∂μ) - (∫ ω, G ω ∂μ) - (∫ ω, H ω ∂μ) ≤ ∫ ω, K ω ∂μ := by
  have h1 : (∫ ω, (F ω - G ω - H ω) ∂μ) ≤ ∫ ω, K ω ∂μ :=
    integral_mono_ae ((hF.sub hG).sub hH) hK (Filter.Eventually.of_forall h)
  have hFG : Integrable (fun ω => F ω - G ω) μ := hF.sub hG
  rwa [integral_sub hFG hH, integral_sub hF hG] at h1

theorem meanSquare_le_sum_normSq :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ],
      IsBoundedRMF f μ → ∀ x q : ℝ, x₀ ≤ x → 0 ≤ q → q ≤ 1 →
        ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, (p : ℝ) ≤ x) →
          (∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x → p ∈ S) →
          (x / 8) ^ q * (∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
              - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q
            ≤ ∫ ω, (∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2) ^ q ∂μ := by
  obtain ⟨x₀, hchain⟩ := sum_normSq_ge (Ω := Ω)
  refine ⟨max x₀ 4, ?_⟩
  intro f μ _ hf x q hx hq0 hq1 S hSp hSx hS
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx0, hlog, hsq, hr2, hr1⟩ := log_scale_facts hx4
  have hlog0 : (0 : ℝ) < Real.log x := by linarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by linarith
  have hxe : Real.exp 1 ≤ x := by nlinarith [Real.exp_one_lt_d9]
  have hSsub : S ⊆ {p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime} := fun p hp =>
    Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨(hSp p hp).pos, Nat.le_floor (hSx p hp)⟩, hSp p hp⟩
  
  have hMS0 : ∀ ω, 0 ≤ meanSquareIntegral f x ω := by
    intro ω
    rw [meanSquareIntegral]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hsq1 fun z _ => by positivity)
  have hD0 : ∀ ω, 0 ≤ ∑ p ∈ S, Real.log p * (Real.log x / p *
      ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)), discrepancy f x p ω t) := by
    intro ω
    refine Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) ?_
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc
      fun t _ => discrepancy_nonneg f x p ω t)
  have hP0 : ∀ ω, 0 ≤ x / 8 * meanSquareIntegral f x ω :=
    fun ω => mul_nonneg (by positivity) (hMS0 ω)
  have hQ0 : ∀ ω, 0 ≤ x / (8 * Real.log x) * sliverIntegral f x ω :=
    fun ω => mul_nonneg (by positivity) (sliverIntegral_nonneg f x ω)
  have hR0 : ∀ ω, 0 ≤ (∑ p ∈ S, Real.log p * (Real.log x / p *
      ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
        discrepancy f x p ω t)) / Real.log x :=
    fun ω => div_nonneg (hD0 ω) hlog0.le
  have hA0 : ∀ ω, 0 ≤ ∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2 :=
    fun ω => Finset.sum_nonneg fun p _ => by positivity
  
  have hPi : Integrable (fun ω => x / 8 * meanSquareIntegral f x ω) μ :=
    (integrable_meanSquareIntegral hf hx4).const_mul _
  have hQi : Integrable (fun ω => x / (8 * Real.log x) * sliverIntegral f x ω) μ :=
    (integrable_sliverIntegral hf hx4).const_mul _
  have hRi : Integrable (fun ω => (∑ p ∈ S, Real.log p * (Real.log x / p *
      ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
        discrepancy f x p ω t)) / Real.log x) μ :=
    (integrable_windowDiscrepancySum hf (X := Real.log x) hx0.le hSp).div_const _
  have hAi : Integrable (fun ω => ∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2) μ :=
    integrable_sum_normSq_randomSum hf x S
  have hPq := integrable_rpow_of_integrable hPi
    (Filter.Eventually.of_forall hP0) hq0 hq1
  have hQq := integrable_rpow_of_integrable hQi
    (Filter.Eventually.of_forall hQ0) hq0 hq1
  have hRq := integrable_rpow_of_integrable hRi
    (Filter.Eventually.of_forall hR0) hq0 hq1
  have hAq := integrable_rpow_of_integrable hAi
    (Filter.Eventually.of_forall hA0) hq0 hq1
  
  have hpt : ∀ ω, (x / 8 * meanSquareIntegral f x ω) ^ q
      - (x / (8 * Real.log x) * sliverIntegral f x ω) ^ q
      - ((∑ p ∈ S, Real.log p * (Real.log x / p *
          ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
            discrepancy f x p ω t)) / Real.log x) ^ q
      ≤ (∑ p ∈ S, ‖randomSum f (x / p) ω‖ ^ 2) ^ q := fun ω =>
    rpow_sub_three_le (hA0 ω) (hP0 ω) (hQ0 ω) (hR0 ω)
      (hchain f ω x hxx₀ S hSp hSx hS) hq0 hq1
  have hmain := integral_sub_two_le hPq hQq hRq hAq hpt
  
  have hPval : (∫ ω, (x / 8 * meanSquareIntegral f x ω) ^ q ∂μ)
      = (x / 8) ^ q * ∫ ω, meanSquareIntegral f x ω ^ q ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      Real.mul_rpow (by positivity) (hMS0 ω))
  have hQval : (∫ ω, (x / (8 * Real.log x) * sliverIntegral f x ω) ^ q ∂μ)
      ≤ (x / (8 * Real.log x ^ 2)) ^ q := by
    refine le_trans (integral_rpow_le_rpow_integral hq0 hq1
      (Filter.Eventually.of_forall fun ω => Set.mem_Ici.2 (hQ0 ω)) hQi hQq) ?_
    refine Real.rpow_le_rpow (integral_nonneg hQ0) ?_ hq0
    rw [integral_const_mul]
    have hstep := mul_le_mul_of_nonneg_left (integral_sliverIntegral_le hf hx4)
      (by positivity : (0 : ℝ) ≤ x / (8 * Real.log x))
    have heq : x / (8 * Real.log x) * (1 / Real.log x) = x / (8 * Real.log x ^ 2) := by
      field_simp
    linarith [hstep, heq.le, heq.ge]
  have hRval : (∫ ω, ((∑ p ∈ S, Real.log p * (Real.log x / p *
      ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
        discrepancy f x p ω t)) / Real.log x) ^ q ∂μ)
      ≤ (8 * x / Real.log x) ^ q := by
    refine le_trans (integral_rpow_le_rpow_integral hq0 hq1
      (Filter.Eventually.of_forall fun ω => Set.mem_Ici.2 (hR0 ω)) hRi hRq) ?_
    refine Real.rpow_le_rpow (integral_nonneg hR0) ?_ hq0
    rw [integral_div, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (integral_sum_discrepancy_le_log hf hxe hSsub)
      (by positivity)
  rw [hPval] at hmain
  linarith

omit [MeasurableSpace Ω] in

lemma primesIoc_sqrt_spec {x : ℝ} (hx : 0 ≤ x) :
    (∀ p ∈ {p ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊ | p.Prime}, Nat.Prime p) ∧
      (∀ p ∈ {p ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊ | p.Prime}, (p : ℝ) ≤ x) ∧
      ∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x →
        p ∈ {p ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊ | p.Prime} := by
  refine ⟨fun p hp => (Finset.mem_filter.1 hp).2, fun p hp => ?_, fun p hprime hsq hpx => ?_⟩
  · have hple : p ≤ ⌊x⌋₊ := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hple
    exact le_trans h1 (Nat.floor_le hx)
  · refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, Nat.le_floor hpx⟩, hprime⟩
    have h1 : (⌊Real.sqrt x⌋₊ : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le (Real.sqrt_nonneg x)) hsq
    exact_mod_cast h1

theorem meanSquare_le_momentOf :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ],
      IsBoundedRMF f μ → ∀ K : ℝ, 0 < K →
      (∀ x q : ℝ, 1 ≤ x → ⌊x⌋₊ < (⌊Real.sqrt x⌋₊ + 1) ^ 2 → 2 / 3 ≤ q → q ≤ 1 →
        K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ largePrimeSet ⌊Real.sqrt x⌋₊ ⌊x⌋₊,
            ‖randomSum f (x / p) ω‖ ^ 2) ^ q ∂μ
          ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ) →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
        K ^ (-(1 - q)) * ((x / 8) ^ q * (∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
            - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q)
          ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ := by
  obtain ⟨x₀, hL9⟩ := meanSquare_le_sum_normSq (Ω := Ω)
  refine ⟨max x₀ 4, fun f μ _ hf K hK0 hkhin x q hx hq23 hq1 => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  set y : ℕ := ⌊Real.sqrt x⌋₊ with hydef
  have hxy : ⌊x⌋₊ < (y + 1) ^ 2 := by
    have hs : Real.sqrt x < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : x < ((y : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg x]
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hcast : (⌊x⌋₊ : ℝ) < (((y + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  
  have hSp : ∀ p ∈ largePrimeSet y ⌊x⌋₊, Nat.Prime p := fun p hp => (mem_largePrimeSet.1 hp).2
  have hSx : ∀ p ∈ largePrimeSet y ⌊x⌋₊, (p : ℝ) ≤ x := by
    intro p hp
    have hple : p ≤ ⌊x⌋₊ := (mem_largePrimeSet.1 hp).1.2
    exact le_trans (by exact_mod_cast hple) (Nat.floor_le hx0)
  have hScov : ∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x →
      p ∈ largePrimeSet y ⌊x⌋₊ := by
    intro p hp hsqp hpx
    refine mem_largePrimeSet.2 ⟨⟨?_, Nat.le_floor hpx⟩, hp⟩
    have : ((y : ℝ)) < (p : ℝ) := lt_of_le_of_lt (Nat.floor_le (Real.sqrt_nonneg x)) hsqp
    exact_mod_cast this
  
  have h9 := hL9 _ μ hf x q hxx₀ (by linarith) hq1 _ hSp hSx hScov
  have hkh := hkhin x q hx1 hxy hq23 hq1
  have hpos : (0 : ℝ) < K ^ (-(1 - q)) := Real.rpow_pos_of_pos hK0 _
  linarith [mul_le_mul_of_nonneg_left h9 hpos.le, hkh]

theorem meanSquare_le_moment :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
        (2 : ℝ) ^ (-(1 - q)) * ((x / 8) ^ q * (∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
            - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q)
          ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ := by
  obtain ⟨x₀, h⟩ := meanSquare_le_momentOf (Ω := Ω)
  refine ⟨x₀, fun f μ hf x q hx hq23 hq1 => ?_⟩
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  exact h _ μ (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) 2 two_pos
    (fun x q hx1 hxy hq23 hq1 => khintchine_rough hX hx1 hxy two_pos
      (fun v => integral_norm_rpow_four_primeLinearForm_le hX.isSteinhausRMF
        (fun p hp => (mem_largePrimeSet.1 hp).2) v) hq23 hq1)
    x q hx hq23 hq1

lemma prop3_arith {A M K L α β γ X : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβα : β = 8 * α) (hK0 : 0 < K) (hKr : L ≤ K) (hX0 : 0 < X)
    (hA : 9 * γ < A)
    (h : (X * α * A - X * (α * γ * γ) - X * (β * γ)) * K ≤ M) :
    L * α * (A - 9 * γ) * X ≤ M := by
  have hαγ0 : (0 : ℝ) ≤ α * γ := mul_nonneg hα0.le hγ0.le
  have herr : α * γ * γ + β * γ ≤ 9 * (α * γ) := by
    have h1 : α * γ * γ ≤ α * γ * 1 := mul_le_mul_of_nonneg_left hγ1 hαγ0
    rw [mul_one] at h1
    rw [hβα]
    linarith
  have hb2 : (0 : ℝ) ≤ α * A - 9 * (α * γ) := by nlinarith
  have hb3 : L * (α * A - 9 * (α * γ))
      ≤ K * (α * A - (α * γ * γ + β * γ)) :=
    mul_le_mul hKr (by linarith) hb2 hK0.le
  nlinarith [mul_le_mul_of_nonneg_right hb3 hX0.le, h]

lemma prop3_arith2 {E4 E2 Sr RHS K1 K2 c₀ C c₂ C₂ ev L : ℝ}
    (hE4 : 0 ≤ E4) (hE2 : 0 ≤ E2) (hev : 0 < ev) (hL : 0 < L) (hc₂ : 0 < c₂)
    (hK1 : c₀ ≤ K1) (hK2 : K2 ≤ c₀ * C) (hC₂ : C₂ ≤ c₀ * C)
    (hlow : K1 * E4 - K2 * ev⁻¹ * E2 ≤ Sr)
    (hP : c₂ * (Sr - C₂ / L) ≤ RHS) :
    c₂ * c₀ * (E4 - C / ev * E2 - C / L) ≤ RHS := by
  have hevi : (0 : ℝ) < ev⁻¹ := by positivity
  have hLi : (0 : ℝ) ≤ L⁻¹ := by positivity
  have h1 : c₀ * E4 ≤ K1 * E4 := mul_le_mul_of_nonneg_right hK1 hE4
  have h2 : K2 * ev⁻¹ * E2 ≤ c₀ * C * ev⁻¹ * E2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hevi.le) hE2
  have h3 : C₂ * L⁻¹ ≤ c₀ * C * L⁻¹ := mul_le_mul_of_nonneg_right hC₂ hLi
  rw [div_eq_mul_inv] at hP
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left h1 hc₂.le, mul_le_mul_of_nonneg_left h2 hc₂.le,
    mul_le_mul_of_nonneg_left h3 hc₂.le, mul_le_mul_of_nonneg_left hlow hc₂.le, hP]

noncomputable def meanSquareRedLower (K : ℝ) : ℝ :=
  K ^ (-(1 : ℝ) / 4) * (1 / 8 : ℝ) ^ ((1 : ℝ) / 2)

lemma meanSquareRedLower_pos {K : ℝ} (hK : 0 < K) : 0 < meanSquareRedLower K :=
  mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (by norm_num) _)

theorem reduction_lower_meanSquareOf_named {K : ℝ} (hK1 : 1 ≤ K)
    {Pr : (Ω → ArithmeticFunction ℂ) → Measure Ω → Prop} {x₀ : ℝ}
    (hchain :
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), Pr f μ →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
        K ^ (-(1 - q)) * ((x / 8) ^ q * (∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
            - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q)
          ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ) :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), Pr f μ →
      ∀ x q : ℝ, max x₀ (Real.exp 1) ≤ x → 2 / 3 ≤ q → q ≤ 1 →
        meanSquareRedLower K * ((∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
              - 9 / Real.sqrt (Real.log x))
          ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  have hK0' : (0 : ℝ) < K := by linarith
  have hα0 : (0 : ℝ) < (1 / 8 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [meanSquareRedLower]
  intro f μ hf x q hx hq23 hq1
  
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by
    rw [← Real.exp_zero]
    exact le_trans (Real.exp_le_exp.2 zero_le_one) hxe
  have hq0 : (0 : ℝ) < q := by linarith
  have h2q : (1 : ℝ) < 2 * q := by linarith
  have hr0 : (0 : ℝ) < 1 / (2 * q) := by positivity
  have hr1 : 1 / (2 * q) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hqr : q * (1 / (2 * q)) = 1 / 2 := by field_simp
  
  set α : ℝ := (1 / 8 : ℝ) ^ ((1 : ℝ) / 2) with hαdef
  set β : ℝ := (8 : ℝ) ^ ((1 : ℝ) / 2) with hβdef
  set γ : ℝ := ((Real.log x)⁻¹) ^ ((1 : ℝ) / 2) with hγdef
  have hβ0 : (0 : ℝ) < β := Real.rpow_pos_of_pos (by norm_num) _
  have hγ0 : (0 : ℝ) < γ := Real.rpow_pos_of_pos (by positivity) _
  have hβne : β ≠ 0 := ne_of_gt hβ0
  have hββ : β * β = 8 := by
    rw [hβdef, ← Real.rpow_add (by norm_num)]
    norm_num
  have hαβ : α = β⁻¹ := by
    rw [hαdef, hβdef, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num)]
  have hβα : β = 8 * α := by
    rw [hαβ]
    field_simp
    linarith
  have hγsqrt : γ = 1 / Real.sqrt (Real.log x) := by
    rw [hγdef, Real.inv_rpow hL0.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hinv1 : (Real.log x)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hL1
    simpa using h
  have hγ1 : γ ≤ 1 := by
    have h1 : ((Real.log x)⁻¹) ^ ((1 : ℝ) / 2) ≤ (1 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hinv1 (by norm_num)
    rwa [Real.one_rpow] at h1
  
  have hA0 : (0 : ℝ) ≤ ∫ ω, meanSquareIntegral f x ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (meanSquareIntegral_nonneg hx1 ω) _
  have hM0 : (0 : ℝ) ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  
  have hnorm : (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
      = (∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ) / x ^ q := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [normalisedSum]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg x), Real.div_rpow (norm_nonneg _) (Real.sqrt_nonneg x)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  rw [hnorm, Real.div_rpow hM0 (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, hqr]
  
  by_cases hcase : (∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
      ≤ 9 / Real.sqrt (Real.log x)
  · have hR : (0 : ℝ) ≤ (∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q))
        / x ^ ((1 : ℝ) / 2) := by positivity
    have hc0 : (0 : ℝ) < K ^ (-(1 : ℝ) / 4) * α :=
      mul_pos (Real.rpow_pos_of_pos hK0' _) hα0
    have hle : (∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
        - 9 / Real.sqrt (Real.log x) ≤ 0 := by linarith
    nlinarith [hR, mul_le_mul_of_nonneg_left hle hc0.le]
  replace hcase := lt_of_not_ge hcase
  set A : ℝ := ∫ ω, meanSquareIntegral f x ω ^ q ∂μ with hAdef
  set M : ℝ := ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ with hMdef
  
  have hK0 : (0 : ℝ) < K ^ (-(1 - q)) := Real.rpow_pos_of_pos hK0' _
  have hmain := hchain f μ hf x q hxx₀ hq23 hq1
  have hP0 : (0 : ℝ) ≤ (x / 8) ^ q * A := mul_nonneg (Real.rpow_nonneg (by positivity) _) hA0
  have hQ0 : (0 : ℝ) ≤ (x / (8 * Real.log x ^ 2)) ^ q := Real.rpow_nonneg (by positivity) _
  have hR0 : (0 : ℝ) ≤ (8 * x / Real.log x) ^ q := Real.rpow_nonneg (by positivity) _
  have hdiv : (x / 8) ^ q * A - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q
      ≤ M / K ^ (-(1 - q)) := by
    rw [le_div_iff₀ hK0]
    linarith [hmain]
  have hthree := rpow_sub_three_le (div_nonneg hM0 hK0.le) hP0 hQ0 hR0 hdiv hr0.le hr1
  
  have hPr : ((x / 8) ^ q * A) ^ (1 / (2 * q)) = x ^ ((1 : ℝ) / 2) * α * A ^ (1 / (2 * q)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hA0,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x / 8), hqr,
      show x / 8 = x * (1 / 8 : ℝ) by ring, Real.mul_rpow hx0.le (by norm_num), ← hαdef]
  have hQr : ((x / (8 * Real.log x ^ 2)) ^ q) ^ (1 / (2 * q))
      = x ^ ((1 : ℝ) / 2) * (α * γ * γ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x / (8 * Real.log x ^ 2)), hqr,
      show x / (8 * Real.log x ^ 2)
        = x * ((1 / 8 : ℝ) * ((Real.log x)⁻¹ * (Real.log x)⁻¹)) by field_simp,
      Real.mul_rpow hx0.le (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← hαdef, ← hγdef, mul_assoc]
  have hRr : ((8 * x / Real.log x) ^ q) ^ (1 / (2 * q)) = x ^ ((1 : ℝ) / 2) * (β * γ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 * x / Real.log x), hqr,
      show 8 * x / Real.log x = x * ((8 : ℝ) * (Real.log x)⁻¹) by field_simp,
      Real.mul_rpow hx0.le (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← hβdef, ← hγdef]
  have hMK : (M / K ^ (-(1 - q))) ^ (1 / (2 * q))
      = M ^ (1 / (2 * q)) / (K ^ (-(1 - q))) ^ (1 / (2 * q)) :=
    Real.div_rpow hM0 hK0.le _
  rw [hPr, hQr, hRr, hMK] at hthree
  
  have hKr0 : (0 : ℝ) < (K ^ (-(1 - q))) ^ (1 / (2 * q)) := Real.rpow_pos_of_pos hK0 _
  have hKr : K ^ (-(1 : ℝ) / 4) ≤ (K ^ (-(1 - q))) ^ (1 / (2 * q)) := by
    rw [← Real.rpow_mul hK0'.le]
    refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
    have h : (1 - q) * (1 / (2 * q)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * q)]
      linarith
    rw [neg_mul]
    linarith
  
  have hx2 : (0 : ℝ) < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have hcase' : 9 * γ < A ^ (1 / (2 * q)) := by
    rw [hγsqrt]
    calc (9 : ℝ) * (1 / Real.sqrt (Real.log x)) = 9 / Real.sqrt (Real.log x) := by ring
      _ < A ^ (1 / (2 * q)) := hcase
  have h9 : (9 : ℝ) / Real.sqrt (Real.log x) = 9 * γ := by
    rw [hγsqrt]
    ring
  rw [h9, le_div_iff₀ hx2]
  refine prop3_arith hα0 hγ0 hγ1 hβα hKr0 hKr hx2 hcase' ?_
  rw [← le_div_iff₀ hKr0]
  exact hthree

theorem reduction_lower_meanSquareOf {K : ℝ} (hK1 : 1 ≤ K)
    {Pr : (Ω → ArithmeticFunction ℂ) → Measure Ω → Prop}
    (hchainAll : ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), Pr f μ →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
        K ^ (-(1 - q)) * ((x / 8) ^ q * (∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
            - (x / (8 * Real.log x ^ 2)) ^ q - (8 * x / Real.log x) ^ q)
          ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), Pr f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          c * ((∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
                - C / Real.sqrt (Real.log x))
            ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  obtain ⟨x₀, hchain⟩ := hchainAll
  exact ⟨meanSquareRedLower K, 9, meanSquareRedLower_pos (by linarith), by norm_num,
    max x₀ (Real.exp 1), reduction_lower_meanSquareOf_named hK1 hchain⟩

theorem reduction_lower_meanSquare :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          c * ((∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
                - C / Real.sqrt (Real.log x))
            ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) :=
  reduction_lower_meanSquareOf (by norm_num) (meanSquare_le_moment (Ω := Ω))

theorem reduction_lower_chaosShift_of_bounds {c₁ C₁ c₂ C₂ x₀ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (hM :
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q V : ℝ, Real.exp 1 ≤ x → 2 / 3 ≤ q → q ≤ 1 → 0 ≤ V →
          4 * V / Real.log x ≤ 1 / 2 →
          c₁ * (∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ)
              - C₁ * Real.exp (-(2 * V * q))
                  * ∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ
            ≤ ∫ ω, meanSquareIntegral f x ω ^ q ∂μ)
    (hprop :
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          c₂ * ((∫ ω, meanSquareIntegral f x ω ^ q ∂μ) ^ (1 / (2 * q))
                - C₂ / Real.sqrt (Real.log x))
            ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q))) :
    ∀ V : ℝ, 1 ≤ V → ∃ x₁ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₁ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          c₂ * min c₁ 1 * ((∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
                - max ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1) / Real.exp V
                    * (∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ)
                        ^ (1 / (2 * q))
                - max ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1) / Real.sqrt (Real.log x))
            ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  have hc₀0 : (0 : ℝ) < min c₁ 1 := lt_min hc₁ one_pos
  intro V hV
  refine ⟨max x₀ (Real.exp (8 * V)), fun f μ hf x q hx hq23 hq1 => ?_⟩
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxV : Real.exp (8 * V) ≤ x := le_trans (le_max_right _ _) hx
  have hV0 : (0 : ℝ) ≤ V := by linarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxV
  have hL8V : 8 * V ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxV
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hxe : Real.exp 1 ≤ x := le_trans (Real.exp_le_exp.2 (by linarith)) hxV
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith [hxe]
  have hshift : 4 * V / Real.log x ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < 1 / (2 * q) := by positivity
  have hr1 : 1 / (2 * q) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hlinv : (0 : ℝ) ≤ (Real.log x)⁻¹ := by positivity
  
  have hE4 : (0 : ℝ) ≤ ∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x
      (4 * V / Real.log x) ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (chaosShift_nonneg hlinv ω) _
  have hE2 : (0 : ℝ) ≤ ∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x
      (2 * V / Real.log x) ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (chaosShift_nonneg hlinv ω) _
  have hS0 : (0 : ℝ) ≤ ∫ ω, meanSquareIntegral (fun ω => compMultExtension fun p => X p ω)
      x ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (meanSquareIntegral_nonneg hx1 ω) _
  
  have hMc := hM _ μ hX.isSteinhausRMF x q V hxe hq23 hq1 hV0 hshift

  have hthree := rpow_sub_three_le hS0 (mul_nonneg hc₁.le hE4)
    (mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) hE2) le_rfl
    (by rw [sub_zero]; exact hMc) hr0.le hr1
  rw [Real.zero_rpow (ne_of_gt hr0), sub_zero, Real.mul_rpow hc₁.le hE4,
    Real.mul_rpow (mul_nonneg hC₁.le (Real.exp_pos _).le) hE2,
    Real.mul_rpow hC₁.le (Real.exp_pos _).le] at hthree
  have hexp : (Real.exp (-(2 * V * q))) ^ (1 / (2 * q)) = (Real.exp V)⁻¹ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_neg]
    congr 1
    field_simp
  rw [hexp] at hthree
  
  have hK1 : min c₁ 1 ≤ c₁ ^ (1 / (2 * q)) := by
    rcases le_or_gt c₁ 1 with h | h
    · refine le_trans (min_le_left _ _) ?_
      calc c₁ = c₁ ^ (1 : ℝ) := (Real.rpow_one c₁).symm
        _ ≤ c₁ ^ (1 / (2 * q)) := Real.rpow_le_rpow_of_exponent_ge hc₁ h hr1
    · exact le_trans (min_le_right _ _) (Real.one_le_rpow h.le hr0.le)
  have hK2 : C₁ ^ (1 / (2 * q))
      ≤ min c₁ 1 * max ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1) := by
    refine le_trans (rpow_le_one_add hC₁.le hr0.le hr1) ?_
    have h := mul_le_mul_of_nonneg_left
      (le_max_left ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1)) hc₀0.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hc₀0)] at h
  have hC₂' : C₂ ≤ min c₁ 1 * max ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1) := by
    have h := mul_le_mul_of_nonneg_left
      (le_max_right ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1)) hc₀0.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hc₀0)] at h
  
  have hP := hprop _ μ hX.isSteinhausRMF x q hxx₀ hq23 hq1
  exact prop3_arith2 (Real.rpow_nonneg hE4 _) (Real.rpow_nonneg hE2 _) (Real.exp_pos V)
    (Real.sqrt_pos.2 hL0) hc₂ hK1 hK2 hC₂' hthree hP

lemma integral_rpow_chaosShift_eq {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {x σ q : ℝ} (hx : 2 ≤ x) (hσ : 0 ≤ σ) :
    (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x σ ω ^ q ∂μ)
      = ∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => X p ω) x σ ω ^ q ∂μ := by
  have hc : (0 : ℝ) ≤ (Real.log x)⁻¹ := inv_nonneg.2 (Real.log_nonneg (by linarith))
  have hσ' : (1 : ℝ) / 2 ≤ 1 / 2 + σ := by linarith
  have hW := integral_rpow_window_eq (σ := 1 / 2 + σ) hσ' hX (⌊x⌋₊ + 1) (-(1 : ℝ) / 2) q
  rw [show (-(1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) by norm_num] at hW
  have hA : ∀ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x σ ω
      = (Real.log x)⁻¹ * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
        ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (⌊x⌋₊ + 1)
          (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := fun ω => by
    rw [chaosShift, intervalIntegral.integral_of_le (by norm_num)]
  have hB : ∀ ω, chaosUnitShift (fun ω => compMultExtension fun p => X p ω) x σ ω
      = (Real.log x)⁻¹ * ∫ h in Set.Ioc (0 : ℝ) 1,
        ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (⌊x⌋₊ + 1)
          (((1 / 2 + σ : ℝ) : ℂ) + (h : ℂ) * Complex.I) ω‖ ^ 2 := fun ω => by
    rw [chaosUnitShift, intervalIntegral.integral_of_le (by norm_num)]
    rfl
  have hpull : ∀ W : Ω → ℝ, (∀ ω, 0 ≤ W ω) →
      (∫ ω, ((Real.log x)⁻¹ * W ω) ^ q ∂μ) = ((Real.log x)⁻¹) ^ q * ∫ ω, W ω ^ q ∂μ := by
    intro W hW0
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => Real.mul_rpow hc (hW0 ω))
  simp only [hA, hB]
  rw [hpull _ (fun ω => setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity),
    hpull _ (fun ω => setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity), hW]

theorem le_const_integral_chaosShift_rpow_of_unitShift {D : ℕ} {C : ℝ} (hC : 0 < C)
    (H :
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ x σ η q : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          (∫ ω, chaosUnitShift
              (fun ω => compMultExtension fun p => Y p ω) x σ ω ^ q ∂ν)
            ≤ C * (1 + (1 - q) * Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ)) ^ (-q)) :
    ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ y₀ : ℝ,
    ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ y σ η q : ℝ, y₀ ≤ y → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log y ≤ η →
        0 ≤ q → q ≤ 1 →
        (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q ∂μ)
          ≤ 2 * C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by
  intro d E₀ _ hEd
  obtain ⟨x₀, H⟩ := H d E₀ ‹_› hEd
  refine ⟨max (max x₀ 2) (max (Real.exp (Real.exp (2 * ((D : ℝ) + 1))))
    (Real.exp (Real.exp (4 * (d : ℝ))))), ?_⟩
  intro X μ hX y σ η q hy hσ0 hη0 hηE hσ hq0 hq1
  have hxx₀ : x₀ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy2 : (2 : ℝ) ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hexp : Real.exp (Real.exp (2 * ((D : ℝ) + 1))) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hexpd : Real.exp (Real.exp (4 * (d : ℝ))) ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : Real.exp (2 * ((D : ℝ) + 1)) ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hexp
  have hlogy0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le (Real.exp_pos _) hlogy
  have hL : 2 * ((D : ℝ) + 1) ≤ Real.log (Real.log y) :=
    (Real.le_log_iff_exp_le hlogy0).2 hlogy
  have hLd : 4 * (d : ℝ) ≤ Real.log (Real.log y) :=
    (Real.le_log_iff_exp_le hlogy0).2 ((Real.le_log_iff_exp_le hy0).2 hexpd)
  have hD : (D : ℝ) ≤ Real.log (Real.log y) := by linarith
  
  have ht2 : Real.log (Real.log y) / 2 ≤ (harperBlockCount D y : ℝ) := by
    rw [cast_harperBlockCount hD]
    have hfl : Real.log (Real.log y) < (⌊Real.log (Real.log y)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdle : d ≤ harperBlockCount D y := by
    have hc : ((d : ℕ) : ℝ) ≤ (harperBlockCount D y : ℝ) := by linarith
    exact_mod_cast hc
  have ht : Real.log (Real.log y) / 4 ≤ ((harperBlockCount D y - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdle]
    linarith
  have htar := rpow_neg_target_le_of_quarter_le
    (t := ((harperBlockCount D y - d : ℕ) : ℝ)) (Λ := Real.log (Real.log y))
    (by linarith) hq0 hq1
  rw [integral_rpow_chaosShift_eq hX hy2 hσ0]
  calc (∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q ∂μ)
      ≤ C * (1 + (1 - q) * Real.sqrt ((harperBlockCount D y - d : ℕ) : ℝ)) ^ (-q) :=
        H X μ hX y σ η q hxx₀ hσ0 hη0 hηE hσ hq0 hq1
    _ ≤ C * (2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q)) :=
        mul_le_mul_of_nonneg_left htar hC.le
    _ = 2 * C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by ring

theorem exists_const_integral_chaosShift_rpow_le_of_top :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ y₀ : ℝ,
      ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
        ∀ y σ η q : ℝ, y₀ ≤ y → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log y ≤ η →
          0 ≤ q → q ≤ 1 →
          (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q ∂μ)
            ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by
  obtain ⟨D, C, hC, H⟩ :=
    exists_const_integral_chaosUnitShift_rpow_le_of_top (Ω := Ω)
  exact ⟨2 * C, by linarith, le_const_integral_chaosShift_rpow_of_unitShift hC H⟩

theorem le_const_integral_chaosShift_rpow_shift_of_top {C' : ℝ}
    (H :
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ y₀ : ℝ,
      ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
        ∀ y σ η q : ℝ, y₀ ≤ y → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log y ≤ η →
          0 ≤ q → q ≤ 1 →
          (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q ∂μ)
            ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q)) :
    ∀ V : ℝ, 0 ≤ V → ∃ y₀ : ℝ,
      ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
        ∀ y q : ℝ, y₀ ≤ y → 0 ≤ q → q ≤ 1 →
          (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y
              (2 * V / Real.log y) ω ^ q ∂μ)
            ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by
  intro V hV
  obtain ⟨d, hd⟩ := exists_drop (2 * V)
  obtain ⟨y₀, H⟩ := H d (2 * V) (by linarith) (le_trans (le_max_left _ _) hd)
  refine ⟨max y₀ 2, ?_⟩
  intro X μ hX y q hy hq0 hq1
  have hyy₀ : y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : (2 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hlog0 : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hσ0 : (0 : ℝ) ≤ 2 * V / Real.log y := by positivity
  have hσ : |2 * V / Real.log y| * Real.log y ≤ 2 * V := by
    rw [abs_of_nonneg hσ0, div_mul_cancel₀ _ (ne_of_gt hlog0)]
  exact H X μ hX y (2 * V / Real.log y) (2 * V) q hyy₀ hσ0 (by linarith) le_rfl hσ hq0 hq1

theorem exists_const_integral_chaosShift_rpow_le_shift :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ V : ℝ, 0 ≤ V → ∃ y₀ : ℝ,
        ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
          ∀ y q : ℝ, y₀ ≤ y → 0 ≤ q → q ≤ 1 →
            (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y
                (2 * V / Real.log y) ω ^ q ∂μ)
              ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by
  obtain ⟨C', hC', H⟩ := exists_const_integral_chaosShift_rpow_le_of_top (Ω := Ω)
  exact ⟨C', hC', le_const_integral_chaosShift_rpow_shift_of_top H⟩

theorem reduction_lower_chaosShift_absorbed_of_bounds {c C V₀ C' : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hV₀ : 0 < V₀) (hC' : 0 < C')
    (H :
      ∀ V : ℝ, V₀ ≤ V → ∃ x₀ : ℝ,
        ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
          ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
            c * ((∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
                  - C / Real.exp V
                      * (∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ)
                          ^ (1 / (2 * q))
                  - C / Real.sqrt (Real.log x))
              ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)))
    (HB :
      ∀ V : ℝ, 0 ≤ V → ∃ y₀ : ℝ,
        ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
          ∀ y q : ℝ, y₀ ≤ y → 0 ≤ q → q ≤ 1 →
            (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) y
                (2 * V / Real.log y) ω ^ q ∂μ)
              ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q)) :
    ∀ V : ℝ, V₀ ≤ V → ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          c * ((∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
                - (C * max 1 C' + C) / Real.exp V
                    * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ))
            ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  intro V hV
  have hV0 : (0 : ℝ) ≤ V := le_trans hV₀.le hV
  obtain ⟨x₁, H⟩ := H V hV
  obtain ⟨y₀, HB⟩ := HB V hV0
  refine ⟨max (max x₁ y₀) (Real.exp (Real.exp (4 * V + 16))), ?_⟩
  intro f μ hf x q hx hq23 hq1
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hyy₀ : y₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (Real.exp (4 * V + 16)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : Real.exp (4 * V + 16) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hlogx0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx
  have hL : 4 * V + 16 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlogx0).2 hlogx
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have hr1 : 1 / (2 * q) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hW1 : (1 : ℝ) ≤ 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith
  have hW0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by linarith
  have hWle : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x))
      ≤ 1 + Real.sqrt (Real.log (Real.log x)) := by nlinarith
  have hWr0 : (0 : ℝ) ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg hW0.le _
  
  have hsqrtL : Real.sqrt (Real.log (Real.log x)) ≤ Real.log (Real.log x) / 4 := by
    have hle : Real.log (Real.log x) ≤ (Real.log (Real.log x) / 4) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by linarith)] at h
  have hsqrtlogx : Real.sqrt (Real.log x) = Real.exp (Real.log (Real.log x) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogx0]
    congr 1
    ring
  have hev : Real.exp V * (1 + Real.sqrt (Real.log (Real.log x))) ≤ Real.sqrt (Real.log x) := by
    have hq1' : Real.exp V ≤ Real.exp (Real.log (Real.log x) / 4) :=
      Real.exp_le_exp.2 (by linarith)
    have hq2 : 1 + Real.sqrt (Real.log (Real.log x))
        ≤ Real.exp (Real.log (Real.log x) / 4) := by
      have := Real.add_one_le_exp (Real.log (Real.log x) / 4)
      linarith
    have hpos1 : (0 : ℝ) < Real.exp (Real.log (Real.log x) / 4) := Real.exp_pos _
    calc Real.exp V * (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ Real.exp (Real.log (Real.log x) / 4)
            * Real.exp (Real.log (Real.log x) / 4) := by
          refine mul_le_mul hq1' hq2 (by linarith) hpos1.le
      _ = Real.exp (Real.log (Real.log x) / 2) := by
          rw [← Real.exp_add]; ring_nf
      _ = Real.sqrt (Real.log x) := hsqrtlogx.symm
  have hsq0 : (0 : ℝ) < Real.sqrt (Real.log x) :=
    lt_of_lt_of_le (by positivity) hev
  
  have hcollar : C / Real.sqrt (Real.log x)
      ≤ C / Real.exp V
        * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have hmono : (1 + Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ)
        ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hW0 hWle (by norm_num)
    have hb1 : (1 : ℝ) ≤ 1 + Real.sqrt (Real.log (Real.log x)) := by linarith
    have hhalf : (1 + Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ)
        = (Real.sqrt (1 + Real.sqrt (Real.log (Real.log x))))⁻¹ := by
      rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt (Real.log (Real.log x))),
        ← Real.sqrt_eq_rpow]
    have hsr : Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ 1 + Real.sqrt (Real.log (Real.log x)) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) + Real.sqrt (Real.log (Real.log x))
        ≤ (1 + Real.sqrt (Real.log (Real.log x))) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hsrpos : (0 : ℝ) < Real.sqrt (1 + Real.sqrt (Real.log (Real.log x))) :=
      Real.sqrt_pos.2 (by linarith)
    have hgoal : Real.exp V * Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ Real.sqrt (Real.log x) :=
      le_trans (mul_le_mul_of_nonneg_left hsr (Real.exp_pos V).le) hev
    have hstep : C / Real.sqrt (Real.log x)
        ≤ C / Real.exp V * (1 + Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
      have hrw : C / Real.exp V * (Real.sqrt (1 + Real.sqrt (Real.log (Real.log x))))⁻¹
          = C / (Real.exp V * Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))) := by
        field_simp
      rw [hhalf, hrw, div_le_div_iff₀ hsq0 (by positivity)]
      exact mul_le_mul_of_nonneg_left hgoal hC.le
    exact hstep.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  
  have hlinv : (0 : ℝ) ≤ (Real.log x)⁻¹ := by positivity
  have hE2 : (0 : ℝ) ≤ ∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x
      (2 * V / Real.log x) ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (chaosShift_nonneg hlinv ω) _
  have hB := HB X μ hX x q hyy₀ hq0.le hq1
  have hBr : (∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x
        (2 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
      ≤ max 1 C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have hstep := Real.rpow_le_rpow hE2 hB hr0
    rw [Real.mul_rpow hC'.le (Real.rpow_nonneg hW0.le _), ← Real.rpow_mul hW0.le,
      show -q * (1 / (2 * q)) = -(1 / 2 : ℝ) by field_simp] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (rpow_le_max_one hC' hr0 hr1) hWr0)
  
  have hkey : C / Real.exp V * (∫ ω, chaosShift
        (fun ω => compMultExtension fun p => X p ω) x (2 * V / Real.log x) ω ^ q ∂μ)
          ^ (1 / (2 * q)) + C / Real.sqrt (Real.log x)
      ≤ (C * max 1 C' + C) / Real.exp V
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hBr (by positivity : (0 : ℝ) ≤ C / Real.exp V)
    have h4 : C / Real.exp V
          * (max 1 C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ))
        + C / Real.exp V
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ)
        = (C * max 1 C' + C) / Real.exp V
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
      field_simp
    linarith [hcollar]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
    (H _ μ hX.isSteinhausRMF x q hxx₁ hq23 hq1)

theorem reduction_lower_chaosShift :
    ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < V₀ ∧
      ∀ V : ℝ, V₀ ≤ V → ∃ x₀ : ℝ,
        ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
          ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
            c * ((∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
                  - C / Real.exp V
                      * (∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ)
                          ^ (1 / (2 * q))
                  - C / Real.sqrt (Real.log x))
              ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hM⟩ := meanSquare_ge_chaosShift (Ω := Ω)
  obtain ⟨c₂, C₂, hc₂, hC₂, x₀, hprop⟩ := reduction_lower_meanSquare (Ω := Ω)
  have hc₀0 : (0 : ℝ) < min c₁ 1 := lt_min hc₁ one_pos
  exact ⟨c₂ * min c₁ 1, max ((1 + C₁) / min c₁ 1) (C₂ / min c₁ 1), 1, by positivity,
    lt_of_lt_of_le (by positivity : (0 : ℝ) < C₂ / min c₁ 1) (le_max_right _ _), one_pos,
    reduction_lower_chaosShift_of_bounds hc₁ hC₁ hc₂ hM hprop⟩

theorem reduction_lower_chaosShift_absorbed :
    ∃ c C₀ V₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < V₀ ∧
      ∀ V : ℝ, V₀ ≤ V → ∃ x₀ : ℝ,
        ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
          ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
            c * ((∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ) ^ (1 / (2 * q))
                  - C₀ / Real.exp V
                      * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ))
              ≤ (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  obtain ⟨c, C, V₀, hc, hC, hV₀, H⟩ := reduction_lower_chaosShift (Ω := Ω)
  obtain ⟨C', hC', HB⟩ := exists_const_integral_chaosShift_rpow_le_shift (Ω := Ω)
  exact ⟨c, C * max 1 C' + C, V₀, hc, by positivity, hV₀,
    reduction_lower_chaosShift_absorbed_of_bounds hc hC hV₀ hC' H HB⟩

end RMF
end HarperUnit127

/- Source: RMF.Reduction.Upper -/
section HarperUnit128
open MeasureTheory

open scoped Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

theorem reduction_upper :
    ∃ (C K c : ℝ) (y₀ : ℕ), 0 < C ∧ 0 ≤ K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ (x : ℝ) (y : ℕ) (q : ℝ), y₀ ≤ y →
          5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ Real.sqrt x / 2 → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ
              + C * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q :=
  reduction_upper_of_core (P := IsSteinhausRMF) reduction_core

theorem periodisation_upper :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ y q : ℝ, 2 ≤ y → 1 / 2 < q → q ≤ 1 →
        ∫ ω, eulerLineIntegral f y ω ^ q ∂μ
          ≤ 8 * (∑' n : ℤ, shiftWeight q n) * ∫ ω, chaosUnit f y ω ^ q ∂μ := by
  intro f μ hf y q hy hq0 hq1
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hunit : ∀ ω, chaosUnit (fun ω => compMultExtension fun p => X p ω) y ω
      = (Real.log y)⁻¹ * ∫ h in Set.Ioc (0 : ℝ) 1, lineSq (1 / 2) X (⌊y⌋₊ + 1) ω h := by
    intro ω
    rw [chaosUnit, intervalIntegral.integral_of_le zero_le_one]
    rfl
  simp_rw [eulerLineIntegral, hunit]
  exact integral_rpow_line_le (1 / 2) (by norm_num) hX (⌊y⌋₊ + 1)
    (inv_nonneg.2 hlog.le) hq0 hq1

theorem reduction_upper_unitIntegral :
    ∃ (C K c : ℝ) (y₀ : ℕ), 0 < C ∧ 0 ≤ K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ (x : ℝ) (y : ℕ) (q : ℝ), y₀ ≤ y →
          5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ Real.sqrt x / 2 → 2 / 3 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * ∫ ω, chaosUnit f (y : ℝ) ω ^ q ∂μ
              + C * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q := by
  obtain ⟨C, K, c, y₀, hC, hK, hc, hy₀, hred⟩ := reduction_upper (Ω := Ω)
  set S : ℝ := ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n => shiftWeight_nonneg _ _
  refine ⟨C * (1 + 8 * S), K, c, y₀, by positivity, hK, hc, hy₀, ?_⟩
  intro f μ hf x y q hy₀y hyx hq23 hq1
  have hy0N : (2 : ℕ) ≤ y := le_trans hy₀ hy₀y
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0N
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hunit : (0 : ℝ) ≤ ∫ ω, chaosUnit f y ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (chaosUnit_nonneg hy2 ω) _
  have herr : (0 : ℝ) ≤ (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q :=
    (Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hlog _) (Real.exp_pos _)) q).le
  have hw : (∑' n : ℤ, shiftWeight q n) ≤ S := tsum_shiftWeight_le (by norm_num) hq23
  have hline : ∫ ω, eulerLineIntegral f y ω ^ q ∂μ
      ≤ (1 + 8 * S) * ∫ ω, chaosUnit f y ω ^ q ∂μ := by
    refine (periodisation_upper f μ hf y q hy2 (by linarith) hq1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hunit
  have h1 : C * ∫ ω, eulerLineIntegral f y ω ^ q ∂μ
      ≤ C * (1 + 8 * S) * ∫ ω, chaosUnit f y ω ^ q ∂μ := by
    calc C * ∫ ω, eulerLineIntegral f y ω ^ q ∂μ
        ≤ C * ((1 + 8 * S) * ∫ ω, chaosUnit f y ω ^ q ∂μ) :=
          mul_le_mul_of_nonneg_left hline hC.le
      _ = C * (1 + 8 * S) * ∫ ω, chaosUnit f y ω ^ q ∂μ := by ring
  have h2 : C * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q
      ≤ C * (1 + 8 * S) * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q :=
    mul_le_mul_of_nonneg_right (by nlinarith) herr
  linarith [hred f μ hf x y q hy₀y hyx (by linarith) hq1]

noncomputable def harperCutoff (x : ℝ) : ℝ :=
  Real.exp (Real.log x / Real.log (Real.log x) ^ 2)

@[simp]
lemma log_harperCutoff (x : ℝ) :
    Real.log (harperCutoff x) = Real.log x / Real.log (Real.log x) ^ 2 :=
  Real.log_exp _

omit [MeasurableSpace Ω] in

lemma chaosUnit_floor_le {f : Ω → ArithmeticFunction ℂ} {y : ℝ} (hy : 4 ≤ y) (ω : Ω) :
    chaosUnit f ((⌊y⌋₊ : ℕ) : ℝ) ω ≤ 2 * chaosUnit f y ω := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hfl : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    have : (1 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ y))
    exact_mod_cast this
  have hfl3 : (3 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    have : (3 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (3 : ℝ) ≤ y))
    exact_mod_cast this
  have hfle : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
  have hlogfl : (0 : ℝ) < Real.log ((⌊y⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogy : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  
  have hfloor : ⌊((⌊y⌋₊ : ℕ) : ℝ)⌋₊ = ⌊y⌋₊ := Nat.floor_natCast _
  
  have hsq : y ≤ ((⌊y⌋₊ : ℕ) : ℝ) ^ 2 := by
    have h1 : y - 1 ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one y
      linarith
    nlinarith
  have hlog2 : Real.log y ≤ 2 * Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
    have := Real.log_le_log (by linarith) hsq
    rwa [Real.log_pow] at this
  have hJ : (0 : ℝ) ≤ ∫ h in (0 : ℝ)..1,
      ‖randomEulerProduct f (⌊y⌋₊ + 1) (((1 / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I) ω‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun h _ => by positivity
  rw [chaosUnit, chaosUnit, hfloor, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hJ
  rw [← sub_nonneg]
  have hkey : (Real.log ((⌊y⌋₊ : ℕ) : ℝ))⁻¹ ≤ 2 * (Real.log y)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hlogfl]
    have hinv : (0 : ℝ) < (Real.log y)⁻¹ := inv_pos.2 hlogy
    have hmul := mul_le_mul_of_nonneg_left hlog2 hinv.le
    rw [inv_mul_cancel₀ hlogy.ne'] at hmul
    linarith
  linarith

lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt ht.le] at h
  linarith

lemma sqrt_le_of_le {L : ℝ} (hL : 36 ≤ L) : (6 : ℝ) ≤ Real.sqrt L := by
  have h := Real.sqrt_le_sqrt hL
  rwa [show Real.sqrt 36 = 6 by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

lemma three_log_le {L : ℝ} (hL : 36 ≤ L) : 3 * Real.log L ≤ L := by
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 := log_le_two_sqrt hL0
  have h2 := sqrt_le_of_le hL
  nlinarith [Real.sq_sqrt hL0.le, Real.sqrt_nonneg L]

lemma cube_le_exp {L : ℝ} (hL : 36 ≤ L) : L ^ 3 ≤ Real.exp L := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hpow : L ^ (3 : ℕ) = Real.exp (Real.log L * 3) := by
    rw [← Real.rpow_natCast L 3, Real.rpow_def_of_pos hL0]
    norm_num
  rw [hpow]
  exact Real.exp_le_exp.2 (by linarith [three_log_le hL])

lemma le_exp_div_sq {L : ℝ} (hL : 36 ≤ L) : L ≤ Real.exp L / L ^ 2 := by
  have hL0 : (0 : ℝ) < L := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc L * L ^ 2 = L ^ 3 := by ring
    _ ≤ Real.exp L := cube_le_exp hL

lemma harper_regime {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    0 < x ∧ Real.exp 36 ≤ Real.log x ∧ 36 ≤ Real.log (Real.log x) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have h1 : Real.exp 36 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 36)]
    exact Real.log_le_log (Real.exp_pos _) hx
  refine ⟨hx0, h1, ?_⟩
  rw [← Real.log_exp 36]
  exact Real.log_le_log (Real.exp_pos _) h1

lemma harperCutoff_sieve {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    5 * ((⌊harperCutoff x⌋₊ : ℝ)) * (1 + Real.log ((⌊harperCutoff x⌋₊ : ℝ))) ^ 3
        * Real.log ((⌊harperCutoff x⌋₊ : ℝ))
      ≤ Real.sqrt x / 2 := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  have hu37 : (37 : ℝ) ≤ Real.log x := by
    have := Real.add_one_le_exp (36 : ℝ)
    linarith
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  have hlogY : Real.log (harperCutoff x) = Real.log x / Real.log (Real.log x) ^ 2 :=
    log_harperCutoff x
  have hlogY0 : (0 : ℝ) < Real.log (harperCutoff x) := by
    rw [hlogY]; positivity
  have hY1 : (1 : ℝ) < harperCutoff x := by
    rw [harperCutoff, show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.2 (by rw [← hlogY]; exact hlogY0)
  have hY0 : (0 : ℝ) < harperCutoff x := by linarith
  have hy1 : (1 : ℝ) ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ ⌊harperCutoff x⌋₊ := Nat.le_floor (by exact_mod_cast hY1.le)
    exact_mod_cast this
  have hyY : ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ≤ harperCutoff x := Nat.floor_le hY0.le
  have hlogy0 : 0 ≤ Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := Real.log_nonneg hy1
  have hlogyY : Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ≤ Real.log (harperCutoff x) :=
    Real.log_le_log (by linarith) hyY
  
  have step1 : 5 * ((⌊harperCutoff x⌋₊ : ℝ)) * (1 + Real.log ((⌊harperCutoff x⌋₊ : ℝ))) ^ 3
      * Real.log ((⌊harperCutoff x⌋₊ : ℝ))
      ≤ 5 * harperCutoff x * (1 + Real.log (harperCutoff x)) ^ 4 := by
    have h3 : (1 + Real.log ((⌊harperCutoff x⌋₊ : ℝ))) ^ 3
        ≤ (1 + Real.log (harperCutoff x)) ^ 3 := by
      gcongr
    have h4 : Real.log ((⌊harperCutoff x⌋₊ : ℝ)) ≤ 1 + Real.log (harperCutoff x) := by linarith
    have hA : 5 * ((⌊harperCutoff x⌋₊ : ℝ)) ≤ 5 * harperCutoff x := by linarith
    have hB0 : (0 : ℝ) ≤ (1 + Real.log ((⌊harperCutoff x⌋₊ : ℝ))) ^ 3 := by positivity
    have hAB : 5 * ((⌊harperCutoff x⌋₊ : ℝ)) * (1 + Real.log ((⌊harperCutoff x⌋₊ : ℝ))) ^ 3
        ≤ 5 * harperCutoff x * (1 + Real.log (harperCutoff x)) ^ 3 :=
      mul_le_mul hA h3 hB0 (by linarith)
    exact le_trans (mul_le_mul hAB h4 hlogy0 (by positivity)) (le_of_eq (by ring))
  
  have step2 : 5 * harperCutoff x * (1 + Real.log (harperCutoff x)) ^ 4
      ≤ 5 * Real.exp (5 * Real.log (harperCutoff x)) := by
    have hexp4 : (1 + Real.log (harperCutoff x)) ^ 4
        ≤ Real.exp (4 * Real.log (harperCutoff x)) := by
      have h1 : 1 + Real.log (harperCutoff x) ≤ Real.exp (Real.log (harperCutoff x)) := by
        have := Real.add_one_le_exp (Real.log (harperCutoff x))
        linarith
      calc (1 + Real.log (harperCutoff x)) ^ 4
          ≤ (Real.exp (Real.log (harperCutoff x))) ^ 4 := by
            gcongr
        _ = Real.exp (4 * Real.log (harperCutoff x)) := by
            rw [← Real.exp_nat_mul]
            norm_num
    have hYe : harperCutoff x = Real.exp (Real.log (harperCutoff x)) := (Real.exp_log hY0).symm
    calc 5 * harperCutoff x * (1 + Real.log (harperCutoff x)) ^ 4
        ≤ 5 * Real.exp (Real.log (harperCutoff x))
            * Real.exp (4 * Real.log (harperCutoff x)) := by
          rw [← hYe]
          exact mul_le_mul_of_nonneg_left hexp4 (by positivity)
      _ = 5 * Real.exp (5 * Real.log (harperCutoff x)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 1
          ring_nf
  
  have step3 : 5 * Real.exp (5 * Real.log (harperCutoff x)) ≤ Real.sqrt x / 2 := by
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
      ring_nf
    have hLsq : (1296 : ℝ) ≤ Real.log (Real.log x) ^ 2 := by nlinarith
    have hbnd : 5 * Real.log (harperCutoff x) ≤ Real.log x / 4 := by
      rw [hlogY]
      have h1 : Real.log x / Real.log (Real.log x) ^ 2 ≤ Real.log x / 1296 := by
        gcongr
      linarith
    have hlog10 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
      linarith
    have h52 : Real.log 5 + Real.log 2 = Real.log 10 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    calc 5 * Real.exp (5 * Real.log (harperCutoff x))
        = Real.exp (Real.log 5 + 5 * Real.log (harperCutoff x)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log x / 2 - Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = Real.sqrt x / 2 := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), hsq]
  linarith

lemma log_harperCutoff_ge {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.log (Real.log x) ≤ Real.log (harperCutoff x) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  rw [log_harperCutoff]
  have h := le_exp_div_sq hL36
  rwa [Real.exp_log hu0] at h

lemma exp_le_harperCutoff {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.exp 36 ≤ harperCutoff x := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hY0 : (0 : ℝ) < harperCutoff x := by
    rw [harperCutoff]; exact Real.exp_pos _
  calc Real.exp 36 ≤ Real.exp (Real.log (Real.log x)) := Real.exp_le_exp.2 hL36
    _ ≤ Real.exp (Real.log (harperCutoff x)) := Real.exp_le_exp.2 (log_harperCutoff_ge hx)
    _ = harperCutoff x := Real.exp_log hY0

lemma log_le_harperCutoff {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.log x ≤ harperCutoff x := by
  obtain ⟨-, hu36, -⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  have hY0 : (0 : ℝ) < harperCutoff x := by rw [harperCutoff]; exact Real.exp_pos _
  calc Real.log x = Real.exp (Real.log (Real.log x)) := (Real.exp_log hu0).symm
    _ ≤ Real.exp (Real.log (harperCutoff x)) := Real.exp_le_exp.2 (log_harperCutoff_ge hx)
    _ = harperCutoff x := Real.exp_log hY0

lemma le_floor_harperCutoff {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) {m : ℕ}
    (hm : Real.log ((m : ℝ) + 1) ≤ Real.log (Real.log x)) :
    m ≤ ⌊harperCutoff x⌋₊ := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  have hY0 : (0 : ℝ) < harperCutoff x := by
    rw [harperCutoff]
    exact Real.exp_pos _
  have hkey : Real.log (Real.log x) ≤ Real.log (harperCutoff x) := log_harperCutoff_ge hx
  have hYm : ((m : ℝ) + 1) ≤ harperCutoff x := by
    calc ((m : ℝ) + 1) = Real.exp (Real.log ((m : ℝ) + 1)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log (harperCutoff x)) := Real.exp_le_exp.2 (le_trans hm hkey)
      _ = harperCutoff x := Real.exp_log hY0
  have hfl : m + 1 ≤ ⌊harperCutoff x⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    exact hYm
  omega

lemma harper_regime_of {T x : ℝ} (hT : 36 ≤ T) (hx : Real.exp (Real.exp T) ≤ x) :
    Real.exp (Real.exp 36) ≤ x ∧ T ≤ Real.log (Real.log x) := by
  have h36 : Real.exp (Real.exp 36) ≤ Real.exp (Real.exp T) :=
    Real.exp_le_exp.2 (Real.exp_le_exp.2 hT)
  refine ⟨le_trans h36 hx, ?_⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) (le_trans h36 hx)
  have h1 : Real.exp T ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp T)]
    exact Real.log_le_log (Real.exp_pos _) hx
  rw [← Real.log_exp T]
  exact Real.log_le_log (Real.exp_pos _) h1

lemma harper_error_bound {x C K c q ℓ : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hc : 0 < c)
    (hx : Real.exp (Real.exp 36) ≤ x)
    (hthr : 3 * (|Real.log C| + K) / c ≤ Real.log (Real.log x))
    (hq0 : 2 / 3 ≤ q) (hq1 : q ≤ 1)
    (hℓ0 : 0 < ℓ) (hℓY : ℓ ≤ Real.log (harperCutoff x)) :
    C * (ℓ ^ K * Real.exp (-c * Real.log x / ℓ)) ^ q
      ≤ Real.exp (-(c / 3 * Real.log (Real.log x) ^ 2)) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  have hu1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.add_one_le_exp (36 : ℝ)
    linarith
  have hq0' : (0 : ℝ) < q := by linarith
  have hlogY : Real.log (harperCutoff x) = Real.log x / Real.log (Real.log x) ^ 2 :=
    log_harperCutoff x
  have hLsq : (1 : ℝ) ≤ Real.log (Real.log x) ^ 2 := by nlinarith
  
  have hkey : ℓ * Real.log (Real.log x) ^ 2 ≤ Real.log x := by
    have h := hℓY
    rw [hlogY] at h
    calc ℓ * Real.log (Real.log x) ^ 2
        ≤ (Real.log x / Real.log (Real.log x) ^ 2) * Real.log (Real.log x) ^ 2 := by gcongr
      _ = Real.log x := by field_simp
  have hℓu : ℓ ≤ Real.log x := by nlinarith
  have hexp : -c * Real.log x / ℓ ≤ -(c * Real.log (Real.log x) ^ 2) := by
    rw [div_le_iff₀ hℓ0]
    nlinarith [hkey, hc.le]
  
  have hbrk0 : (0 : ℝ) ≤ ℓ ^ K * Real.exp (-c * Real.log x / ℓ) := by positivity
  have hbrk : ℓ ^ K * Real.exp (-c * Real.log x / ℓ)
      ≤ Real.log x ^ K * Real.exp (-(c * Real.log (Real.log x) ^ 2)) :=
    mul_le_mul (Real.rpow_le_rpow hℓ0.le hℓu hK) (Real.exp_le_exp.2 hexp)
      (Real.exp_pos _).le (by positivity)
  
  have hexpand : (Real.log x ^ K * Real.exp (-(c * Real.log (Real.log x) ^ 2))) ^ q
      = Real.log x ^ (K * q) * Real.exp (-(c * Real.log (Real.log x) ^ 2) * q) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul hu0.le]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hpow : Real.log x ^ (K * q) ≤ Real.log x ^ K :=
    Real.rpow_le_rpow_of_exponent_le hu1
      (by nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ 1 - q)])
  have hE : Real.exp (-(c * Real.log (Real.log x) ^ 2) * q)
      ≤ Real.exp (-(2 * c / 3 * Real.log (Real.log x) ^ 2)) :=
    Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg (mul_nonneg hc.le
        (sq_nonneg (Real.log (Real.log x)))) (by linarith : (0 : ℝ) ≤ q - 2 / 3)])
  
  have hfin : C * (Real.log x ^ K * Real.exp (-(2 * c / 3 * Real.log (Real.log x) ^ 2)))
      ≤ Real.exp (-(c / 3 * Real.log (Real.log x) ^ 2)) := by
    have hu_pow : Real.log x ^ K = Real.exp (Real.log (Real.log x) * K) :=
      Real.rpow_def_of_pos hu0 K
    have hC_exp : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
    rw [hu_pow, hC_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : |Real.log C| + K ≤ c / 3 * Real.log (Real.log x) := by
      rw [div_le_iff₀ hc] at hthr
      linarith
    have h3 : Real.log C ≤ |Real.log C| := le_abs_self _
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ Real.log (Real.log x))
    nlinarith [h4, h3, abs_nonneg (Real.log C), hK, hL36]
  
  have hstep : C * (ℓ ^ K * Real.exp (-c * Real.log x / ℓ)) ^ q
      ≤ C * (Real.log x ^ K * Real.exp (-(2 * c / 3 * Real.log (Real.log x) ^ 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    refine le_trans (Real.rpow_le_rpow hbrk0 hbrk hq0'.le) ?_
    rw [hexpand]
    exact mul_le_mul hpow hE (Real.exp_pos _).le (Real.rpow_nonneg hu0.le K)
  linarith

theorem harper_upper_le_euler :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ
              + Real.exp (-(c * Real.log (Real.log x) ^ 2)) := by
  obtain ⟨C, K, c, y₀, hC, hK, hc, hy₀, hred⟩ := reduction_upper_unitIntegral (Ω := Ω)
  refine ⟨2 * C, c / 3, by linarith, by linarith,
    Real.exp (Real.exp (max 36 (max (Real.log ((y₀ : ℝ) + 1))
      (3 * (|Real.log C| + K) / c)))), ?_⟩
  intro f μ hf x q hx hq0 hq1
  obtain ⟨hx36, hLT⟩ := harper_regime_of (le_max_left _ _) hx
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx36
  
  have hm : Real.log ((y₀ : ℝ) + 1) ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLT
  have hthr : 3 * (|Real.log C| + K) / c ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLT
  
  have hexp36 : (37 : ℝ) ≤ Real.exp 36 := by
    have := Real.add_one_le_exp (36 : ℝ); linarith
  have hY36 : Real.exp 36 ≤ harperCutoff x := exp_le_harperCutoff hx36
  have hY4 : (4 : ℝ) ≤ harperCutoff x := by linarith
  have hY2 : (2 : ℝ) ≤ harperCutoff x := by linarith
  have hfl2 : (2 : ℝ) ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have h : (2 : ℕ) ≤ ⌊harperCutoff x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast h
  have hkey := hred f μ hf x ⌊harperCutoff x⌋₊ q
    (le_floor_harperCutoff hx36 hm) (harperCutoff_sieve hx36) hq0 hq1
  refine le_trans hkey ?_
  
  have hmain : ∫ ω, chaosUnit f ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ω ^ q ∂μ
      ≤ 2 * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ := by
    have hint : Integrable (fun ω => chaosUnit f (harperCutoff x) ω ^ q) μ :=
      integrable_chaosUnit_rpow hf hY2 (by linarith)
    have hle : ∀ ω, chaosUnit f ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ω ^ q
        ≤ 2 * chaosUnit f (harperCutoff x) ω ^ q := by
      intro ω
      have hnn : 0 ≤ chaosUnit f (harperCutoff x) ω := chaosUnit_nonneg hY2 ω
      calc chaosUnit f ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ω ^ q
          ≤ (2 * chaosUnit f (harperCutoff x) ω) ^ q :=
            Real.rpow_le_rpow (chaosUnit_nonneg hfl2 ω)
              (chaosUnit_floor_le hY4 ω) (by linarith)
        _ = 2 ^ q * chaosUnit f (harperCutoff x) ω ^ q :=
            Real.mul_rpow (by norm_num) hnn
        _ ≤ 2 * chaosUnit f (harperCutoff x) ω ^ q := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnn q)
            calc (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
              _ = 2 := Real.rpow_one 2
    have h2 := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω =>
        Real.rpow_nonneg (chaosUnit_nonneg hfl2 ω) q)
      (hint.const_mul 2) (Filter.Eventually.of_forall hle)
    rwa [integral_const_mul] at h2
  have h1 : C * ∫ ω, chaosUnit f ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ω ^ q ∂μ
      ≤ 2 * C * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ := by
    calc C * ∫ ω, chaosUnit f ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) ω ^ q ∂μ
        ≤ C * (2 * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ) :=
          mul_le_mul_of_nonneg_left hmain hC.le
      _ = 2 * C * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ := by ring
  
  have herr := harper_error_bound (x := x) (C := C) (K := K) (c := c) (q := q)
    (ℓ := Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) hC hK hc hx36 hthr hq0 hq1
    (Real.log_pos (by linarith))
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))
  linarith

lemma loglog_harperCutoff {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.log (Real.log (harperCutoff x))
      = Real.log (Real.log x) - 2 * Real.log (Real.log (Real.log x)) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hu0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hu36
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  rw [log_harperCutoff, Real.log_div (ne_of_gt hu0) (by positivity), Real.log_pow]
  push_cast
  ring

lemma loglog_harperCutoff_ge {x : ℝ} (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.log (Real.log x) / 4 ≤ Real.log (Real.log (harperCutoff x)) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  rw [loglog_harperCutoff hx]
  have h1 : Real.log (Real.log (Real.log x)) ≤ 2 * Real.sqrt (Real.log (Real.log x)) :=
    log_le_two_sqrt hL0
  have hs2 : Real.sqrt (Real.log (Real.log x)) ^ 2 = Real.log (Real.log x) :=
    Real.sq_sqrt hL0.le
  have hs6 : (6 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL36
  nlinarith [h1, hs2, hs6, Real.sqrt_nonneg (Real.log (Real.log x))]

lemma rpow_neg_loglog_harperCutoff_le {x q : ℝ} (hx : Real.exp (Real.exp 36) ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 + (1 - q) * Real.sqrt (Real.log (Real.log (harperCutoff x)))) ^ (-q)
      ≤ 2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  have ht : (0 : ℝ) ≤ 1 - q := by linarith
  have hM : Real.sqrt (Real.log (Real.log x)) / 2
      ≤ Real.sqrt (Real.log (Real.log (harperCutoff x))) := by
    have h := Real.sqrt_le_sqrt (loglog_harperCutoff_ge hx)
    rwa [Real.sqrt_div hL0.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hA0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    have := mul_nonneg ht (Real.sqrt_nonneg (Real.log (Real.log x)))
    linarith
  have hB0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log (harperCutoff x))) := by
    have := mul_nonneg ht (Real.sqrt_nonneg (Real.log (Real.log (harperCutoff x))))
    linarith
  have hAB : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x))
      ≤ 2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log (harperCutoff x)))) := by
    have := mul_le_mul_of_nonneg_left hM ht
    linarith
  have hstep : (2 : ℝ) ^ (-q)
      * (1 + (1 - q) * Real.sqrt (Real.log (Real.log (harperCutoff x)))) ^ (-q)
      ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
    rw [← Real.mul_rpow (by norm_num) hB0.le]
    exact Real.rpow_le_rpow_of_nonpos hA0 hAB (by linarith)
  have h2q : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-q) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ -q)
    rwa [Real.rpow_neg (by norm_num), Real.rpow_one] at h
  have hBq : (0 : ℝ)
      < (1 + (1 - q) * Real.sqrt (Real.log (Real.log (harperCutoff x)))) ^ (-q) :=
    Real.rpow_pos_of_pos hB0 _
  nlinarith [hstep, mul_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (-q) - 2⁻¹) hBq.le]

lemma harper_error_le_target {x c q : ℝ} (hc : 0 < c) (hx : Real.exp (Real.exp 36) ≤ x)
    (hthr : 1 / c ≤ Real.log (Real.log x)) (hq0 : 2 / 3 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (-(c * Real.log (Real.log x) ^ 2))
      ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hL0 : (0 : ℝ) < Real.log (Real.log x) := by linarith
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (Real.log (Real.log x)) ^ 2 = Real.log (Real.log x) :=
    Real.sq_sqrt hL0.le
  have hs6 : (6 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL36
  have hA0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) hs0
    linarith
  have hAL : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
    nlinarith [hs2, hs6, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 3 - (1 - q)) hs0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) - 6) hs0]
  have hstep1 : Real.log (Real.log x) ^ (-q)
      ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hA0 hAL (by linarith)
  have hstep2 : Real.log (Real.log x) ^ (-(1 : ℝ)) ≤ Real.log (Real.log x) ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hinv : Real.log (Real.log x) ^ (-(1 : ℝ)) = (Real.log (Real.log x))⁻¹ := by
    rw [Real.rpow_neg hL0.le, Real.rpow_one]
  have hexp : Real.exp (-(c * Real.log (Real.log x) ^ 2))
      ≤ (Real.log (Real.log x))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ hL0 ?_
    have h1 : (1 : ℝ) ≤ c * Real.log (Real.log x) := by
      rw [div_le_iff₀ hc] at hthr
      linarith
    have h2 := Real.add_one_le_exp (c * Real.log (Real.log x) ^ 2)
    nlinarith [h1, h2, mul_nonneg (by linarith : (0 : ℝ) ≤ c * Real.log (Real.log x) - 1)
      hL0.le]
  linarith [hstep1, hstep2, hinv, hexp]

theorem euler_unitIntegral_moment_le :
    ∃ C' y₀ : ℝ, 0 < C' ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ y q : ℝ, y₀ ≤ y → 0 ≤ q → q ≤ 1 →
          ∫ ω, chaosUnit f y ω ^ q ∂μ
            ≤ C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by
  obtain ⟨D, x₀, C, hC, H⟩ := exists_const_integral_chaosUnit_rpow_le (Ω := Ω)
  refine ⟨2 * C, max x₀ (Real.exp (Real.exp (2 * ((D : ℝ) + 1)))), by linarith, ?_⟩
  intro f μ hf y q hy hq0 hq1
  obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
  have hxx₀ : x₀ ≤ y := le_trans (le_max_left _ _) hy
  have hexp : Real.exp (Real.exp (2 * ((D : ℝ) + 1))) ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogy : Real.exp (2 * ((D : ℝ) + 1)) ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hexp
  have hlogy0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le (Real.exp_pos _) hlogy
  have hL : 2 * ((D : ℝ) + 1) ≤ Real.log (Real.log y) :=
    (Real.le_log_iff_exp_le hlogy0).2 hlogy
  have hD : (D : ℝ) ≤ Real.log (Real.log y) := by linarith
  
  have ht : Real.log (Real.log y) / 2 ≤ (harperBlockCount D y : ℝ) := by
    rw [cast_harperBlockCount hD]
    have hfl : Real.log (Real.log y) < (⌊Real.log (Real.log y)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have ht0 : (0 : ℝ) ≤ (harperBlockCount D y : ℝ) := Nat.cast_nonneg _
  
  have htar := rpow_neg_target_le_of_quarter_le
    (t := (harperBlockCount D y : ℝ)) (Λ := Real.log (Real.log y)) (by linarith) hq0 hq1
  calc ∫ ω, chaosUnit (fun ω => compMultExtension fun p => Y p ω) y ω ^ q ∂μ
      ≤ C * (1 + (1 - q) * Real.sqrt (harperBlockCount D y : ℝ)) ^ (-q) :=
        H Y μ hY y q hxx₀ hq0 hq1
    _ ≤ C * (2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q)) :=
        mul_le_mul_of_nonneg_left htar hC.le
    _ = 2 * C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log y))) ^ (-q) := by ring

theorem harper_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨C', y₀, hC'0, hEu⟩ := euler_unitIntegral_moment_le (Ω := Ω)
  obtain ⟨C₁, c₁, hC₁, hc₁, x₁, hup⟩ := harper_upper_le_euler (Ω := Ω)
  refine ⟨2 * C₁ * C' + 1, by positivity,
    max (max x₁ (Real.exp (Real.exp (max 36 (1 / c₁))))) (Real.exp y₀), ?_⟩
  intro f μ hf x q hx hq0 hq1
  have hxa : max x₁ (Real.exp (Real.exp (max 36 (1 / c₁)))) ≤ x := le_trans (le_max_left _ _) hx
  have hxb : Real.exp y₀ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx36, hLT⟩ := harper_regime_of (le_max_left _ _) (le_trans (le_max_right _ _) hxa)
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx36
  have hthr : 1 / c₁ ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hLT
  have hY : y₀ ≤ harperCutoff x :=
    le_trans ((Real.le_log_iff_exp_le hx0).2 hxb) (log_le_harperCutoff hx36)
  have h1 := hup f μ hf x q (le_trans (le_max_left _ _) hxa) hq0 hq1
  have h2 := hEu f μ hf (harperCutoff x) q hY (by linarith) hq1
  have h3 := rpow_neg_loglog_harperCutoff_le hx36 (by linarith : (0 : ℝ) ≤ q) hq1
  have h4 := harper_error_le_target hc₁ hx36 hthr hq0 hq1
  have hI : C₁ * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ
      ≤ 2 * C₁ * C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
    calc C₁ * ∫ ω, chaosUnit f (harperCutoff x) ω ^ q ∂μ
        ≤ C₁ * (C' * (1 + (1 - q)
            * Real.sqrt (Real.log (Real.log (harperCutoff x)))) ^ (-q)) :=
          mul_le_mul_of_nonneg_left h2 hC₁.le
      _ ≤ C₁ * (C' * (2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC'0.le) hC₁.le
      _ = 2 * C₁ * C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by ring
  have hgoal : (2 * C₁ * C' + 1)
        * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
      = 2 * C₁ * C' * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
        + (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by ring
  rw [hgoal]
  linarith [h1, hI, h4]

lemma le_target_of_two_thirds {I₄₃ Iq C t q : ℝ} (hC0 : 0 < C) (ht0 : 0 ≤ t)
    (hq0 : 0 ≤ q) (hq23 : q ≤ 2 / 3) (hI0 : 0 ≤ I₄₃)
    (hdesc : Iq ≤ I₄₃ ^ (3 * q / 2))
    (h43 : I₄₃ ≤ C * (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ)) :
    Iq ≤ 3 * max 1 C * (1 + (1 - q) * t) ^ (-q) := by
  have hA0 : (0 : ℝ) < 1 + (1 - 2 / 3) * t := by linarith
  have hT0 : (0 : ℝ) < 1 + (1 - q) * t := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) ht0]
  have hApow : (0 : ℝ) ≤ (1 + (1 - 2 / 3) * t) ^ (-q) := Real.rpow_nonneg hA0.le _
  have hTpow : (0 : ℝ) ≤ (1 + (1 - q) * t) ^ (-q) := Real.rpow_nonneg hT0.le _
  have hstep : I₄₃ ^ (3 * q / 2)
      ≤ (C * (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ)) ^ (3 * q / 2) :=
    Real.rpow_le_rpow hI0 h43 (by linarith)
  have hsplit : (C * (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ)) ^ (3 * q / 2)
      = C ^ (3 * q / 2) * (1 + (1 - 2 / 3) * t) ^ (-q) := by
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hA0.le _), ← Real.rpow_mul hA0.le]
    congr 2
    ring
  have hCq : C ^ (3 * q / 2) ≤ max 1 C := by
    rcases le_or_gt C 1 with h | h
    · exact le_trans (Real.rpow_le_one hC0.le h (by linarith)) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hle := Real.rpow_le_rpow_of_exponent_le h.le (show 3 * q / 2 ≤ 1 by linarith)
      rwa [Real.rpow_one] at hle
  have hAT : (1 + (1 - 2 / 3) * t) ^ (-q) ≤ 3 * (1 + (1 - q) * t) ^ (-q) := by
    have hTA : 1 + (1 - q) * t ≤ 3 * (1 + (1 - 2 / 3) * t) := by
      nlinarith [mul_nonneg hq0 ht0]
    have h1 : (3 * (1 + (1 - 2 / 3) * t)) ^ (-q) ≤ (1 + (1 - q) * t) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hT0 hTA (by linarith)
    rw [Real.mul_rpow (by norm_num) hA0.le] at h1
    have hpos : (0 : ℝ) < (3 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero,
      one_mul] at hmul
    have h3 : (3 : ℝ) ^ q ≤ 3 := by
      have hle := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
        (show q ≤ 1 by linarith)
      rwa [Real.rpow_one] at hle
    exact le_trans hmul (mul_le_mul_of_nonneg_right h3 hTpow)
  calc Iq ≤ I₄₃ ^ (3 * q / 2) := hdesc
    _ ≤ C ^ (3 * q / 2) * (1 + (1 - 2 / 3) * t) ^ (-q) := by rw [← hsplit]; exact hstep
    _ ≤ max 1 C * (3 * (1 + (1 - q) * t) ^ (-q)) :=
        mul_le_mul hCq hAT hApow (le_trans zero_le_one (le_max_left _ _))
    _ = 3 * max 1 C * (1 + (1 - q) * t) ^ (-q) := by ring

lemma IsSteinhausRMF.measurable_normalisedSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (x : ℝ) : Measurable (normalisedSum f x) :=
  (Finset.measurable_sum _ fun n _ => hf.measurable_apply n).div_const _

lemma IsSteinhausRMF.ae_norm_normalisedSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (x : ℝ) :
    ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ (⌊x⌋₊ : ℝ) / Real.sqrt x := by
  have hall : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ = 1 := fun n hn =>
    hf.norm_apply (by have := (Finset.mem_Icc.1 hn).1; omega)
  filter_upwards [(Filter.eventually_all_finset _).2 hall] with ω hω
  have hnum : ‖randomSum f x ω‖ ≤ (⌊x⌋₊ : ℝ) := by
    rw [randomSum]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ))
      fun n hn => le_of_eq (hω n hn)) ?_
    simp
  rw [normalisedSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg x)]
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg x)

lemma IsSteinhausRMF.memLp_normalisedSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (x : ℝ) :
    MemLp (normalisedSum f x) (ENNReal.ofReal (4 / 3)) μ := by
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  exact (memLp_top_of_bound (hf.measurable_normalisedSum x).aestronglyMeasurable _
    (hf.ae_norm_normalisedSum_le x)).mono_exponent le_top

theorem harper_upper_full :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨C, hC0, x₀, hup⟩ := harper_upper (Ω := Ω)
  refine ⟨3 * max 1 C, by positivity, x₀, ?_⟩
  intro f μ hf x q hx hq0 hq1
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have ht0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hC1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hC2 : C ≤ max 1 C := le_max_right _ _
  rcases le_or_gt (2 / 3 : ℝ) q with hq23 | hq23
  · have hT0 : (0 : ℝ) ≤ 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) ht0]
    refine le_trans (hup f μ hf x q hx hq23 hq1)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT0 _))
  refine le_target_of_two_thirds hC0 ht0 hq0 hq23.le
    (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
    (integral_rpow_le_rpow_integral_of_le_two_thirds hq0 hq23.le
      (hf.memLp_normalisedSum x)) ?_
  rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num]
  exact hup f μ hf x (2 / 3) hx le_rfl (by norm_num)

lemma IsSteinhausRMF.integral_norm_normalisedSum_rpow_le_of_le
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ)
    {x X q : ℝ} (hx : 3 ≤ x) (hxX : x ≤ X) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ≤ max 1 X := by
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
    exact hY.isProbabilityMeasure
  have hX0 : (0 : ℝ) < X := by linarith
  have hsX0 : (0 : ℝ) ≤ Real.sqrt X := Real.sqrt_nonneg _
  
  have hb : ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ Real.sqrt X := by
    filter_upwards [hf.ae_norm_normalisedSum_le x] with ω hω
    refine le_trans hω ?_
    calc ((⌊x⌋₊ : ℕ) : ℝ) / Real.sqrt x ≤ x / Real.sqrt x :=
          div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (Real.sqrt_nonneg x)
      _ = Real.sqrt x := Real.div_sqrt
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hxX
  
  have hbq : ∀ᵐ ω ∂μ, ‖‖normalisedSum f x ω‖ ^ (2 * q)‖ ≤ Real.sqrt X ^ (2 * q) := by
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω (by linarith)
  have hint : Integrable (fun ω => ‖normalisedSum f x ω‖ ^ (2 * q)) μ :=
    (memLp_top_of_bound
      (((hf.measurable_normalisedSum x).norm.pow_const (2 * q)).aestronglyMeasurable) _
      hbq).integrable le_top
  
  have hpow : Real.sqrt X ^ (2 * q) = X ^ q := by
    rw [Real.rpow_mul hsX0]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hX0.le]
  calc (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
      ≤ ∫ _ : Ω, Real.sqrt X ^ (2 * q) ∂μ := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hb] with ω hω
        exact Real.rpow_le_rpow (norm_nonneg _) hω (by linarith)
    _ = Real.sqrt X ^ (2 * q) := by simp
    _ = X ^ q := hpow
    _ ≤ max 1 X := rpow_le_max_one hX0 hq0 hq1

theorem harper_upper_ge_three_of_full
    {P : (Ω → ArithmeticFunction ℂ) → Measure Ω → Prop}
    (Hfull : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
        ∀ x q : ℝ, x₀ ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q))
    (Hbdd : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
      ∀ x X q : ℝ, 3 ≤ x → x ≤ X → 0 ≤ q → q ≤ 1 →
        (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ≤ max 1 X) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨C₀, hC₀, x₀, H⟩ := Hfull
  refine ⟨max C₀ (max 1 (max x₀ 3)
      * (1 + Real.sqrt (Real.log (Real.log (max x₀ 3))))),
    lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro f μ hf x q hx hq0 hq1
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hT0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) hs0]
  rcases le_or_gt (max x₀ 3) x with hXx | hxX
  · 
    refine le_trans (H f μ hf x q (le_trans (le_max_left _ _) hXx) hq0 hq1) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _)
  
  have hX3 : (3 : ℝ) ≤ max x₀ 3 := le_max_right _ _
  have hsX0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log (max x₀ 3))) := Real.sqrt_nonneg _
  have hB1 : (1 : ℝ) ≤ 1 + Real.sqrt (Real.log (Real.log (max x₀ 3))) := by linarith
  have hLmono : Real.log (Real.log x) ≤ Real.log (Real.log (max x₀ 3)) :=
    Real.log_le_log (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hxX.le)
  have hup : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x))
      ≤ 1 + Real.sqrt (Real.log (Real.log (max x₀ 3))) := by
    have h := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) hs0
    rw [one_mul] at h
    linarith [Real.sqrt_le_sqrt hLmono]
  have hlow : (1 + Real.sqrt (Real.log (Real.log (max x₀ 3))))⁻¹
      ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
    have h1 : (1 + Real.sqrt (Real.log (Real.log (max x₀ 3)))) ^ (-q)
        ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hT0 hup (by linarith)
    have h2 : (1 + Real.sqrt (Real.log (Real.log (max x₀ 3)))) ^ (-(1 : ℝ))
        ≤ (1 + Real.sqrt (Real.log (Real.log (max x₀ 3)))) ^ (-q) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    rw [Real.rpow_neg_one] at h2
    linarith
  calc (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
      ≤ max 1 (max x₀ 3) :=
        Hbdd f μ hf x (max x₀ 3) q hx hxX.le hq0 hq1
    _ = (max 1 (max x₀ 3) * (1 + Real.sqrt (Real.log (Real.log (max x₀ 3)))))
          * (1 + Real.sqrt (Real.log (Real.log (max x₀ 3))))⁻¹ := by
        field_simp
    _ ≤ max C₀ (max 1 (max x₀ 3)
            * (1 + Real.sqrt (Real.log (Real.log (max x₀ 3)))))
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
        mul_le_mul (le_max_right _ _) hlow (by positivity)
          (le_trans hC₀.le (le_max_left _ _))

theorem harper_upper_ge_three :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
  harper_upper_ge_three_of_full harper_upper_full
    (fun _ _ hf _ _ _ hx hxX hq0 hq1 =>
      hf.integral_norm_normalisedSum_rpow_le_of_le hx hxX hq0 hq1)

end RMF
end HarperUnit128

/- Source: RMF.Probability.StrongChaosFirstMoment -/
section HarperUnit129
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

set_option maxHeartbeats 1000000 in

theorem exists_const_integral_restrictedChaosWindowShift_raise_le_rademacher_of_drop_wide :
    ∃ (D₀ _n₀ : ℕ) (a₀ C B c : ℝ), 4 ≤ D₀ ∧ 0 < C ∧ 20 ≤ B ∧ 0 < c ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ η a w : ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a → 1 ≤ w →
          harperWindowLevel c w ≤ Real.log (Real.log x) / 3 →
          8 * (⌈a / 4⌉₊ : ℝ) ≤ (harperBlockCount D₀ x : ℝ) →
            (∫ ω, restrictedChaosWindowShift
                (fun ω => squarefreeExtension fun p => Y p ω) x σ w
                (fun h => {ω | ∀ j, ⌈(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) / 4⌉₊ ≤ j →
                  j ≤ harperBlockCount (harperDwExp D₀ c w) x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset (harperDwExp D₀ c w) x) m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ h)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) - B * (j : ℝ))
                      (a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ) + (j : ℝ) + 2 * Real.log j)}) ω ∂ν)
              ≤ C * ((((harperDwExp D₀ c w - D₀ : ℕ) : ℝ) + 1)
                * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ)))) := by
  obtain ⟨D₁, n₀, x₀, a₀, A, B, Tsh, c, hD₁, hA, hB, hTsh, hcpos, H⟩ :=
    exists_setIntegral_restricted_normSq_le_rademacher_of_offset_of_drop_wide
  obtain ⟨CM, hCM, hMert⟩ := exists_const_inv_log_mul_integral_normSq_shift_le_rademacher
  obtain ⟨D₀, hD₀ge, hTexp⟩ := exists_le_two_mul_exp_sub_one Tsh (max D₁ 4)
  have hD₁D₀ : D₁ ≤ D₀ := le_trans (le_max_left _ _) hD₀ge
  have h4D₀ : 4 ≤ D₀ := le_trans (le_max_right _ _) hD₀ge
  refine ⟨D₀, n₀, a₀, A * Real.sqrt 2 * CM, B, c, h4D₀,
    by positivity, hB, hcpos, ?_⟩
  intro E₀ d _hE₀ hE₁
  obtain ⟨x₂, hx₂⟩ :=
    exists_harperThreshold_of_blockCount D₀ (24 * (D₀ + n₀ + 2 * d + 6))
  refine ⟨max (max x₀ (Real.exp 3)) x₂, ?_⟩
  intro Ω' _ Y ν hY x σ η a w hx hσ0 hη0 hηE hσx ha ha1 hw hcut hR
  obtain ⟨-, hD₀L, hcount24⟩ := hx₂ x (le_trans (le_max_right _ _) hx)
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  have hxm : max x₀ (Real.exp 3) ≤ x := le_trans (le_max_left _ _) hx
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hxm
  have hxe3 : Real.exp 3 ≤ x := le_trans (le_max_right _ _) hxm
  have hx2 : (2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hηd : 10 * η ≤ Real.exp d := by linarith
  have hσre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hD₀0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hn₀0 : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg _
  have hL0a : (0 : ℝ) ≤ Real.log (Real.log x) := le_trans (Nat.cast_nonneg _) hD₀L
  have hcountfl : harperBlockCount D₀ x ≤ ⌊Real.log (Real.log x)⌋₊ := Nat.sub_le _ _
  have hcountL : ((harperBlockCount D₀ x : ℕ) : ℝ) ≤ Real.log (Real.log x) := by
    have h3 : ((harperBlockCount D₀ x : ℕ) : ℝ)
        ≤ ((⌊Real.log (Real.log x)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcountfl
    linarith [Nat.floor_le hL0a]
  have hΛ24 : 24 * ((D₀ : ℝ) + (n₀ : ℝ) + 2 * (d : ℝ) + 6) ≤ Real.log (Real.log x) := by
    have h1 : ((24 * (D₀ + n₀ + 2 * d + 6) : ℕ) : ℝ)
        ≤ ((harperBlockCount D₀ x : ℕ) : ℝ) := by exact_mod_cast hcount24
    push_cast at h1
    linarith
  set r : ℕ := ⌈a / 4⌉₊ with hrdef
  have hr1 : 1 ≤ r := Nat.ceil_pos.2 (by linarith)
  have hr0 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hΛ : 4 * ((r : ℝ) + (D₀ : ℝ) + (n₀ : ℝ) + 2 * (d : ℝ) + 4) ≤ Real.log (Real.log x) := by
    have h4 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hM1, hML, -, -⟩ :=
    harperBlockCount_harperDt_bounds_of_drop (h := 1) (n₀ := n₀) (d := d) hr1 hΛ
    one_pos le_rfl (by rw [abs_one, div_one, Real.log_one]; linarith)
  have hMpos : (0 : ℝ) < (harperBlockCount D₀ x : ℝ) - r := by linarith
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r)) :=
    le_min zero_le_one (div_nonneg ha0 (Real.sqrt_nonneg _))
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hΛ' : 2 * ((D₀ : ℝ) + ((max (2 * (r + d)) (n₀ + (r + d)) : ℕ) : ℝ) + 2)
      ≤ Real.log (Real.log x) := by
    have hmax : ((max (2 * (r + d)) (n₀ + (r + d)) : ℕ) : ℝ)
        ≤ 2 * (r : ℝ) + 2 * (d : ℝ) + (n₀ : ℝ) := by
      have h1 : (max (2 * (r + d)) (n₀ + (r + d)) : ℕ) ≤ 2 * r + 2 * d + n₀ := by omega
      exact_mod_cast h1
    linarith
  have hw0 : (0 : ℝ) ≤ w := by linarith
  obtain ⟨hD₀le, hDlog, -, -⟩ :=
    harper_block_count_of_window_wide (D₀ := D₀) (d := r + d) (n₀ := n₀) hcut hΛ'
  set k : ℕ := harperDwExp D₀ c w - D₀ with hkdef
  have hDk : harperDwExp D₀ c w = D₀ + k := by have := le_harperDwExp D₀ c w; omega
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkR : (k : ℝ) ≤ Real.log (Real.log x) / 3 + 1 :=
    harperDwExp_sub_le_of_cut (D₀ := D₀) hcut
  have hak : (0 : ℝ) < (a + (k : ℝ)) / 4 := by linarith
  have hra1 : 1 ≤ ⌈(a + (k : ℝ)) / 4⌉₊ := Nat.ceil_pos.2 hak
  have hraub : ((⌈(a + (k : ℝ)) / 4⌉₊ : ℕ) : ℝ) ≤ (a + (k : ℝ)) / 4 + 1 :=
    (Nat.ceil_lt_add_one hak.le).le
  obtain ⟨hfit, -⟩ := harperBlockCount_raise_halving_of_drop_of_level (D₀ := D₀)
    (n₀ := n₀) (k := k) (d := d) (a := a) (x := x) ha1 hR hΛ24 hkR
  have hshift := min_one_div_sqrt_harperBlockCount_raise_le_of_drop_of_level
    (D₀ := D₀) (n₀ := n₀) (k := k) (d := d) (a := a) (x := x) ha1 hR hΛ24 hkR
  rw [← hDk] at hfit hshift
  have hrn : ⌈(a + (k : ℝ)) / 4⌉₊ ≤ harperBlockCount (harperDwExp D₀ c w) x - d := by omega
  have hn₀le' : n₀ ≤ harperBlockCount (harperDwExp D₀ c w) x - d - ⌈(a + (k : ℝ)) / 4⌉₊ := by omega
  set G : ℝ → Set Ω' := fun h => {ω | ∀ j,
    ⌈(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) / 4⌉₊ ≤ j →
    j ≤ harperBlockCount (harperDwExp D₀ c w) x - d →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset (harperDwExp D₀ c w) x) m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ h))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) - B * (j : ℝ))
        (a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ) + (j : ℝ) + 2 * Real.log j)} with hGdef
  have hGmeas : ∀ h, MeasurableSet (G h) := by
    intro h
    simp only [hGdef]
    exact measurableSet_freeStartBarrier (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLogAdd _).comp (hYm p)) _ _ _ _
  have hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ G q.2} := by
    simp only [hGdef]
    exact measurableSet_freeStartBarrierAdd_uncurry hYm σ (harperOffset (harperDwExp D₀ c w) x)
      ⌈(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) / 4⌉₊
      (harperBlockCount (harperDwExp D₀ c w) x - d)
      (fun j => -(a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ)) - B * (j : ℝ))
      (fun j => a + ((harperDwExp D₀ c w - D₀ : ℕ) : ℝ) + (j : ℝ) + 2 * Real.log j)
  rw [integral_restrictedChaosWindowShift_eq]
  set y : ℕ := ⌊x⌋₊ + 1 with hydef
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hQ0 : (0 : ℝ) ≤ ∫ ω, g 0 ω ∂ν := by
    simp only [hgdef]
    exact integral_nonneg fun ω => by positivity
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (G t) (g t) ω)
      (ν.prod (volume.restrict (Set.Ioc w (w + 1)))) :=
    integrable_uncurry_indicator_normSq_rademacher hY y (σ := σ) hσre G hGmeas hSmeas
      (T := Set.Ioc w (w + 1)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hIntOn : IntegrableOn (fun h => ∫ ω, Set.indicator (G h) (g h) ω ∂ν)
      (Set.Ioc w (w + 1)) := hInt.integral_prod_right
  rw [integral_integral_swap hInt]
  have hMert' : (Real.log x)⁻¹ * ∫ ω, g 0 ω ∂ν ≤ CM := hMert Ω' Y ν hY x σ hx2 hσ0
  have hM' : (0 : ℝ) ≤ ((k : ℝ) + 1)
      * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r)) := by positivity
  have hjoin : (∫ h in Set.Ioc w (w + 1), ∫ ω, Set.indicator (G h) (g h) ω ∂ν)
      ≤ A * Real.sqrt 2 * (((k : ℝ) + 1)
        * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))) * ∫ ω, g 0 ω ∂ν := by
    have hc0 : (0 : ℝ) ≤ A * Real.sqrt 2 * (((k : ℝ) + 1)
        * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))) * ∫ ω, g 0 ω ∂ν :=
      mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.sqrt_nonneg 2)) hM') hQ0
    have hper : ∀ h ∈ Set.Ioc w (w + 1), (∫ ω, Set.indicator (G h) (g h) ω ∂ν)
        ≤ A * Real.sqrt 2 * (((k : ℝ) + 1)
          * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))) * ∫ ω, g 0 ω ∂ν := by
      intro h hh
      obtain ⟨hhw, hh1⟩ := hh
      have hh0 : (0 : ℝ) < h := by linarith
      have him : (shiftLine σ h).im = h := by simp [shiftLine]
      have hτsq : (2 * (shiftLine σ h).im) ^ 2
          ≤ Real.exp (c / 2 * Real.exp (harperOffset (harperDwExp D₀ c w) x / 10)) := by
        rw [him]
        exact sq_two_mul_le_exp_harperOffset_harperDwExp (by omega) hcpos hw0 hh0 hh1 x
      have hTsh' : Tsh ≤ 2 * (shiftLine σ h).im
          * Real.exp (harperOffset (harperDwExp D₀ c w) x) := by
        rw [him]
        exact le_trans hTexp
          (two_mul_exp_le_mul_exp_harperOffset_harperDwExp (D₀ := D₀) hw hhw x)
      have hchain := H Ω' Y ν hY x σ (a + (k : ℝ)) η (harperDwExp D₀ c w)
        ⌈(a + (k : ℝ)) / 4⌉₊ d (shiftLine σ h) (fun j => 2 * Real.log j) hxx₀
        (le_trans hD₁D₀ hD₀le) hDlog (re_shiftLine σ h)
        (by rw [re_shiftLine]; linarith) hσx hηd (by rw [him]; linarith) hτsq
        hTsh' (by linarith) (by linarith) hra1 hrn hraub hn₀le'
        (fun j hj _ => by
          have h0 : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj)
          rw [abs_of_nonneg (by linarith)]
          linarith)
      have hheight : (∫ ω, ‖randomEulerProduct
          (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ h) ω‖ ^ 2 ∂ν)
          = ∫ ω, g 0 ω ∂ν := by
        simp only [hgdef]
        exact hf'.integral_normSq_shiftLine_eq y (σ := σ) h 0
      rw [integral_indicator (hGmeas h)]
      calc (∫ ω in G h, g h ω ∂ν)
          ≤ A * min 1 ((a + (k : ℝ)) / Real.sqrt
              (((harperBlockCount (harperDwExp D₀ c w) x - d : ℕ) : ℝ)
                - ((⌈(a + (k : ℝ)) / 4⌉₊ : ℕ) : ℝ)))
              * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ h) ω‖ ^ 2 ∂ν := hchain
        _ = A * min 1 ((a + (k : ℝ)) / Real.sqrt
              (((harperBlockCount (harperDwExp D₀ c w) x - d : ℕ) : ℝ)
                - ((⌈(a + (k : ℝ)) / 4⌉₊ : ℕ) : ℝ)))
              * ∫ ω, g 0 ω ∂ν := by rw [hheight]
        _ ≤ A * (((k : ℝ) + 1) * (Real.sqrt 2
              * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))))
              * ∫ ω, g 0 ω ∂ν :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hA.le) hQ0
        _ = A * Real.sqrt 2 * (((k : ℝ) + 1)
              * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))) * ∫ ω, g 0 ω ∂ν := by
            ring
    have hconst : IntegrableOn (fun _ : ℝ => A * Real.sqrt 2 * (((k : ℝ) + 1)
        * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - r))) * ∫ ω, g 0 ω ∂ν)
        (Set.Ioc w (w + 1)) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hIntOn hconst measurableSet_Ioc hper
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
      show w + 1 - w = (1 : ℝ) by ring, one_mul] at hmono
  exact mul_le_mul_of_join_of_norm (inv_nonneg.2 hlogx0.le) (by positivity) hM' hjoin hMert'

end RMF
end HarperUnit129
