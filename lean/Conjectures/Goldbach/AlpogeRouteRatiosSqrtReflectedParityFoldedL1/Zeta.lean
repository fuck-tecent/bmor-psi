import Mathlib

/- Adapted from AlpogeRouteRatiosSqrtReflectedParityAnalyticAux in the Goldbach proof library, revision d2fef81aa. -/

namespace FoldedZeta
open Complex Filter Topology Finset Set MeasureTheory Asymptotics
/-! ### Section 1: Elementary real integrals on ℝ -/

private lemma integrable_inv_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : ℝ => (δ ^ 2 + y ^ 2)⁻¹) := by
  have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun y : ℝ => (1 + (δ⁻¹ * y) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hδ.ne')
  have h3 : Integrable (fun y : ℝ => δ ^ (-2 : ℤ) * (1 + (δ⁻¹ * y) ^ 2)⁻¹) :=
    h2.const_mul (δ ^ (-2 : ℤ))
  refine h3.congr (.of_forall fun y => ?_)
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp [hδ0]

private lemma integral_inv_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    (∫ y : ℝ, (δ ^ 2 + y ^ 2)⁻¹) = Real.pi / δ := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hEq : (fun y : ℝ => (δ ^ 2 + y ^ 2)⁻¹) =
      fun y : ℝ => (δ ^ 2)⁻¹ * (1 + (δ⁻¹ * y) ^ 2)⁻¹ := by
    ext y
    field_simp [hδ0]
  rw [hEq, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) (δ⁻¹)
  rw [hcomp, inv_inv, abs_of_pos hδ, smul_eq_mul, integral_univ_inv_one_add_sq]
  field_simp [hδ0]

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f) (heven : ∀ y, f (-y) = f y) :
    (∫ y : ℝ, f y) = 2 * ∫ y in Ioi (0 : ℝ), f y := by
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hsplit
  have hneg : (∫ y in Iio (0 : ℝ), f y) = ∫ y in Ioi (0 : ℝ), f y := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left (fun y => (Iio (0 : ℝ)).indicator f y) (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp]
    congr 1
    ext y
    by_cases hy : 0 < y
    · have hy1 : y ∈ Ioi (0 : ℝ) := hy
      have hy2 : -y ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2, heven]
    · have hy1 : y ∉ Ioi (0 : ℝ) := hy
      have hy2 : -y ∉ Iio (0 : ℝ) := by simp [Set.mem_Iio]; linarith
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  linarith

private lemma tendsto_pow_mul_exp_neg_mul_atTop {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-θ * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ => θ * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hθ tendsto_id
  have h3 : Tendsto (fun x : ℝ => (θ ^ k)⁻¹ * ((θ * x) ^ k * Real.exp (-(θ * x)))) atTop (𝓝 0) := by
    simpa using (h1.comp h2).const_mul (θ ^ k)⁻¹
  refine h3.congr fun x => ?_
  have hθ0 : θ ^ k ≠ 0 := pow_ne_zero k hθ.ne'
  rw [mul_pow, neg_mul]
  field_simp [hθ0]

private lemma integrableOn_Ioi_pow_mul_exp_neg {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * x ^ k) (Ioi (0 : ℝ)) := by
  let a : ℝ := θ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hbase : IntegrableOn (fun x : ℝ => ((k.factorial : ℝ) / a ^ k) * Real.exp (-a * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) (0 : ℝ)).const_mul _
  have hcont : Continuous (fun x : ℝ => Real.exp (-θ * x) * x ^ k) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow k)
  refine hbase.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := hx.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx0 k))]
  have hpow : (a * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * x) :=
    Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx0) k
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hak : (0 : ℝ) < a ^ k := pow_pos ha k
  have hxk : x ^ k ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (a * x) := by
    have h1 : a ^ k * x ^ k ≤ (k.factorial : ℝ) * Real.exp (a * x) := by
      have h2 := (div_le_iff₀ hfact).mp hpow
      rw [mul_pow] at h2
      linarith
    have h3 : x ^ k ≤ ((k.factorial : ℝ) * Real.exp (a * x)) / a ^ k :=
      (le_div_iff₀ hak).mpr (by linarith)
    simpa [div_mul_eq_mul_div] using h3
  calc
    Real.exp (-θ * x) * x ^ k
        ≤ Real.exp (-θ * x) * (((k.factorial : ℝ) / a ^ k) * Real.exp (a * x)) :=
          mul_le_mul_of_nonneg_left hxk (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / a ^ k) * (Real.exp (-θ * x) * Real.exp (a * x)) := by ring
    _ = ((k.factorial : ℝ) / a ^ k) * Real.exp (-a * x) := by
          rw [← Real.exp_add]
          congr 2
          dsimp [a]
          ring

private lemma integrable_exp_neg_abs_mul_pow {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun y : ℝ => Real.exp (-θ * |y|) * |y| ^ k) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-θ * |y|) * |y| ^ k) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg hθ k).congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos hy]
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-θ * |y|) * |y| ^ k) (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp : Integrable (fun y : ℝ => (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Real.exp (-θ * |t|) * |t| ^ k) (-y)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hpos |>.comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun y => ?_)
    by_cases hy : y < 0
    · have hy1 : y ∈ Iio (0 : ℝ) := hy
      have hy2 : -y ∈ Ioi (0 : ℝ) := neg_pos.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
    · have hy1 : y ∉ Iio (0 : ℝ) := hy
      have hy2 : -y ∉ Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  simpa [compl_Ioi] using hpos.union hneg

private lemma integral_Ioi_exp_neg_mul {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x)) = 1 / θ := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  let F : ℝ → ℝ := fun x => -(1 / θ) * Real.exp (-θ * x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-θ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -θ * t) (-θ) x := by
      simpa using (hasDerivAt_id x).const_mul (-θ)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * x) * (-θ)) x :=
      h1.exp
    convert h2.const_mul (-(1 / θ)) using 1
    field_simp [hθ0]
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_pow_mul_exp_neg_mul_atTop hθ 0).const_mul (-(1 / θ))
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-θ * x)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_Ioi_pow_mul_exp_neg hθ 0
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hres
  exact hres

private lemma integral_Ioi_exp_neg_mul_id {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * x) = 1 / θ ^ 2 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  let F : ℝ → ℝ := fun x => -(x / θ + 1 / θ ^ 2) * Real.exp (-θ * x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-θ * x) * x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(t / θ + 1 / θ ^ 2)) (-(1 / θ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t / θ) (1 / θ) x := (hasDerivAt_id x).div_const θ
      exact (h1.add_const (1 / θ ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * x) * (-θ)) x :=
      (by simpa using (hasDerivAt_id x).const_mul (-θ) : HasDerivAt (fun t => -θ * t) (-θ) x).exp
    convert hlin.mul hexp using 1
    field_simp [hθ0]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_mul_atTop hθ 1).const_mul (-(1 / θ))
    have h0 := (tendsto_pow_mul_exp_neg_mul_atTop hθ 0).const_mul (-(1 / θ ^ 2))
    have hsum := h1.add h0
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun x => ?_
    dsimp [F]
    ring
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * x) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_Ioi_pow_mul_exp_neg hθ 1
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hres
  exact hres

private lemma integral_Ioi_exp_neg_mul_sq {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * x ^ 2) = 2 / θ ^ 3 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  let F : ℝ → ℝ := fun x => -(x ^ 2 / θ + 2 * x / θ ^ 2 + 2 / θ ^ 3) * Real.exp (-θ * x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-θ * x) * x ^ 2) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2 / θ + 2 * t / θ ^ 2 + 2 / θ ^ 3))
        (-(2 * x / θ + 2 / θ ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / θ) (2 * x / θ) x := by
        simpa using ((hasDerivAt_pow 2 x).div_const θ)
      have hlin : HasDerivAt (fun t : ℝ => 2 * t / θ ^ 2) (2 / θ ^ 2) x := by
        simpa using (((hasDerivAt_id x).const_mul 2).div_const (θ ^ 2))
      exact ((hsq.add hlin).add_const (2 / θ ^ 3)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * x) * (-θ)) x :=
      (by simpa using (hasDerivAt_id x).const_mul (-θ) : HasDerivAt (fun t => -θ * t) (-θ) x).exp
    convert hpoly.mul hexp using 1
    field_simp [hθ0]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg_mul_atTop hθ 2).const_mul (-(1 / θ))
    have h1 := (tendsto_pow_mul_exp_neg_mul_atTop hθ 1).const_mul (-(2 / θ ^ 2))
    have h0 := (tendsto_pow_mul_exp_neg_mul_atTop hθ 0).const_mul (-(2 / θ ^ 3))
    have hsum := (h2.add h1).add h0
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun x => ?_
    dsimp [F]
    ring
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * x ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_pow_mul_exp_neg hθ 2
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    zero_add, Real.exp_zero, mul_one, zero_sub, neg_neg] at hres
  exact hres

private lemma integral_exp_neg_abs {θ : ℝ} (hθ : 0 < θ) :
    (∫ y : ℝ, Real.exp (-θ * |y|)) = 2 / θ := by
  have hint : Integrable (fun y : ℝ => Real.exp (-θ * |y|)) := by
    simpa using integrable_exp_neg_abs_mul_pow hθ 0
  rw [integral_even_eq_two_mul_Ioi hint (fun y => by simp)]
  have hcongr : (∫ y in Ioi (0 : ℝ), Real.exp (-θ * |y|)) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos hy])
  rw [hcongr, integral_Ioi_exp_neg_mul hθ]
  ring

private lemma integral_exp_neg_abs_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    (∫ y : ℝ, Real.exp (-θ * |y|) * |y|) = 2 / θ ^ 2 := by
  have hint : Integrable (fun y : ℝ => Real.exp (-θ * |y|) * |y|) := by
    simpa using integrable_exp_neg_abs_mul_pow hθ 1
  rw [integral_even_eq_two_mul_Ioi hint (fun y => by simp)]
  have hcongr : (∫ y in Ioi (0 : ℝ), Real.exp (-θ * |y|) * |y|) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) * y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos hy])
  rw [hcongr, integral_Ioi_exp_neg_mul_id hθ]
  ring

private lemma integral_exp_neg_abs_mul_abs_sq {θ : ℝ} (hθ : 0 < θ) :
    (∫ y : ℝ, Real.exp (-θ * |y|) * |y| ^ 2) = 4 / θ ^ 3 := by
  have hint : Integrable (fun y : ℝ => Real.exp (-θ * |y|) * |y| ^ 2) :=
    integrable_exp_neg_abs_mul_pow hθ 2
  rw [integral_even_eq_two_mul_Ioi hint (fun y => by simp)]
  have hcongr : (∫ y in Ioi (0 : ℝ), Real.exp (-θ * |y|) * |y| ^ 2) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) * y ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos hy])
  rw [hcongr, integral_Ioi_exp_neg_mul_sq hθ]
  ring

/-! ### Section 2: Periodic Bernoulli kernels and Euler-Maclaurin Level 1 -/

private noncomputable def B1 (t : ℝ) : ℝ := Int.fract t - 1 / 2

private noncomputable def B2 (t : ℝ) : ℝ := (Int.fract t ^ 2 - Int.fract t) / 2

private lemma measurable_B1 : Measurable B1 :=
  measurable_fract.sub measurable_const

private lemma measurable_B2 : Measurable B2 :=
  ((measurable_fract.pow_const 2).sub measurable_fract).div_const 2

private lemma abs_B1_le (t : ℝ) : |B1 t| ≤ 1 / 2 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  rw [B1, abs_le]
  constructor <;> linarith

private lemma abs_B2_le (t : ℝ) : |B2 t| ≤ 1 / 8 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  rw [B2, abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

private lemma natFloor_cast_eq_sub_fract {t : ℝ} (ht : 0 ≤ t) :
    (⌊t⌋₊ : ℝ) = t - Int.fract t := by
  have hfl : ⌊t⌋ = (⌊t⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le ht, by exact_mod_cast Nat.lt_floor_add_one t⟩
  rw [Int.fract, hfl]
  push_cast
  ring

private lemma fract_eq_sub_nat {n : ℕ} {t : ℝ} (ht1 : (n : ℝ) ≤ t) (ht2 : t < (n : ℝ) + 1) :
    Int.fract t = t - (n : ℝ) := by
  have hfl : ⌊t⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast ht1, by exact_mod_cast ht2⟩
  rw [Int.fract, hfl]
  push_cast
  rfl

private noncomputable def tailB1 (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))

private noncomputable def tailB2 (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2))

private lemma integrableOn_tailB1 {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  have hp : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp zero_lt_one).const_mul (1 / 2 : ℝ)
  have hm := (integrableOn_Ioi_cpow_of_lt hp zero_lt_one).aestronglyMeasurable
  refine hi.mono ((Complex.continuous_ofReal.measurable.comp measurable_B1).aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_B1_le t) (norm_nonneg _)

private lemma integrableOn_tailB2 {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) (Ioi (1 : ℝ)) := by
  have hp : (-(s + 2)).re < -1 := by simp only [neg_re, add_re, re_ofNat]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp zero_lt_one).const_mul (1 / 8 : ℝ)
  have hm := (integrableOn_Ioi_cpow_of_lt hp zero_lt_one).aestronglyMeasurable
  refine hi.mono ((Complex.continuous_ofReal.measurable.comp measurable_B2).aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_B2_le t) (norm_nonneg _)

private lemma norm_tailB1_le {s : ℂ} (hs : 0 < s.re) :
    ‖tailB1 s‖ ≤ 1 / (2 * s.re) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul (1 / 2 : ℝ)
  calc
    ‖tailB1 s‖ ≤ ∫ t in Ioi (1 : ℝ), (1 / 2 : ℝ) * t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      have he : (-(s + 1)).re = -s.re - 1 := by simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (abs_B1_le t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = 1 / (2 * s.re) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one]
      simp only [Real.one_rpow]
      have hs0 : s.re ≠ 0 := hs.ne'
      field_simp [hs0]
      ring

private lemma norm_tailB2_le {s : ℂ} (hs : 0 < s.re) :
    ‖tailB2 s‖ ≤ 1 / (8 * (s.re + 1)) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) zero_lt_one).const_mul (1 / 8 : ℝ)
  calc
    ‖tailB2 s‖ ≤ ∫ t in Ioi (1 : ℝ), (1 / 8 : ℝ) * t ^ (-s.re - 2) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      have he : (-(s + 2)).re = -s.re - 2 := by simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (abs_B2_le t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = 1 / (8 * (s.re + 1)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) zero_lt_one]
      simp only [Real.one_rpow]
      have hden : -s.re - 2 + 1 = -(s.re + 1) := by ring
      have hs1 : s.re + 1 ≠ 0 := by linarith
      rw [hden]
      field_simp [hs1]

private lemma tailB1_eq_mellin (s : ℂ) :
    tailB1 s = mellin ((Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioi (1 : ℝ) :=
    Set.inter_eq_left.mpr (fun _ ht => Set.mem_Ioi.mpr (zero_lt_one.trans ht))
  rw [he]
  unfold tailB1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

private lemma tailB1_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ tailB1 s := by
  let B : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))
  have hm : Measurable B :=
    (Complex.continuous_ofReal.measurable.comp measurable_B1).indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ (1 / 2 : ℝ) := by
    intro t
    by_cases ht : 1 < t
    · simpa [B, ht, Complex.norm_real] using abs_B1_le t
    · simp [B, ht]
  have hloc : LocallyIntegrableOn B (Ioi (0 : ℝ)) :=
    ((locallyIntegrable_const (1 / 2 : ℝ)).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self (1 / 2 : ℝ))))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    simp [B, not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re - 1 < (-s).re)
  have he : tailB1 = fun z => mellin B (-z) := funext tailB1_eq_mellin
  rw [he]
  exact hd.comp s differentiableAt_id.neg

private lemma riemannZeta_eq_em1_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall fun n => ?_⟩
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hiB1 := integrableOn_tailB1 hs0
  have hiS := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have hiS1 := integrableOn_Ioi_cpow_of_lt
    (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one
  have hpw : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1)) - (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have hsum : (∑ _k ∈ Icc 1 ⌊t⌋₊, (1 : ℂ)) = (⌊t⌋₊ : ℂ) := by
      simp [Nat.card_Icc]
    have hfl : (⌊t⌋₊ : ℂ) = (t : ℂ) - (1 / 2 : ℂ) - (B1 t : ℂ) := by
      have hr : (⌊t⌋₊ : ℝ) = t - 1 / 2 - B1 t := by
        rw [natFloor_cast_eq_sub_fract (zero_lt_one.trans ht).le, B1]
        ring
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
      simpa using hc
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    rw [hsum, hfl, sub_mul, sub_mul, hpow]
  have hiS1' : IntegrableOn (fun t : ℝ => (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS1.const_mul (1 / 2 : ℂ)
  have hi12 : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS.sub hiS1'
  have hint : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
      (1 / 2 : ℂ) * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) - tailB1 s := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpw,
      integral_sub hi12 hiB1,
      integral_sub hiS hiS1', integral_const_mul]
    rfl
  have hv1 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s + 1 = -(s - 1) := by ring
    rw [he, neg_div_neg_eq]
  have hv2 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -(s + 1) + 1 = -s := by ring
    rw [he, neg_div_neg_eq]
  have hsne0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have hsne1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [Pi.one_apply]
  rw [hint, hv1, hv2]
  field_simp [hsne0, hsne1]
  ring

private lemma riemannZeta_eq_em1 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  let G : ℂ → ℂ := fun z => 1 + (z - 1) * (1 / 2 - z * tailB1 z)
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd ?_
      (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    have hd : DifferentiableAt ℂ G z :=
      (differentiableAt_const (1 : ℂ)).add
        ((differentiableAt_id.sub_const 1).mul
          ((differentiableAt_const (1 / 2 : ℂ)).sub
            (differentiableAt_id.mul (tailB1_differentiableAt hz))))
    exact hd.differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      riemannZeta_eq_em1_of_one_lt_re hz]
    dsimp [G]
    field_simp [hz1']
    ring
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) he hs
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at heq
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hn
  dsimp [G] at heq
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hn]
  linear_combination heq

/-! ### Section 3: Integration by parts (Euler-Maclaurin Level 2) -/

private lemma intervalIntegral_B1_eq_B2_unit {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
    (s + 1) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
  let a : ℝ := (n : ℝ)
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hn
  let p1 : ℝ → ℝ := fun t => t - a - 1 / 2
  let p2 : ℝ → ℝ := fun t => ((t - a) ^ 2 - (t - a)) / 2
  let g : ℝ → ℂ := fun t => (p2 t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let g' : ℝ → ℂ := fun t =>
    (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) +
      (p2 t : ℂ) * (-(s + 1) * (t : ℂ) ^ (-(s + 2)))
  have hs1 : -(s + 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (ha1.trans ht.1)
    have hp2_real : HasDerivAt p2 (p1 t) t := by
      have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (t - a) ^ (2 - 1) * 1) t :=
        h1.pow 2
      convert (h2.sub h1).div_const 2 using 1
      dsimp [p1]
      ring
    have hp2 : HasDerivAt (fun x : ℝ => (p2 x : ℂ)) (p1 t : ℂ) t :=
      hp2_real.ofReal_comp
    have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (t : ℂ) ^ (-(s + 2))) t := by
      have hraw := hasDerivAt_ofReal_cpow_const htpos.ne' hs1
      have he : -(s + 1) - 1 = -(s + 2) := by ring
      rw [he] at hraw
      exact hraw
    exact hp2.mul hpow
  have hcont_pow1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (ha1.trans ht.1)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr htpos.ne')).continuousWithinAt
  have hcont_pow2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 2))) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (ha1.trans ht.1)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr htpos.ne')).continuousWithinAt
  have hcont_p1 : Continuous (fun t : ℝ => (p1 t : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub continuous_const)
  have hcont_p2 : Continuous (fun t : ℝ => (p2 t : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((((continuous_id.sub continuous_const).pow 2).sub
        (continuous_id.sub continuous_const)).div_const 2)
  have hint1 : IntervalIntegrable (fun t : ℝ => (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) volume a b :=
    (hcont_p1.continuousOn.mul hcont_pow1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => (p2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) volume a b :=
    (hcont_p2.continuousOn.mul hcont_pow2).intervalIntegrable
  have hintg' : IntervalIntegrable g' volume a b := by
    have h2' : IntervalIntegrable
        (fun t : ℝ => (p2 t : ℂ) * (-(s + 1) * (t : ℂ) ^ (-(s + 2)))) volume a b := by
      have he : (fun t : ℝ => (p2 t : ℂ) * (-(s + 1) * (t : ℂ) ^ (-(s + 2)))) =
          fun t : ℝ => (-(s + 1)) * ((p2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) := by
        ext t; ring
      rw [he]
      exact hint2.const_mul (-(s + 1))
    exact hint1.add h2'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintg'
  have hga : g a = 0 := by simp [g, p2]
  have hgb : g b = 0 := by
    have hp2b : p2 b = 0 := by dsimp [p2, a, b]; push_cast; ring
    simp [g, hp2b]
  rw [hgb, hga, sub_self] at hftc
  have hsplit : (∫ t in a..b, g' t) =
      (∫ t in a..b, (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (-(s + 1)) * (∫ t in a..b, (p2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) := by
    have h2' : ∀ t : ℝ, (p2 t : ℂ) * (-(s + 1) * (t : ℂ) ^ (-(s + 2))) =
        (-(s + 1)) * ((p2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) := fun t => by ring
    change (∫ t in a..b, (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) +
      (p2 t : ℂ) * (-(s + 1) * (t : ℂ) ^ (-(s + 2)))) = _
    simp_rw [h2']
    rw [intervalIntegral.integral_add hint1 (hint2.const_mul (-(s + 1))),
      intervalIntegral.integral_const_mul]
  have hp_eq : (∫ t in a..b, (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (s + 1) * ∫ t in a..b, (p2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
    linear_combination hftc - hsplit
  have hB1_eq : (∫ t in a..b, (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t in a..b, (p1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hfr : Int.fract t = t - a := fract_eq_sub_nat ht.1.le (by dsimp [a, b] at ht ⊢; push_cast at ht; exact ht.2)
    simp [B1, p1, hfr]
  have hB2_eq : (∫ t in a..b, (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) =
      ∫ t in a..b, (p2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hfr : Int.fract t = t - a := fract_eq_sub_nat ht.1.le (by dsimp [a, b] at ht ⊢; push_cast at ht; exact ht.2)
    simp [B2, p2, hfr]
  rw [hB1_eq, hB2_eq]
  exact hp_eq

private lemma tailB1_eq_mul_tailB2 {s : ℂ} (hs : 0 < s.re) :
    tailB1 s = (s + 1) * tailB2 s := by
  have hi1 := integrableOn_tailB1 hs
  have hi2 := integrableOn_tailB2 hs
  have hpart : ∀ N : ℕ,
      (∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (s + 1) * ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
    intro N
    let f : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)
    have hsum1 : (∑ k ∈ Finset.range N,
        ∫ t in f k..f (k + 1), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in f 0..f N, (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro k _
      have hle : f k ≤ f (k + 1) := by dsimp [f]; push_cast; linarith
      have hsub : Ioc (f k) (f (k + 1)) ⊆ Ioi (1 : ℝ) := by
        intro t ht
        have h1 : (1 : ℝ) ≤ f k := by dsimp [f]; exact_mod_cast Nat.succ_pos k
        exact lt_of_le_of_lt h1 ht.1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hi1.mono_set hsub)
    have hsum2 : (∑ k ∈ Finset.range N,
        ∫ t in f k..f (k + 1), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2))) =
        ∫ t in f 0..f N, (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro k _
      have hle : f k ≤ f (k + 1) := by dsimp [f]; push_cast; linarith
      have hsub : Ioc (f k) (f (k + 1)) ⊆ Ioi (1 : ℝ) := by
        intro t ht
        have h1 : (1 : ℝ) ≤ f k := by dsimp [f]; exact_mod_cast Nat.succ_pos k
        exact lt_of_le_of_lt h1 ht.1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hi2.mono_set hsub)
    have hterm : ∀ k ∈ Finset.range N,
        (∫ t in f k..f (k + 1), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        (s + 1) * ∫ t in f k..f (k + 1), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
      intro k _
      exact intervalIntegral_B1_eq_B2_unit (Nat.succ_pos k) hs
    have hf0 : f 0 = (1 : ℝ) := by simp [f]
    have hfN : f N = ((N + 1 : ℕ) : ℝ) := rfl
    rw [← hf0, ← hfN, ← hsum1, ← hsum2, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hNat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht1 : Tendsto (fun N : ℕ =>
      ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (tailB1 s)) :=
    (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hi1 tendsto_id).comp hNat
  have ht2 : Tendsto (fun N : ℕ =>
      (s + 1) * ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)))
      atTop (𝓝 ((s + 1) * tailB2 s)) :=
    ((intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hi2 tendsto_id).comp hNat).const_mul (s + 1)
  have ht1' : Tendsto (fun N : ℕ =>
      (s + 1) * ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (B2 t : ℂ) * (t : ℂ) ^ (-(s + 2)))
      atTop (𝓝 (tailB1 s)) :=
    ht1.congr hpart
  exact tendsto_nhds_unique ht1' ht2

private lemma riemannZeta_eq_em2 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * (s + 1) * tailB2 s := by
  rw [riemannZeta_eq_em1 hs hs1, tailB1_eq_mul_tailB2 hs]
  ring

/-! ### Section 4: Pointwise bounds on ζ(1 + z), ζ(z)/z, and their product -/

private lemma norm_one_add_z_le (δ y : ℝ) (hδ : 0 < δ) :
    ‖(1 : ℂ) + ((δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (1 + δ) + |y| := by
  have he : (1 : ℂ) + ((δ : ℂ) + (y : ℂ) * Complex.I) = ((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring
  rw [he]
  calc
    ‖((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |1 + δ| + |y| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 + δ) + |y| := by rw [abs_of_pos (by linarith)]

private lemma norm_riemannZeta_one_add_le {δ y : ℝ} (hδ : 0 < δ) :
    let z : ℂ := (δ : ℂ) + (y : ℂ) * Complex.I
    ‖riemannZeta (1 + z)‖ ≤ 1 / ‖z‖ + 1 + |y| / 2 := by
  intro z
  have hzre : (1 + z).re = 1 + δ := by simp [z]
  have hs : 0 < (1 + z).re := by linarith
  have hs1 : 1 + z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [z] at this
    linarith
  rw [riemannZeta_eq_em1 hs hs1, add_sub_cancel_left]
  have htail := norm_tailB1_le hs
  rw [hzre] at htail
  have h1z := norm_one_add_z_le δ y hδ
  have hmul : ‖(1 + z) * tailB1 (1 + z)‖ ≤ 1 / 2 + |y| / 2 := by
    rw [norm_mul]
    have hpos : (0 : ℝ) < 1 + δ := by linarith
    calc
      ‖1 + z‖ * ‖tailB1 (1 + z)‖ ≤ ((1 + δ) + |y|) * (1 / (2 * (1 + δ))) :=
        mul_le_mul h1z htail (norm_nonneg _) (by positivity)
      _ = 1 / 2 + |y| / (2 * (1 + δ)) := by field_simp [hpos.ne']
      _ ≤ 1 / 2 + |y| / 2 := by
        gcongr
        linarith
  calc
    ‖1 / z + 1 / 2 - (1 + z) * tailB1 (1 + z)‖
        ≤ ‖1 / z + 1 / 2‖ + ‖(1 + z) * tailB1 (1 + z)‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) / z‖ + ‖(1 / 2 : ℂ)‖) + (1 / 2 + |y| / 2) := add_le_add (norm_add_le _ _) hmul
    _ = 1 / ‖z‖ + 1 + |y| / 2 := by
        have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        rw [norm_div, norm_one, hhalf]
        ring

private lemma norm_riemannZeta_div_le {δ y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let z : ℂ := (δ : ℂ) + (y : ℂ) * Complex.I
    ‖riemannZeta z / z‖ ≤ 1 / (2 * ‖z‖) + 3 / 2 + |y| / 8 := by
  intro z
  have hzre : z.re = δ := by simp [z]
  have hs : 0 < z.re := by linarith
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hz1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [z] at this
    linarith
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hformula : riemannZeta z / z = 1 / (z - 1) - 1 / (2 * z) - (z + 1) * tailB2 z := by
    rw [riemannZeta_eq_em2 hs hz1]
    field_simp [hz0, hz1']
    ring
  rw [hformula]
  have hzm1 : (7 / 8 : ℝ) ≤ ‖z - 1‖ := by
    have hre : (z - 1).re = δ - 1 := by simp [z]
    have habs : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    rw [hre, abs_of_neg (by linarith)] at habs
    linarith
  have hinv1 : ‖(1 : ℂ) / (z - 1)‖ ≤ 8 / 7 := by
    rw [norm_div, norm_one]
    have : 1 / ‖z - 1‖ ≤ 1 / (7 / 8 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hzm1
    linarith
  have hinv2 : ‖(1 : ℂ) / (2 * z)‖ = 1 / (2 * ‖z‖) := by
    rw [norm_div, norm_one, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [h2]
  have htail := norm_tailB2_le hs
  rw [hzre] at htail
  have hz1norm : ‖z + 1‖ ≤ (1 + δ) + |y| := by
    rw [add_comm]
    exact norm_one_add_z_le δ y hδ
  have hmul : ‖(z + 1) * tailB2 z‖ ≤ 1 / 8 + |y| / 8 := by
    rw [norm_mul]
    have hpos : (0 : ℝ) < 1 + δ := by linarith
    calc
      ‖z + 1‖ * ‖tailB2 z‖ ≤ ((1 + δ) + |y|) * (1 / (8 * (δ + 1))) :=
        mul_le_mul hz1norm htail (norm_nonneg _) (by positivity)
      _ = 1 / 8 + |y| / (8 * (1 + δ)) := by field_simp [hpos.ne']; ring
      _ ≤ 1 / 8 + |y| / 8 := by
        gcongr
        linarith
  calc
    ‖1 / (z - 1) - 1 / (2 * z) - (z + 1) * tailB2 z‖
        ≤ ‖1 / (z - 1) - 1 / (2 * z)‖ + ‖(z + 1) * tailB2 z‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) / (z - 1)‖ + ‖(1 : ℂ) / (2 * z)‖) + (1 / 8 + |y| / 8) := by
        exact add_le_add (norm_sub_le _ _) hmul
    _ ≤ (8 / 7 + 1 / (2 * ‖z‖)) + (1 / 8 + |y| / 8) := by
        rw [hinv2]
        linarith
    _ ≤ 1 / (2 * ‖z‖) + 3 / 2 + |y| / 8 := by linarith

private lemma norm_zeta_pair_le {δ y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let z : ℂ := (δ : ℂ) + (y : ℂ) * Complex.I
    ‖riemannZeta z * riemannZeta (1 + z) / z‖ ≤
      2 * (δ ^ 2 + y ^ 2)⁻¹ + 8 + 16 * |y| + 8 * |y| ^ 2 := by
  intro z
  have h1 := norm_riemannZeta_div_le hδ hδ1 (y := y)
  have h2 := norm_riemannZeta_one_add_le hδ (y := y)
  dsimp only at h1 h2
  have hsplit : ‖riemannZeta z * riemannZeta (1 + z) / z‖ =
      ‖riemannZeta z / z‖ * ‖riemannZeta (1 + z)‖ := by
    rw [mul_div_right_comm, norm_mul]
  rw [hsplit]
  set r : ℝ := ‖z‖
  set u : ℝ := |y|
  have hrpos : 0 < r := by
    have : δ ≤ r := by
      have := Complex.abs_re_le_norm z
      simpa [z, abs_of_pos hδ] using this
    linarith
  have hu0 : 0 ≤ u := abs_nonneg y
  have hur : u ≤ r := by
    have := Complex.abs_im_le_norm z
    simpa [z, u, r] using this
  have hrsq : r ^ 2 = δ ^ 2 + y ^ 2 := by
    dsimp [r]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]
    ring
  have hprod : ‖riemannZeta z / z‖ * ‖riemannZeta (1 + z)‖ ≤
      (1 / (2 * r) + 3 / 2 + u / 8) * (1 / r + 1 + u / 2) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  rw [← hrsq, ← div_eq_mul_inv]
  have h16r2 : (0 : ℝ) < 16 * r ^ 2 := by positivity
  suffices hmul :
      (16 * r ^ 2) * ((1 / (2 * r) + 3 / 2 + u / 8) * (1 / r + 1 + u / 2)) ≤
      (16 * r ^ 2) * (2 / r ^ 2 + 8 + 16 * u + 8 * u ^ 2) by
    exact le_of_mul_le_mul_left hmul h16r2
  have hr0 : r ≠ 0 := hrpos.ne'
  have hL : (16 * r ^ 2) * ((1 / (2 * r) + 3 / 2 + u / 8) * (1 / r + 1 + u / 2)) =
      8 + 32 * r + 24 * r ^ 2 + 6 * r * u + 14 * r ^ 2 * u + r ^ 2 * u ^ 2 := by
    field_simp [hr0]
    ring
  have hR : (16 * r ^ 2) * (2 / r ^ 2 + 8 + 16 * u + 8 * u ^ 2) =
      32 + 128 * r ^ 2 + 256 * r ^ 2 * u + 128 * r ^ 2 * u ^ 2 := by
    field_simp [hr0]
    ring
  rw [hL, hR]
  have hru : r * u ≤ r ^ 2 := by nlinarith
  have hr2u : 0 ≤ r ^ 2 * u := by positivity
  have hr2u2 : 0 ≤ r ^ 2 * u ^ 2 := by positivity
  nlinarith [sq_nonneg (4 * r - 2)]

/-! ### Section 5: Continuity, integrability, and final assembly -/

private lemma continuous_integrand {θ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let z : ℝ → ℂ := fun y => (δ : ℂ) + (y : ℂ) * Complex.I
    Continuous (fun y : ℝ =>
      Real.exp (-θ * |y|) * ‖riemannZeta (z y) * riemannZeta (1 + z y) / (z y)‖) := by
  intro z
  have hz : Continuous z :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hzeta1 : Continuous (fun y : ℝ => riemannZeta (z y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : z y ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [z] at this
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp hz.continuousAt
  have hzeta2 : Continuous (fun y : ℝ => riemannZeta (1 + z y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : 1 + z y ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [z] at this
      linarith
    have hadd : Continuous (fun y : ℝ => (1 : ℂ) + z y) := continuous_const.add hz
    exact ((differentiableAt_riemannZeta hne).continuousAt).comp (f := fun y : ℝ => (1 : ℂ) + z y)
      hadd.continuousAt
  have hz0 : ∀ y : ℝ, z y ≠ 0 := by
    intro y
    exact Complex.ne_zero_of_re_pos (by simp [z, hδ])
  have hquot : Continuous (fun y : ℝ => riemannZeta (z y) * riemannZeta (1 + z y) / z y) :=
    (hzeta1.mul hzeta2).div hz hz0
  have hexp : Continuous (fun y : ℝ => Real.exp (-θ * |y|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  exact hexp.mul hquot.norm


lemma zeta_pair_integral_bound (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let z : ℝ → ℂ := fun y => (δ : ℂ) + (y : ℂ) * Complex.I
    Integrable (fun y : ℝ =>
      Real.exp (-θ * |y|) * ‖riemannZeta (z y) * riemannZeta (1 + z y) / (z y)‖) ∧
    (∫ y : ℝ,
      Real.exp (-θ * |y|) * ‖riemannZeta (z y) * riemannZeta (1 + z y) / (z y)‖) ≤
      16 * (1 / θ + 2 / θ ^ 2 + 2 / θ ^ 3) + 2 * Real.pi / δ := by
  intro z
  let f : ℝ → ℝ := fun y =>
    Real.exp (-θ * |y|) * ‖riemannZeta (z y) * riemannZeta (1 + z y) / (z y)‖
  let g0 : ℝ → ℝ := fun y => 2 * (δ ^ 2 + y ^ 2)⁻¹
  let g1 : ℝ → ℝ := fun y => 8 * Real.exp (-θ * |y|)
  let g2 : ℝ → ℝ := fun y => 16 * (Real.exp (-θ * |y|) * |y|)
  let g3 : ℝ → ℝ := fun y => 8 * (Real.exp (-θ * |y|) * |y| ^ 2)
  let g : ℝ → ℝ := fun y => g0 y + g1 y + g2 y + g3 y
  have hi0 : Integrable g0 := (integrable_inv_sq_add_sq hδ).const_mul 2
  have hi1_base : Integrable (fun y : ℝ => Real.exp (-θ * |y|)) := by
    simpa using integrable_exp_neg_abs_mul_pow hθ 0
  have hi2_base : Integrable (fun y : ℝ => Real.exp (-θ * |y|) * |y|) := by
    simpa using integrable_exp_neg_abs_mul_pow hθ 1
  have hi1 : Integrable g1 := hi1_base.const_mul 8
  have hi2 : Integrable g2 := hi2_base.const_mul 16
  have hi3 : Integrable g3 := (integrable_exp_neg_abs_mul_pow hθ 2).const_mul 8
  have hi01 : Integrable (fun y : ℝ => g0 y + g1 y) := hi0.add hi1
  have hi012 : Integrable (fun y : ℝ => g0 y + g1 y + g2 y) := hi01.add hi2
  have hig : Integrable g := hi012.add hi3
  have hle : ∀ y : ℝ, f y ≤ g y := by
    intro y
    have hexp_pos : 0 ≤ Real.exp (-θ * |y|) := (Real.exp_pos _).le
    have hexp_le1 : Real.exp (-θ * |y|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ θ * |y| := mul_nonneg hθ.le (abs_nonneg y)
      linarith
    have hpair := norm_zeta_pair_le hδ hδ1 (y := y)
    dsimp only at hpair
    have h1 : f y ≤ Real.exp (-θ * |y|) * (2 * (δ ^ 2 + y ^ 2)⁻¹ + 8 + 16 * |y| + 8 * |y| ^ 2) :=
      mul_le_mul_of_nonneg_left hpair hexp_pos
    have hinv_nn : 0 ≤ 2 * (δ ^ 2 + y ^ 2)⁻¹ := by positivity
    have h2 : Real.exp (-θ * |y|) * (2 * (δ ^ 2 + y ^ 2)⁻¹) ≤ 2 * (δ ^ 2 + y ^ 2)⁻¹ :=
      mul_le_of_le_one_left hinv_nn hexp_le1
    dsimp [g, g0, g1, g2, g3]
    linarith
  have hf_nn : ∀ y : ℝ, 0 ≤ f y := fun y => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hif : Integrable f := by
    refine hig.mono' (continuous_integrand hδ hδ1).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]
    exact hle y
  have hmono : (∫ y : ℝ, f y) ≤ ∫ y : ℝ, g y := integral_mono hif hig hle
  have hg_eval : (∫ y : ℝ, g y) =
      16 * (1 / θ + 2 / θ ^ 2 + 2 / θ ^ 3) + 2 * Real.pi / δ := by
    dsimp [g]
    rw [integral_add hi012 hi3,
      integral_add hi01 hi2,
      integral_add hi0 hi1]
    dsimp [g0, g1, g2, g3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inv_sq_add_sq hδ,
      integral_exp_neg_abs hθ,
      integral_exp_neg_abs_mul_abs hθ,
      integral_exp_neg_abs_mul_abs_sq hθ]
    ring
  exact ⟨hif, hmono.trans_eq hg_eval⟩


end FoldedZeta
