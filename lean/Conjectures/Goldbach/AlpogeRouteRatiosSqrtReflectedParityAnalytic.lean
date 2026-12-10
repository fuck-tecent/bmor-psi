import Mathlib

namespace AlpogeRouteRatiosSqrtReflectedParityAnalyticAux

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


private lemma zeta_pair_integral_bound (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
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

/-! ### Section 6: Mellin ray rotation bound and continuity along vertical lines -/

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (w * Complex.I).re = -w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (-w * Complex.I).re = w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        rw [Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

private lemma norm_sin_le_norm_mul_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp |w.im| := by
  let f : ℝ → ℂ := fun t => Complex.sin ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t => Complex.cos ((t : ℂ) * w) * w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t _
    have h3 : HasDerivAt f (f' t) t := by
      have hc := (((hasDerivAt_id (t : ℂ)).mul_const w).csin).comp_ofReal
      simpa [f, f'] using hc
    exact h3.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * Real.exp |w.im| := by
    intro t ht
    have hcos : ‖Complex.cos ((t : ℂ) * w)‖ ≤ Real.exp |w.im| := by
      refine (norm_cos_le_exp_abs_im ((t : ℂ) * w)).trans ?_
      apply Real.exp_le_exp.mpr
      have him : ((t : ℂ) * w).im = t * w.im := by simp
      rw [him, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg w.im) ht.2
    calc
      ‖f' t‖ = ‖Complex.cos ((t : ℂ) * w)‖ * ‖w‖ := norm_mul _ _
      _ ≤ Real.exp |w.im| * ‖w‖ := by gcongr
      _ = ‖w‖ * Real.exp |w.im| := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := (1 : ℝ))
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private noncomputable def csinc (z : ℂ) : ℂ :=
  if z = 1 then 1 else Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))

private lemma csinc_ofReal (x : ℝ) :
    csinc (x : ℂ) =
      ((if x = 1 then (1 : ℝ)
        else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1)) : ℝ) : ℂ) := by
  unfold csinc
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxc : (x : ℂ) ≠ 1 := by
      intro h
      exact hx (Complex.ofReal_injective (by simpa using h))
    simp [hx, hxc, Complex.ofReal_sin]

private lemma differentiable_csinc : Differentiable ℂ csinc := by
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (z - 1)) / (Real.pi : ℂ)
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_sin.comp
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).const_mul (Real.pi : ℂ))).div_const
      (Real.pi : ℂ)
  have hg1 : g 1 = 0 := by simp [g]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_deriv : HasDerivAt g 1 1 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (z - 1)) (Real.pi : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (Real.pi : ℂ)
    have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * (z - 1))) (Real.pi : ℂ) 1 := by
      simpa using hlin.csin
    simpa [g, div_self hpi] using hsin.div_const (Real.pi : ℂ)
  have heq : csinc = dslope g 1 := by
    funext z
    by_cases hz : z = 1
    · subst hz
      rw [dslope_same, hg_deriv.deriv]
      simp [csinc]
    · rw [dslope_of_ne g hz, slope_def_field, hg1, sub_zero]
      simp only [csinc, hz, ↓reduceIte, g]
      rw [div_div]
  rw [heq, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff.differentiableOn

private lemma norm_csinc_le (z : ℂ) :
    ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
  by_cases hsmall : ‖z - 1‖ < 1 / 2
  · have hnorm_z : 1 / 2 ≤ ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖z - (z - 1)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith
    have hcs : ‖csinc z‖ ≤ Real.exp (Real.pi * |z.im|) := by
      unfold csinc
      by_cases hz : z = 1
      · subst hz
        simp
      · simp only [hz, ↓reduceIte]
        set w : ℂ := (Real.pi : ℂ) * (z - 1)
        have hw0 : w ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwim : |w.im| = Real.pi * |z.im| := by
          have him : w.im = Real.pi * z.im := by simp [w]
          rw [him, abs_mul, abs_of_pos Real.pi_pos]
        calc
          ‖Complex.sin w / w‖ = ‖Complex.sin w‖ / ‖w‖ := norm_div _ _
          _ ≤ (‖w‖ * Real.exp |w.im|) / ‖w‖ := by
              gcongr
              exact norm_sin_le_norm_mul_exp_abs_im w
          _ = Real.exp |w.im| := mul_div_cancel_left₀ _ hwn.ne'
          _ = Real.exp (Real.pi * |z.im|) := by rw [hwim]
    calc
      ‖csinc z‖ ≤ 1 * Real.exp (Real.pi * |z.im|) := by linarith
      _ ≤ (2 * ‖z‖) * Real.exp (Real.pi * |z.im|) := by
          gcongr
          linarith
  · have hsmall' : 1 / 2 ≤ ‖z - 1‖ := not_lt.mp hsmall
    have hz : z ≠ 1 := by
      intro h
      subst h
      simp at hsmall'
      linarith
    unfold csinc
    simp only [hz, ↓reduceIte]
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * (z - 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
      have harg : (Real.pi : ℂ) * (z - 1) = (Real.pi : ℂ) * z - (Real.pi : ℂ) := by ring
      rw [harg, Complex.sin_sub_pi]
    have hnum : ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ ≤
        Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
      rw [hsin_eq, norm_neg]
      have hb := norm_sin_le_norm_mul_exp_abs_im ((Real.pi : ℂ) * z)
      have hnorm_piz : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have him_piz : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
        have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
      rwa [hnorm_piz, him_piz] at hb
    have hden : Real.pi / 2 ≤ ‖(Real.pi : ℂ) * (z - 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hsmall']
    have hden_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    calc
      ‖Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))‖
        = ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ / ‖(Real.pi : ℂ) * (z - 1)‖ := norm_div _ _
      _ ≤ (Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|)) / (Real.pi / 2) := by
          gcongr
      _ = 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]

private noncomputable def entireIntegrand (d : ℝ) (s : ℂ) (ζ : ℂ) : ℂ :=
  Complex.exp (s * ζ) * (Complex.exp ((d : ℂ) * (1 - Complex.exp ζ)) * (csinc (Complex.exp ζ)) ^ 2)

private lemma differentiable_entireIntegrand (d : ℝ) (s : ℂ) :
    Differentiable ℂ (entireIntegrand d s) := by
  intro ζ
  unfold entireIntegrand
  have h1 : DifferentiableAt ℂ (fun z => Complex.exp (s * z)) ζ :=
    Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul s)
  have h2 : DifferentiableAt ℂ (fun z => Complex.exp ((d : ℂ) * (1 - Complex.exp z))) ζ :=
    Complex.differentiableAt_exp.comp ζ
      (((differentiableAt_const (1 : ℂ)).sub Complex.differentiableAt_exp).const_mul (d : ℂ))
  have h3 : DifferentiableAt ℂ (fun z => (csinc (Complex.exp z)) ^ 2) ζ :=
    ((differentiable_csinc (Complex.exp ζ)).comp ζ Complex.differentiableAt_exp).pow 2
  exact h1.mul (h2.mul h3)

private lemma norm_entireIntegrand_le {d θ σ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hk : 0 < d * Real.cos θ - 2 * Real.pi * Real.sin θ)
    (u α : ℝ) (hα : |α| ≤ θ) :
    ‖entireIntegrand d ((σ : ℂ) + (y : ℂ) * Complex.I) ((u : ℂ) + (α : ℂ) * Complex.I)‖ ≤
      4 * Real.exp d * Real.exp (-y * α) *
        Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hd_pos : 0 < d := by
    have hmul : 0 < d * Real.cos θ := by nlinarith [Real.pi_pos]
    exact pos_of_mul_pos_left hmul hcosθ_pos.le
  have hcos_le : Real.cos θ ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith) hα
  have hsin_le : |Real.sin α| ≤ Real.sin θ := by
    rw [abs_le]
    have hα_bounds := abs_le.mp hα
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.2
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set ζ : ℂ := (u : ℂ) + (α : ℂ) * Complex.I
  set z : ℂ := Complex.exp ζ
  have hζ_re : ζ.re = u := by simp [ζ]
  have hζ_im : ζ.im = α := by simp [ζ]
  have hz_norm : ‖z‖ = Real.exp u := by
    rw [Complex.norm_exp, hζ_re]
  have hz_re : z.re = Real.exp u * Real.cos α := by
    rw [Complex.exp_re, hζ_re, hζ_im]
  have hz_im : z.im = Real.exp u * Real.sin α := by
    rw [Complex.exp_im, hζ_re, hζ_im]
  have hb1 : ‖Complex.exp (s * ζ)‖ = Real.exp (σ * u - y * α) := by
    rw [Complex.norm_exp]
    have hre : (s * ζ).re = σ * u - y * α := by
      simp [s, ζ, Complex.mul_re]
    rw [hre]
  have hb2 : ‖Complex.exp ((d : ℂ) * (1 - z))‖ ≤
      Real.exp (d - d * Real.cos θ * Real.exp u) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((d : ℂ) * (1 - z)).re = d * (1 - z.re) := by simp
    rw [hre, hz_re]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hprod : 0 < d * Real.exp u := mul_pos hd_pos hexp_pos
    nlinarith
  have hb3 : ‖(csinc z) ^ 2‖ ≤
      4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u) := by
    rw [norm_pow]
    have hcs := norm_csinc_le z
    have hzim : |z.im| ≤ Real.exp u * Real.sin θ := by
      rw [hz_im, abs_mul, abs_of_pos (Real.exp_pos u)]
      gcongr
    have hcs' : ‖csinc z‖ ≤ 2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u) := by
      calc
        ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := hcs
        _ = 2 * Real.exp u * Real.exp (Real.pi * |z.im|) := by rw [hz_norm]
        _ ≤ 2 * Real.exp u * Real.exp (Real.pi * (Real.exp u * Real.sin θ)) := by
            gcongr
        _ = 2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u) := by ring_nf
    calc
      ‖csinc z‖ ^ 2 ≤ (2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hcs' 2
      _ = 4 * (Real.exp u) ^ 2 * (Real.exp (Real.pi * Real.sin θ * Real.exp u)) ^ 2 := by ring
      _ = 4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
          ring_nf
  unfold entireIntegrand
  rw [norm_mul, norm_mul, hb1]
  calc
    Real.exp (σ * u - y * α) * (‖Complex.exp ((d : ℂ) * (1 - z))‖ * ‖(csinc z) ^ 2‖)
      ≤ Real.exp (σ * u - y * α) *
          (Real.exp (d - d * Real.cos θ * Real.exp u) *
            (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u))) := by
        gcongr
    _ = 4 * (Real.exp d * Real.exp (-y * α) *
          Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
        have hexp_eq :
            σ * u - y * α + (d - d * Real.cos θ * Real.exp u +
              (2 * u + 2 * Real.pi * Real.sin θ * Real.exp u)) =
            d + -y * α + ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
          ring
        calc
          Real.exp (σ * u - y * α) *
              (Real.exp (d - d * Real.cos θ * Real.exp u) *
                (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u)))
            = 4 * (Real.exp (σ * u - y * α) *
                (Real.exp (d - d * Real.cos θ * Real.exp u) *
                  (Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u)))) := by ring
          _ = 4 * Real.exp (σ * u - y * α + (d - d * Real.cos θ * Real.exp u +
                (2 * u + 2 * Real.pi * Real.sin θ * Real.exp u))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = 4 * Real.exp (d + -y * α +
                ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
              rw [hexp_eq]
          _ = 4 * (Real.exp d * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
              rw [Real.exp_add, Real.exp_add]
    _ = 4 * Real.exp d * Real.exp (-y * α) *
          Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
        ring

private lemma integrable_and_integral_exp_gamma {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) ∧
      (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) = Real.Gamma (σ + 2) / k ^ (σ + 2) := by
  have hσ2 : 0 < σ + 2 := by linarith
  let f : ℝ → ℝ := fun u => k * Real.exp u
  let f' : ℝ → ℝ := fun u => k * Real.exp u
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ ((σ + 2) - 1)
  have hf_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f' u) Set.univ u := by
    intro u _
    exact ((Real.hasDerivAt_exp u).const_mul k).hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := by
    intro u _ v _ huv
    exact Real.exp_injective (mul_left_cancel₀ hk.ne' huv)
  have hf_image : f '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨u, rfl⟩
      exact mul_pos hk (Real.exp_pos u)
    · intro hx
      refine ⟨Real.log (x / k), ?_⟩
      rw [Real.exp_log (div_pos hx hk)]
      exact mul_div_cancel₀ x hk.ne'
  have hpoint : ∀ u : ℝ,
      |f' u| • g (f u) = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
    intro u
    have hfu_pos : 0 < k * Real.exp u := mul_pos hk (Real.exp_pos u)
    simp only [smul_eq_mul, f, f', g]
    rw [abs_of_pos hfu_pos]
    calc
      (k * Real.exp u) * (Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ ((σ + 2) - 1))
        = Real.exp (-(k * Real.exp u)) *
            ((k * Real.exp u) ^ (1 : ℝ) * (k * Real.exp u) ^ ((σ + 2) - 1)) := by
          rw [Real.rpow_one]
          ring
      _ = Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ (σ + 2) := by
          rw [← Real.rpow_add hfu_pos]
          ring_nf
      _ = Real.exp (-(k * Real.exp u)) * (k ^ (σ + 2) * (Real.exp u) ^ (σ + 2)) := by
          rw [Real.mul_rpow hk.le (Real.exp_pos u).le]
      _ = k ^ (σ + 2) * (Real.exp (u * (σ + 2)) * Real.exp (-(k * Real.exp u))) := by
          rw [← Real.exp_mul]
          ring
      _ = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hg_int : IntegrableOn g (f '' Set.univ) volume := by
    rw [hf_image]
    exact Real.GammaIntegral_convergent hσ2
  have hmul_int : Integrable (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g).mp hg_int
    rw [integrableOn_univ] at h1
    have hfun : (fun u : ℝ => |f' u| • g (f u)) =
        (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := funext hpoint
    rwa [hfun] at h1
  have hk_pow_pos : 0 < k ^ (σ + 2) := Real.rpow_pos_of_pos hk (σ + 2)
  have hint : Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h2 := hmul_int.const_mul (k ^ (σ + 2))⁻¹
    simpa [inv_mul_cancel_left₀ hk_pow_pos.ne'] using h2
  have heval : (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) =
      Real.Gamma (σ + 2) / k ^ (σ + 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g
    rw [hf_image, ← Real.Gamma_eq_integral hσ2, MeasureTheory.setIntegral_univ] at hchg
    have hchg2 : Real.Gamma (σ + 2) =
        k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) := by
      calc
        Real.Gamma (σ + 2) = ∫ u : ℝ, |f' u| • g (f u) := hchg
        _ = ∫ u : ℝ, k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
            congr 1; funext u; exact hpoint u
        _ = k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) :=
            MeasureTheory.integral_const_mul _ _
    exact eq_div_of_mul_eq hk_pow_pos.ne' (by linarith)
  exact ⟨hint, heval⟩

private lemma tendsto_exp_left {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))))
      atTop (nhds 0) := by
  have hσ2 : 0 < σ + 2 := by linarith
  refine squeeze_zero (g := fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ))))
    (fun n => (Real.exp_pos _).le) ?_ ?_
  · intro n
    apply Real.exp_le_exp.mpr
    have hkn : 0 ≤ k * Real.exp (-(n : ℝ)) := (mul_pos hk (Real.exp_pos _)).le
    linarith
  · have hlin : Tendsto (fun n : ℕ => (σ + 2) * (-(n : ℝ))) atTop atBot := by
      have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      exact hneg.const_mul_atBot hσ2
    exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_exp_right (σ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero' (g := fun n : ℕ => Real.exp (-(n : ℝ)))
    (Eventually.of_forall (fun n => (Real.exp_pos _).le)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * (σ + 3) / k))] with n hn
    have hn_ge : 4 * (σ + 3) / k ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hhalf : (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by
      have := Real.add_one_le_exp ((n : ℝ) / 2)
      linarith
    have hsq : ((n : ℝ) / 2) ^ 2 ≤ Real.exp (n : ℝ) := by
      calc
        ((n : ℝ) / 2) ^ 2 ≤ (Real.exp ((n : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        _ = Real.exp (2 * ((n : ℝ) / 2)) := by
          rw [← Real.exp_nat_mul]
          norm_num
        _ = Real.exp (n : ℝ) := by ring_nf
    apply Real.exp_le_exp.mpr
    have hk_n : 4 * (σ + 3) ≤ (n : ℝ) * k := (div_le_iff₀ hk).mp hn_ge
    nlinarith
  · have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg

private lemma mellin_eq_integral_entireIntegrand (d : ℝ) (s : ℂ) :
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (d * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    mellin w s = ∫ u : ℝ, entireIntegrand d s (u : ℂ) := by
  intro sinc w
  change ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • w x = ∫ u : ℝ, entireIntegrand d s (u : ℂ)
  have hexp_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hexp_inj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hexp_image : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← hexp_image]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hexp_deriv hexp_inj]
  rw [MeasureTheory.setIntegral_univ]
  congr 1
  funext u
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, Complex.ofReal_exp]
  have hcpow : (Complex.exp (u : ℂ)) ^ (s - 1) = Complex.exp ((u : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have hlog : Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) := by
      apply Complex.log_exp
      · simp [Real.pi_pos]
      · simp [Real.pi_pos.le]
    rw [hlog]
  have hw : w (Real.exp u) =
      Complex.exp ((d : ℂ) * (1 - Complex.exp (u : ℂ))) * (csinc (Complex.exp (u : ℂ))) ^ 2 := by
    simp only [w, sinc]
    rw [← Complex.ofReal_exp, csinc_ofReal]
    push_cast
    rfl
  rw [hcpow, hw]
  unfold entireIntegrand
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma mellin_bound (d θ σ y : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : -2 < σ)
    (hk : 0 < d * Real.cos θ - 2 * Real.pi * Real.sin θ) :
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (d * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    ‖mellin w ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      4 * Real.exp d * Real.Gamma (σ + 2) / (d * Real.cos θ - 2 * Real.pi * Real.sin θ) ^ (σ + 2) *
        Real.exp (-θ * |y|) := by
  intro sinc w
  set k : ℝ := d * Real.cos θ - 2 * Real.pi * Real.sin θ
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set φ : ℝ := if 0 ≤ y then θ else -θ
  have hφ_abs : |φ| = θ := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_pos hθ0]
    · simp [φ, hy, abs_of_pos hθ0]
  have hyφ : -y * φ = -θ * |y| := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_nonneg hy]
      ring
    · have hy' : y < 0 := not_le.mp hy
      simp [φ, hy, abs_of_neg hy']
      ring
  have hγ := integrable_and_integral_exp_gamma hσ hk
  set h : ℝ → ℝ := fun u => Real.exp ((σ + 2) * u - k * Real.exp u)
  have hh_int : Integrable h := hγ.1
  have hh_eval : (∫ u : ℝ, h u) = Real.Gamma (σ + 2) / k ^ (σ + 2) := hγ.2
  have hG_diff : Differentiable ℂ (entireIntegrand d s) := differentiable_entireIntegrand d s
  have hG_cont : Continuous (entireIntegrand d s) := hG_diff.continuous
  have hint_bot : Integrable (fun u : ℝ => entireIntegrand d s (u : ℂ)) := by
    refine (hh_int.const_mul (4 * Real.exp d)).mono' ?_ ?_
    · exact (hG_cont.comp Complex.continuous_ofReal).aestronglyMeasurable
    · refine Eventually.of_forall (fun u => ?_)
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u 0 (by simp [hθ0.le])
      simpa [s, k, h] using hb
  have hint_top : Integrable (fun u : ℝ => entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)) := by
    refine (hh_int.const_mul (4 * Real.exp d * Real.exp (-θ * |y|))).mono' ?_ ?_
    · exact (hG_cont.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall (fun u => ?_)
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u φ hφ_abs.le
      simpa [s, k, h, hyφ, mul_assoc] using hb
  have hshift :
      (∫ u : ℝ, entireIntegrand d s (u : ℂ)) =
        ∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    let B : ℕ → ℂ := fun n => ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand d s (u : ℂ)
    let T : ℕ → ℂ := fun n =>
      ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)
    let R : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)
    let L : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)
    have hrect : ∀ n : ℕ, (B n - T n) + Complex.I • R n - Complex.I • L n = 0 := by
      intro n
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (entireIntegrand d s) (-(n : ℝ) : ℂ) ((n : ℝ) + (φ : ℂ) * Complex.I)
        hG_diff.differentiableOn
      have hzre : ((-(n : ℝ) : ℂ)).re = -(n : ℝ) := by simp
      have hzim : ((-(n : ℝ) : ℂ)).im = 0 := by simp
      have hwre : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).re = (n : ℝ) := by simp
      have hwim : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
      simpa [B, T, R, L, hzre, hzim, hwre, hwim] using h
    have hB : Tendsto B atTop (nhds (∫ u : ℝ, entireIntegrand d s (u : ℂ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_bot
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hT : Tendsto T atTop
        (nhds (∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_top
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hα_bound : ∀ α ∈ Set.uIoc (0 : ℝ) φ, |α| ≤ θ := by
      intro α hα
      have hmem := Set.uIoc_subset_uIcc hα
      rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        have hφle : φ ≤ θ := (le_abs_self φ).trans hφ_abs.le
        linarith
      · rw [abs_of_nonpos h2]
        have hφge : -θ ≤ φ := by linarith [neg_abs_le φ, hφ_abs]
        linarith
    have hR : Tendsto R atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|) *
            Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp d * Real.exp (|y| * θ)) *
                Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
          intro α hα
          have hαθ : |α| ≤ θ := hα_bound α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk (n : ℝ) α hαθ
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * θ) := by
            apply Real.exp_le_exp.mpr
            calc
              -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * θ := by gcongr
          calc
            ‖entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp d * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
                simpa [s, k] using hstep
            _ ≤ 4 * Real.exp d * Real.exp (|y| * θ) *
                  Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
                gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [R, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_right σ hk).const_mul (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|)
    have hL : Tendsto L atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|) *
            Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ)))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp d * Real.exp (|y| * θ)) *
                Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
          intro α hα
          have hαθ : |α| ≤ θ := hα_bound α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk (-(n : ℝ)) α hαθ
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * θ) := by
            apply Real.exp_le_exp.mpr
            calc
              -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * θ := by gcongr
          calc
            ‖entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp d * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
                simpa [s, k] using hstep
            _ ≤ 4 * Real.exp d * Real.exp (|y| * θ) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
                gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [L, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_left hσ hk).const_mul (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|)
    have hcomb :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop
          (nhds ((∫ u : ℝ, entireIntegrand d s (u : ℂ)) -
            (∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)))) := by
      have h1 := ((hB.sub hT).add (hR.const_smul Complex.I)).sub (hL.const_smul Complex.I)
      simpa using h1
    have hzero :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop (nhds 0) := by
      simp only [hrect]
      exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  have hmellin : mellin w s = ∫ u : ℝ, entireIntegrand d s (u : ℂ) :=
    mellin_eq_integral_entireIntegrand d s
  rw [hmellin, hshift]
  calc
    ‖∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)‖
      ≤ ∫ u : ℝ, ‖entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (4 * Real.exp d * Real.exp (-θ * |y|)) * h u := by
        refine MeasureTheory.integral_mono hint_top.norm (hh_int.const_mul _) ?_
        intro u
        have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u φ hφ_abs.le
        simpa [s, k, h, hyφ, mul_assoc] using hb
    _ = (4 * Real.exp d * Real.exp (-θ * |y|)) * ∫ u : ℝ, h u :=
        MeasureTheory.integral_const_mul _ _
    _ = (4 * Real.exp d * Real.exp (-θ * |y|)) * (Real.Gamma (σ + 2) / k ^ (σ + 2)) := by
        rw [hh_eval]
    _ = 4 * Real.exp d * Real.Gamma (σ + 2) / k ^ (σ + 2) * Real.exp (-θ * |y|) := by
        ring

private lemma continuous_mellin_line {d θ σ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : -2 < σ)
    (hk : 0 < d * Real.cos θ - 2 * Real.pi * Real.sin θ) :
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (d * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    Continuous (fun y : ℝ => mellin w ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
  intro sinc w
  have heq : (fun y : ℝ => mellin w ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => ∫ u : ℝ, entireIntegrand d ((σ : ℂ) + (y : ℂ) * Complex.I) (u : ℂ) := by
    funext y
    exact mellin_eq_integral_entireIntegrand d ((σ : ℂ) + (y : ℂ) * Complex.I)
  rw [heq]
  set k : ℝ := d * Real.cos θ - 2 * Real.pi * Real.sin θ
  have hh_int : Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) :=
    (integrable_and_integral_exp_gamma hσ hk).1
  refine MeasureTheory.continuous_of_dominated
    (bound := fun u : ℝ => 4 * Real.exp d * Real.exp ((σ + 2) * u - k * Real.exp u)) ?_ ?_ ?_ ?_
  · intro y
    exact ((differentiable_entireIntegrand d ((σ : ℂ) + (y : ℂ) * Complex.I)).continuous.comp
      Complex.continuous_ofReal).aestronglyMeasurable
  · intro y
    refine Eventually.of_forall fun u => ?_
    have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u 0 (by simp [hθ0.le])
    simpa [k] using hb
  · exact hh_int.const_mul (4 * Real.exp d)
  · refine Eventually.of_forall fun u => ?_
    unfold entireIntegrand
    have h1 : Continuous (fun y : ℝ => Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
    exact h1.mul continuous_const


/-! ### Section 7: Sine reciprocal exponential decay on vertical lines -/

private lemma norm_sin_line_ge {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let s : ℂ := (((1 + δ) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
    Real.exp (Real.pi * |u|) / 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
  intro s
  set a : ℝ := Real.pi * (1 + δ) / 2
  set b : ℝ := Real.pi * u
  have harg : (Real.pi : ℂ) * s = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [s, a, b]
    push_cast
    ring
  rw [harg]
  have hsin_decomp : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rfl
  have hsq : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    rw [hsin_decomp, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
    have h1 := Real.cosh_sq_sub_sinh_sq b
    have h2 := Real.sin_sq_add_cos_sq a
    linear_combination Real.sin a ^ 2 * h1 + Real.sinh b ^ 2 * h2
  have hsin_a : 1 / 2 ≤ Real.sin a ^ 2 := by
    have ha : a = Real.pi * δ / 2 + Real.pi / 2 := by dsimp [a]; ring
    rw [ha, Real.sin_add_pi_div_two]
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * δ / 2) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · linarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rw [Real.cos_pi_div_four] at hcos_le
    have hsq_le : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi * δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_le 2
    have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hsinh_id : 1 / 2 + Real.sinh b ^ 2 = (Real.exp (2 * b) + Real.exp (-2 * b)) / 4 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp b ^ 2 = Real.exp (2 * b) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 : Real.exp (-b) ^ 2 = Real.exp (-2 * b) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h3 : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (h1 - 2 * h3 + h2) / 4
  have hexp_abs : Real.exp (2 * |b|) ≤ Real.exp (2 * b) + Real.exp (-2 * b) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
      linarith [Real.exp_pos (-2 * b)]
    · rw [abs_of_nonpos hb]
      have he : 2 * -b = -2 * b := by ring
      rw [he]
      linarith [Real.exp_pos (2 * b)]
  have hb_abs : |b| = Real.pi * |u| := by
    dsimp [b]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsq_bound : (Real.exp (Real.pi * |u|) / 2) ^ 2 ≤
      ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    have hlhs : (Real.exp (Real.pi * |u|) / 2) ^ 2 = Real.exp (2 * |b|) / 4 := by
      rw [← hb_abs, div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hlhs, hsq]
    linarith
  have hpos : 0 < Real.exp (Real.pi * |u|) / 2 := by positivity
  have hnn : 0 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith

private lemma sin_line_ne_zero {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let s : ℂ := (((1 + δ) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
    Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
  intro s h0
  have hge := norm_sin_line_ge hδ hδ1 (u := u)
  dsimp only at hge
  rw [h0, norm_zero] at hge
  have hpos : 0 < Real.exp (Real.pi * |u|) / 2 := by positivity
  linarith

private lemma norm_inv_sin_line_le {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let s : ℂ := (((1 + δ) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
    ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |u|) := by
  intro s
  have hge := norm_sin_line_ge hδ hδ1 (u := u)
  dsimp only at hge
  rw [norm_inv]
  have hpos : 0 < Real.exp (Real.pi * |u|) / 2 := by positivity
  calc
    ‖Complex.sin ((Real.pi : ℂ) * s)‖⁻¹ ≤ (Real.exp (Real.pi * |u|) / 2)⁻¹ :=
      inv_anti₀ hpos hge
    _ = 2 * Real.exp (-Real.pi * |u|) := by
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring


/-! ### Section 8: Beta integration bound for Gamma ratios -/

private lemma complex_Gamma_one_half :
    Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]

private lemma norm_betaIntegral_add_half_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖Complex.betaIntegral (s + 1 / 2) (1 / 2)‖ ≤ 2 := by
  have h1re : 0 < (1 : ℂ).re := by norm_num
  have hhalf_re : 0 < (1 / 2 : ℂ).re := by norm_num
  have hbeta1 := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (1 : ℂ)) (t := (1 / 2 : ℂ)) h1re hhalf_re
  have hGhalf_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hhalf_re
  have h1half : (1 : ℂ) + 1 / 2 = (1 / 2 : ℂ) + 1 := by ring
  rw [Complex.Gamma_one, one_mul, h1half,
    Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)] at hbeta1
  have hbeta_val : Complex.betaIntegral (1 : ℂ) (1 / 2) = 2 := by
    have hmul : (1 / 2 : ℂ) * Complex.betaIntegral (1 : ℂ) (1 / 2) = 1 := by
      apply mul_left_cancel₀ hGhalf_ne
      linear_combination -hbeta1
    linear_combination 2 * hmul
  have hconv : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    have hb := (Complex.betaIntegral_convergent (u := (1 : ℂ)) (v := (1 / 2 : ℂ))
      h1re hhalf_re).1.mono_set Ioo_subset_Ioc_self
    have hnorm_eq : EqOn
        (fun t : ℝ => ‖(t : ℂ) ^ ((1 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖)
        (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
      dsimp only
      rw [sub_self, Complex.cpow_zero, one_mul, h1tc, Complex.norm_cpow_eq_rpow_re_of_pos h1t]
      have hre : ((1 / 2 : ℂ) - 1).re = -(1 / 2 : ℝ) := by norm_num
      rw [hre]
    exact IntegrableOn.congr_fun hb.norm hnorm_eq measurableSet_Ioo
  have hreal_eq : (∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ))) = 2 := by
    have h1 : Complex.betaIntegral (1 : ℂ) (1 / 2) =
        ((∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      unfold Complex.betaIntegral
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      calc
        (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((1 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1))
            = ∫ t in Ioo (0 : ℝ) 1, (((1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
              refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
              have h1t : 0 < 1 - t := sub_pos.mpr ht.2
              have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
              have hexp : ((1 / 2 : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
              rw [sub_self, Complex.cpow_zero, one_mul, h1tc, hexp, ← Complex.ofReal_cpow h1t.le]
        _ = ((∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := integral_ofReal
    rw [hbeta_val] at h1
    exact Complex.ofReal_injective (by simpa using h1.symm)
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    ← hreal_eq]
  refine norm_integral_le_of_norm_le hconv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, h1tc, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.norm_cpow_eq_rpow_re_of_pos h1t]
  have hre1 : (s + 1 / 2 - 1).re = s.re - 1 / 2 := by simp; ring
  have hre2 : ((1 / 2 : ℂ) - 1).re = -(1 / 2 : ℝ) := by norm_num
  rw [hre1, hre2]
  have hle1 : t ^ (s.re - 1 / 2) ≤ 1 := Real.rpow_le_one ht0.le ht.2.le (by linarith)
  exact mul_le_of_le_one_left (Real.rpow_nonneg h1t.le _) hle1

private lemma norm_Gamma_add_half_div_Gamma_add_one_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 1)‖ ≤ 2 / Real.sqrt Real.pi := by
  have hs_half_re : 0 < (s + 1 / 2).re := by simp; linarith
  have hhalf_re : 0 < (1 / 2 : ℂ).re := by norm_num
  have hs1_re : 0 < (s + 1).re := by simp; linarith
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s + 1 / 2) (t := (1 / 2 : ℂ))
    hs_half_re hhalf_re
  have hsum : s + 1 / 2 + (1 / 2 : ℂ) = s + 1 := by ring
  rw [hsum] at hbeta
  have hGs1_ne : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs1_re
  have hGhalf_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hhalf_re
  have hdiv : Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 1) =
      Complex.betaIntegral (s + 1 / 2) (1 / 2) / Complex.Gamma (1 / 2 : ℂ) := by
    rw [div_eq_div_iff hGs1_ne hGhalf_ne, mul_comm (Complex.betaIntegral _ _)]
    exact hbeta
  rw [hdiv, norm_div, complex_Gamma_one_half, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  exact norm_betaIntegral_add_half_le hs

private lemma norm_pi_mul_R_le {s t : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 / 2 ≤ t.re) :
    ‖(Real.pi : ℂ) * (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma s * Complex.Gamma t * (s + t)))‖ ≤
      4 * (‖s‖ * ‖t‖ / ‖s + t‖) := by
  have hs_pos : 0 < s.re := by linarith
  have ht_pos : 0 < t.re := by linarith
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs_pos
  have ht0 : t ≠ 0 := Complex.ne_zero_of_re_pos ht_pos
  have hst0 : s + t ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hGt : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht_pos
  have hGs1 : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGt1 : Complex.Gamma (t + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrew : Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma s * Complex.Gamma t * (s + t)) =
      (Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 1)) *
        (Complex.Gamma (t + 1 / 2) / Complex.Gamma (t + 1)) *
        (s * t / (s + t)) := by
    have h1 := Complex.Gamma_add_one s hs0
    have h2 := Complex.Gamma_add_one t ht0
    field_simp [hs0, ht0, hst0, hGs, hGt, hGs1, hGt1]
    rw [h1, h2]
    ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_div (s * t), norm_mul s t,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hRs := norm_Gamma_add_half_div_Gamma_add_one_le hs
  have hRt := norm_Gamma_add_half_div_Gamma_add_one_le ht
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hfac_nn : 0 ≤ ‖s‖ * ‖t‖ / ‖s + t‖ := by positivity
  calc
    Real.pi * (‖Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 1)‖ *
        ‖Complex.Gamma (t + 1 / 2) / Complex.Gamma (t + 1)‖ *
        (‖s‖ * ‖t‖ / ‖s + t‖))
      ≤ Real.pi * ((2 / Real.sqrt Real.pi) * (2 / Real.sqrt Real.pi) *
          (‖s‖ * ‖t‖ / ‖s + t‖)) := by
        gcongr
    _ = 4 * (‖s‖ * ‖t‖ / ‖s + t‖) := by
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hsqrt_ne]
        nlinarith [hsq]

private lemma norm_mul_div_add_le_left {s t : ℂ} (hst : 1 ≤ (s + t).re) :
    ‖s‖ * ‖t‖ / ‖s + t‖ ≤ ‖s‖ + ‖s‖ ^ 2 := by
  have hst_ge : 1 ≤ ‖s + t‖ := hst.trans (Complex.re_le_norm (s + t))
  have hst_pos : 0 < ‖s + t‖ := by linarith
  have ht_le : ‖t‖ ≤ ‖s + t‖ + ‖s‖ := by
    have hteq : t = (s + t) - s := by ring
    conv_lhs => rw [hteq]
    exact norm_sub_le (s + t) s
  have hdiv1 : ‖s‖ ^ 2 / ‖s + t‖ ≤ ‖s‖ ^ 2 := div_le_self (sq_nonneg _) hst_ge
  calc
    ‖s‖ * ‖t‖ / ‖s + t‖
      ≤ ‖s‖ * (‖s + t‖ + ‖s‖) / ‖s + t‖ := by gcongr
    _ = ‖s‖ + ‖s‖ ^ 2 / ‖s + t‖ := by
        field_simp [hst_pos.ne']
    _ ≤ ‖s‖ + ‖s‖ ^ 2 := by linarith

private lemma norm_line_le {d u : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ‖(((1 + d) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I‖ ≤ 1 + |u| := by
  calc
    ‖(((1 + d) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I‖
      ≤ ‖(((1 + d) / 2 : ℝ) : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(1 + d) / 2| + |u| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 + d) / 2 + |u| := by rw [abs_of_nonneg (by linarith)]
    _ ≤ 1 + |u| := by linarith

/-! ### Section 9: Numerical bounds for Mellin constant and zeta-pair integral -/

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
    intro t
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      linarith [Real.sin_le ht.le]
  have h0x := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  dsimp [g] at h0x
  norm_num at h0x
  linarith

private lemma fourteen_le_radial_rate :
    (14 : ℝ) ≤ 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2) := by
  have hcos : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
    have h := one_sub_sq_div_two_le_cos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hsin : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

private lemma real_Gamma_four_add_le_seven :
    Real.Gamma (4 + 1 / 96 : ℝ) ≤ 7 := by
  have hG2 : Real.Gamma 2 = 1 := by
    have h : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma 3 = 2 := by
    have h : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  have hG4 : Real.Gamma 4 = 6 := by
    have h : (4 : ℝ) = 3 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG3]
    norm_num
  have hG5 : Real.Gamma 5 = 24 := by
    have h : (5 : ℝ) = 4 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG4]
    norm_num
  have hconv := Real.convexOn_Gamma.2
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (5 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 95 / 96 by norm_num) (show (0 : ℝ) ≤ 1 / 96 by norm_num)
    (by norm_num)
  have hcomb : (95 / 96 : ℝ) • (4 : ℝ) + (1 / 96 : ℝ) • (5 : ℝ) = 4 + 1 / 96 := by
    simp only [smul_eq_mul]
    norm_num
  rw [hcomb, smul_eq_mul, smul_eq_mul, hG4, hG5] at hconv
  linarith

private lemma mellin_const_le :
    4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) /
      (20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)) ^ (4 + 1 / 96 : ℝ) ≤ 370000 := by
  set k : ℝ := 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)
  have hk14 : (14 : ℝ) ≤ k := fourteen_le_radial_rate
  have hexp1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 ≤ 37 / 5 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    have hsq : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2
    linarith [show (272 / 100 : ℝ) ^ 2 ≤ 37 / 5 by norm_num]
  have hexp20 : Real.exp 20 ≤ (37 / 5 : ℝ) ^ 10 := by
    have h20 : Real.exp 20 = (Real.exp 2) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h20]
    exact pow_le_pow_left₀ (Real.exp_pos 2).le hexp2 10
  have hG : Real.Gamma (4 + 1 / 96) ≤ 7 := real_Gamma_four_add_le_seven
  have hk_pow : (38416 : ℝ) ≤ k ^ (4 + 1 / 96 : ℝ) := by
    have h1 : (14 : ℝ) ^ (4 : ℝ) ≤ (14 : ℝ) ^ (4 + 1 / 96 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (14 : ℝ) ^ (4 + 1 / 96 : ℝ) ≤ k ^ (4 + 1 / 96 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hk14 (by norm_num)
    have h14 : (14 : ℝ) ^ (4 : ℝ) = 38416 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hG_nn : 0 ≤ Real.Gamma (4 + 1 / 96) := (Real.Gamma_pos_of_pos (by norm_num)).le
  calc
    4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) / k ^ (4 + 1 / 96 : ℝ)
      ≤ 4 * (37 / 5 : ℝ) ^ 10 * 7 / 38416 := by
        gcongr
    _ ≤ 370000 := by norm_num

private lemma zeta_const_le :
    16 * (1 / (1 / 2 : ℝ) + 2 / (1 / 2 : ℝ) ^ 2 + 2 / (1 / 2 : ℝ) ^ 3) +
      2 * Real.pi / (1 / 96 : ℝ) ≤ 1020 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

/-! ### Section 10: 2D convolution integrals, continuity, and final assembly -/

private lemma integrable_and_integral_conv_left {φ ψ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_nn : ∀ u, 0 ≤ φ u) (hφ_int : Integrable φ)
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_int : Integrable ψ) :
    Integrable (fun p : ℝ × ℝ => φ p.1 * ψ (p.1 + p.2)) ∧
      (∫ p : ℝ × ℝ, φ p.1 * ψ (p.1 + p.2)) = (∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y) := by
  let g : ℝ × ℝ → ℝ := fun p => φ p.1 * ψ (p.1 + p.2)
  have hg_cont : Continuous g :=
    (hφ_cont.comp continuous_fst).mul (hψ_cont.comp (continuous_fst.add continuous_snd))
  have hinner_int : ∀ u : ℝ, Integrable (fun v : ℝ => g (u, v)) := fun u =>
    (hψ_int.comp_add_left u).const_mul (φ u)
  have hinner_val : ∀ u : ℝ, (∫ v : ℝ, g (u, v)) = φ u * ∫ y : ℝ, ψ y := by
    intro u
    change (∫ v : ℝ, φ u * ψ (u + v)) = _
    rw [integral_const_mul, integral_add_left_eq_self ψ u]
  have hinner_norm : ∀ u : ℝ, (∫ v : ℝ, ‖g (u, v)‖) = φ u * ∫ y : ℝ, ψ y := by
    intro u
    have heq : (fun v : ℝ => ‖g (u, v)‖) = fun v : ℝ => g (u, v) := by
      funext v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nn u) (hψ_nn (u + v)))]
    rw [heq, hinner_val u]
  have hg_int : Integrable g := by
    change Integrable g (volume.prod volume)
    rw [integrable_prod_iff hg_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hinner_int, ?_⟩
    simp_rw [hinner_norm]
    exact hφ_int.mul_const (∫ y : ℝ, ψ y)
  have hg_val : (∫ p : ℝ × ℝ, g p) = (∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y) := by
    change (∫ p : ℝ × ℝ, g p ∂(volume.prod volume)) = _
    rw [integral_prod g hg_int]
    simp_rw [hinner_val]
    rw [integral_mul_const]
  exact ⟨hg_int, hg_val⟩

private lemma integrable_and_integral_conv_right {φ ψ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_nn : ∀ u, 0 ≤ φ u) (hφ_int : Integrable φ)
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_int : Integrable ψ) :
    Integrable (fun p : ℝ × ℝ => φ p.2 * ψ (p.1 + p.2)) ∧
      (∫ p : ℝ × ℝ, φ p.2 * ψ (p.1 + p.2)) = (∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y) := by
  let g1 : ℝ × ℝ → ℝ := fun p => φ p.1 * ψ (p.1 + p.2)
  let g2 : ℝ × ℝ → ℝ := fun p => φ p.2 * ψ (p.1 + p.2)
  have h1 := integrable_and_integral_conv_left hφ_cont hφ_nn hφ_int hψ_cont hψ_nn hψ_int
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
    Measure.measurePreserving_swap
  have hcomp_eq : g2 = g1 ∘ Prod.swap := by
    funext p
    dsimp [g1, g2]
    rw [add_comm]
  have hint2 : Integrable g2 := by
    rw [hcomp_eq]
    exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1.1
  have hval2 : (∫ p : ℝ × ℝ, g2 p) = (∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y) := by
    have hswap : (∫ p : ℝ × ℝ, g1 (Prod.swap p)) = ∫ p : ℝ × ℝ, g1 p :=
      hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding g1
    calc
      (∫ p : ℝ × ℝ, g2 p) = ∫ p : ℝ × ℝ, g1 (Prod.swap p) :=
        congrArg (fun f => ∫ p : ℝ × ℝ, f p) hcomp_eq
      _ = ∫ p : ℝ × ℝ, g1 p := hswap
      _ = (∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y) := h1.2
  exact ⟨hint2, hval2⟩

private lemma continuous_Gamma_comp_re_pos {α : Type*} [TopologicalSpace α]
    {g : α → ℂ} (hg : Continuous g) (hpos : ∀ x, 0 < (g x).re) :
    Continuous (fun x => Complex.Gamma (g x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hne : ∀ m : ℕ, g x ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [hpos x, Nat.cast_nonneg (α := ℝ) m]
  exact (Complex.differentiableAt_Gamma (g x) hne).continuousAt.comp hg.continuousAt

private lemma main_analytic_bound :
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let f := fun p : ℝ × ℝ => G (line (1/96) p.1) (line (1/96) p.2)
    MeasureTheory.Integrable f ∧
      (∫ p : ℝ × ℝ, ‖f p‖)/(2*Real.pi)^2 ≤ 570000000 := by
  intro sinc w line G f
  have hδ0 : (0 : ℝ) < 1 / 96 := by norm_num
  have hδ1 : (1 / 96 : ℝ) ≤ 1 / 8 := by norm_num
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set k : ℝ := 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)
  have hk_pos : 0 < k := lt_of_lt_of_le (by norm_num) fourteen_le_radial_rate
  have hz_eq : ∀ p : ℝ × ℝ,
      line (1 / 96) p.1 + line (1 / 96) p.2 - 1 =
        ((1 / 96 : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I := by
    intro p
    dsimp [line]
    push_cast
    ring
  have h1z_eq : ∀ p : ℝ × ℝ,
      1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1) =
        (((1 + 1 / 96 : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [hz_eq p]
    push_cast
    ring
  have hst1_eq : ∀ p : ℝ × ℝ,
      line (1 / 96) p.1 + line (1 / 96) p.2 + 1 =
        (((2 + 1 / 96 : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) := by
    intro p
    dsimp [line]
    push_cast
    ring
  have hf_cont : Continuous f := by
    have hline_cont : Continuous (fun u : ℝ => line (1 / 96) u) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hs_cont : Continuous (fun p : ℝ × ℝ => line (1 / 96) p.1) :=
      hline_cont.comp continuous_fst
    have ht_cont : Continuous (fun p : ℝ × ℝ => line (1 / 96) p.2) :=
      hline_cont.comp continuous_snd
    have hs_re : ∀ p : ℝ × ℝ, 0 < (line (1 / 96) p.1).re := fun p => by
      simp [line]; norm_num
    have ht_re : ∀ p : ℝ × ℝ, 0 < (line (1 / 96) p.2).re := fun p => by
      simp [line]; norm_num
    have hs_half_re : ∀ p : ℝ × ℝ, 0 < (line (1 / 96) p.1 + 1 / 2).re := fun p => by
      simp [line]; norm_num
    have ht_half_re : ∀ p : ℝ × ℝ, 0 < (line (1 / 96) p.2 + 1 / 2).re := fun p => by
      simp [line]; norm_num
    have hst_re : ∀ p : ℝ × ℝ, 0 < (line (1 / 96) p.1 + line (1 / 96) p.2).re := fun p => by
      simp [line]; norm_num
    have hGs_half : Continuous (fun p : ℝ × ℝ => Complex.Gamma (line (1 / 96) p.1 + 1 / 2)) :=
      continuous_Gamma_comp_re_pos (hs_cont.add continuous_const) hs_half_re
    have hGt_half : Continuous (fun p : ℝ × ℝ => Complex.Gamma (line (1 / 96) p.2 + 1 / 2)) :=
      continuous_Gamma_comp_re_pos (ht_cont.add continuous_const) ht_half_re
    have hGs : Continuous (fun p : ℝ × ℝ => Complex.Gamma (line (1 / 96) p.1)) :=
      continuous_Gamma_comp_re_pos hs_cont hs_re
    have hGt : Continuous (fun p : ℝ × ℝ => Complex.Gamma (line (1 / 96) p.2)) :=
      continuous_Gamma_comp_re_pos ht_cont ht_re
    have hR_den_ne : ∀ p : ℝ × ℝ,
        Complex.Gamma (line (1 / 96) p.1) * Complex.Gamma (line (1 / 96) p.2) *
          (line (1 / 96) p.1 + line (1 / 96) p.2) ≠ 0 := fun p =>
      mul_ne_zero
        (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (hs_re p))
          (Complex.Gamma_ne_zero_of_re_pos (ht_re p)))
        (Complex.ne_zero_of_re_pos (hst_re p))
    have hR_cont : Continuous (fun p : ℝ × ℝ =>
        Complex.Gamma (line (1 / 96) p.1 + 1 / 2) *
          Complex.Gamma (line (1 / 96) p.2 + 1 / 2) /
          (Complex.Gamma (line (1 / 96) p.1) * Complex.Gamma (line (1 / 96) p.2) *
            (line (1 / 96) p.1 + line (1 / 96) p.2))) :=
      (hGs_half.mul hGt_half).div ((hGs.mul hGt).mul (hs_cont.add ht_cont)) hR_den_ne
    have hz_cont : Continuous (fun p : ℝ × ℝ => line (1 / 96) p.1 + line (1 / 96) p.2 - 1) :=
      (hs_cont.add ht_cont).sub continuous_const
    have hzeta1 : Continuous (fun p : ℝ × ℝ =>
        riemannZeta (line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hne : line (1 / 96) p.1 + line (1 / 96) p.2 - 1 ≠ 1 := by
        rw [hz_eq p]
        intro h
        have := congrArg Complex.re h
        simp at this
      exact (differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun p : ℝ × ℝ => line (1 / 96) p.1 + line (1 / 96) p.2 - 1) hz_cont.continuousAt
    have hzeta2 : Continuous (fun p : ℝ × ℝ =>
        riemannZeta (1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hne : 1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1) ≠ 1 := by
        rw [h1z_eq p]
        intro h
        have := congrArg Complex.re h
        simp at this
      have hadd : Continuous (fun p : ℝ × ℝ =>
          (1 : ℂ) + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) :=
        continuous_const.add hz_cont
      exact (differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun p : ℝ × ℝ => (1 : ℂ) + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))
        hadd.continuousAt
    have hz0 : ∀ p : ℝ × ℝ, line (1 / 96) p.1 + line (1 / 96) p.2 - 1 ≠ 0 := by
      intro p
      rw [hz_eq p]
      exact Complex.ne_zero_of_re_pos (by simp)
    have hquot : Continuous (fun p : ℝ × ℝ =>
        riemannZeta (line (1 / 96) p.1 + line (1 / 96) p.2 - 1) *
          riemannZeta (1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) /
          (line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) :=
      (hzeta1.mul hzeta2).div hz_cont hz0
    have hsin1 : Continuous (fun p : ℝ × ℝ =>
        (Complex.sin ((Real.pi : ℂ) * line (1 / 96) p.1))⁻¹) :=
      (Complex.continuous_sin.comp (continuous_const.mul hs_cont)).inv₀
        (fun p => sin_line_ne_zero hδ0 hδ1 (u := p.1))
    have hsin2 : Continuous (fun p : ℝ × ℝ =>
        (Complex.sin ((Real.pi : ℂ) * line (1 / 96) p.2))⁻¹) :=
      (Complex.continuous_sin.comp (continuous_const.mul ht_cont)).inv₀
        (fun p => sin_line_ne_zero hδ0 hδ1 (u := p.2))
    have hmellin_line : Continuous (fun y : ℝ =>
        mellin w (((2 + 1 / 96 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_mellin_line (d := 20) (θ := 1 / 2) (σ := 2 + 1 / 96)
        hθ0 hθ1 (by norm_num) hk_pos
    have hmellin_cont : Continuous (fun p : ℝ × ℝ =>
        mellin w (line (1 / 96) p.1 + line (1 / 96) p.2 + 1)) := by
      have heq : (fun p : ℝ × ℝ => mellin w (line (1 / 96) p.1 + line (1 / 96) p.2 + 1)) =
          fun p : ℝ × ℝ => mellin w (((2 + 1 / 96 : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) := by
        funext p
        rw [hst1_eq p]
      rw [heq]
      exact hmellin_line.comp (continuous_fst.add continuous_snd)
    exact ((((continuous_const.mul hR_cont).mul hquot).mul (hsin1.add hsin2)).mul hmellin_cont)
  let φ : ℝ → ℝ := fun u => 8 * (2 + 3 * |u| + |u| ^ 2) * Real.exp (-Real.pi * |u|)
  let ψ : ℝ → ℝ := fun y =>
    let z : ℂ := ((1 / 96 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    Real.exp (-(1 / 2 : ℝ) * |y|) * ‖riemannZeta z * riemannZeta (1 + z) / z‖
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact ((continuous_const.mul
      ((continuous_const.add (continuous_const.mul continuous_abs)).add
        (continuous_abs.pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
  have hφ_nn : ∀ u : ℝ, 0 ≤ φ u := fun u => by
    dsimp [φ]
    positivity
  have hφ_eq : φ = fun u : ℝ =>
      16 * Real.exp (-Real.pi * |u|) +
        24 * (Real.exp (-Real.pi * |u|) * |u|) +
        8 * (Real.exp (-Real.pi * |u|) * |u| ^ 2) := by
    funext u
    dsimp [φ]
    ring
  have hiφ0 : Integrable (fun u : ℝ => 16 * Real.exp (-Real.pi * |u|)) := by
    have h0 : Integrable (fun u : ℝ => Real.exp (-Real.pi * |u|)) := by
      simpa using integrable_exp_neg_abs_mul_pow Real.pi_pos 0
    exact h0.const_mul 16
  have hiφ1 : Integrable (fun u : ℝ => 24 * (Real.exp (-Real.pi * |u|) * |u|)) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-Real.pi * |u|) * |u|) := by
      simpa using integrable_exp_neg_abs_mul_pow Real.pi_pos 1
    exact h1.const_mul 24
  have hiφ2 : Integrable (fun u : ℝ => 8 * (Real.exp (-Real.pi * |u|) * |u| ^ 2)) :=
    (integrable_exp_neg_abs_mul_pow Real.pi_pos 2).const_mul 8
  have hiφ01 : Integrable (fun u : ℝ =>
      16 * Real.exp (-Real.pi * |u|) + 24 * (Real.exp (-Real.pi * |u|) * |u|)) :=
    hiφ0.add hiφ1
  have hφ_int : Integrable φ := by
    rw [hφ_eq]
    exact hiφ01.add hiφ2
  have hφ_val : (∫ u : ℝ, φ u) ≤ 464 / 27 := by
    rw [hφ_eq]
    dsimp only
    rw [integral_add hiφ01 hiφ2, integral_add hiφ0 hiφ1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_exp_neg_abs Real.pi_pos,
      integral_exp_neg_abs_mul_abs Real.pi_pos,
      integral_exp_neg_abs_mul_abs_sq Real.pi_pos]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 2 / Real.pi ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
    have h2 : 2 / Real.pi ^ 2 ≤ 2 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith : (9 : ℝ) ≤ Real.pi ^ 2)
    have h3 : 4 / Real.pi ^ 3 ≤ 4 / 27 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg Real.pi] : (27 : ℝ) ≤ Real.pi ^ 3)
    linarith
  have hψ_cont : Continuous ψ := continuous_integrand (θ := 1 / 2) hδ0 hδ1
  have hψ_nn : ∀ y : ℝ, 0 ≤ ψ y := fun y =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hψ_res := zeta_pair_integral_bound (1 / 2) (1 / 96) hθ0 hδ0 hδ1
  have hψ_int : Integrable ψ := hψ_res.1
  have hψ_val : (∫ y : ℝ, ψ y) ≤ 1020 := hψ_res.2.trans zeta_const_le
  have hconvL := integrable_and_integral_conv_left hφ_cont hφ_nn hφ_int hψ_cont hψ_nn hψ_int
  have hconvR := integrable_and_integral_conv_right hφ_cont hφ_nn hφ_int hψ_cont hψ_nn hψ_int
  let H : ℝ × ℝ → ℝ := fun p => 370000 * (φ p.1 * ψ (p.1 + p.2) + φ p.2 * ψ (p.1 + p.2))
  have hH_int : Integrable H := (hconvL.1.add hconvR.1).const_mul 370000
  have hpw : ∀ p : ℝ × ℝ, ‖f p‖ ≤ H p := by
    intro p
    set s : ℂ := line (1 / 96) p.1
    set t : ℂ := line (1 / 96) p.2
    set z : ℂ := s + t - 1
    set R : ℂ := Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma s * Complex.Gamma t * (s + t))
    have hs_re : 1 / 2 ≤ s.re := by simp [s, line]; norm_num
    have ht_re : 1 / 2 ≤ t.re := by simp [t, line]; norm_num
    have hst_re : 1 ≤ (s + t).re := by simp [s, t, line]
    have hpiR : ‖(Real.pi : ℂ) * R‖ ≤ 4 * (‖s‖ * ‖t‖ / ‖s + t‖) :=
      norm_pi_mul_R_le hs_re ht_re
    have hs_norm : ‖s‖ ≤ 1 + |p.1| := norm_line_le (by norm_num) (by norm_num)
    have ht_norm : ‖t‖ ≤ 1 + |p.2| := norm_line_le (by norm_num) (by norm_num)
    have hratio_s : ‖s‖ * ‖t‖ / ‖s + t‖ ≤ 2 + 3 * |p.1| + |p.1| ^ 2 := by
      have h1 := norm_mul_div_add_le_left hst_re
      have hsq : ‖s‖ ^ 2 ≤ (1 + |p.1|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
      linarith
    have hratio_t : ‖s‖ * ‖t‖ / ‖s + t‖ ≤ 2 + 3 * |p.2| + |p.2| ^ 2 := by
      have hst_re' : 1 ≤ (t + s).re := by simpa [add_comm] using hst_re
      have h1 := norm_mul_div_add_le_left hst_re'
      rw [mul_comm ‖t‖ ‖s‖, add_comm t s] at h1
      have hsq : ‖t‖ ^ 2 ≤ (1 + |p.2|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht_norm 2
      linarith
    have hsin_s : ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |p.1|) :=
      norm_inv_sin_line_le hδ0 hδ1
    have hsin_t : ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |p.2|) :=
      norm_inv_sin_line_le hδ0 hδ1
    have hterm_s : ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖ ≤ φ p.1 := by
      have h1 : ‖(Real.pi : ℂ) * R‖ ≤ 4 * (2 + 3 * |p.1| + |p.1| ^ 2) := by linarith
      calc
        ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖
          ≤ (4 * (2 + 3 * |p.1| + |p.1| ^ 2)) * (2 * Real.exp (-Real.pi * |p.1|)) :=
            mul_le_mul h1 hsin_s (norm_nonneg _) (by positivity)
        _ = φ p.1 := by dsimp [φ]; ring
    have hterm_t : ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤ φ p.2 := by
      have h1 : ‖(Real.pi : ℂ) * R‖ ≤ 4 * (2 + 3 * |p.2| + |p.2| ^ 2) := by linarith
      calc
        ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖
          ≤ (4 * (2 + 3 * |p.2| + |p.2| ^ 2)) * (2 * Real.exp (-Real.pi * |p.2|)) :=
            mul_le_mul h1 hsin_t (norm_nonneg _) (by positivity)
        _ = φ p.2 := by dsimp [φ]; ring
    have hRsin :
        ‖(Real.pi : ℂ) * R‖ *
          ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
          φ p.1 + φ p.2 := by
      calc
        ‖(Real.pi : ℂ) * R‖ *
            ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖
          ≤ ‖(Real.pi : ℂ) * R‖ *
              (‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖ +
                ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹‖ +
              ‖(Real.pi : ℂ) * R‖ * ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ := mul_add _ _ _
        _ ≤ φ p.1 + φ p.2 := add_le_add hterm_s hterm_t
    have hmellin : ‖mellin w (s + t + 1)‖ ≤ 370000 * Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|) := by
      rw [hst1_eq p]
      have hb := mellin_bound 20 (1 / 2) (2 + 1 / 96) (p.1 + p.2) hθ0 hθ1 (by norm_num) hk_pos
      have h4 : (2 + 1 / 96 : ℝ) + 2 = 4 + 1 / 96 := by norm_num
      rw [h4] at hb
      have hmc : 4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) / k ^ (4 + 1 / 96 : ℝ) ≤ 370000 :=
        mellin_const_le
      calc
        ‖mellin w (((2 + 1 / 96 : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I)‖
          ≤ 4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) / k ^ (4 + 1 / 96 : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|) := by
            simpa [sinc, w, k] using hb
        _ ≤ 370000 * Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|) :=
            mul_le_mul_of_nonneg_right hmc (Real.exp_pos _).le
    have hψ_val_p : Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|) *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ = ψ (p.1 + p.2) := by
      dsimp [ψ, z, s, t]
      rw [hz_eq p]
    have hf_norm : ‖f p‖ =
        ‖(Real.pi : ℂ) * R‖ * ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
          ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
          ‖mellin w (s + t + 1)‖ := by
      change ‖(Real.pi : ℂ) * R * (riemannZeta z * riemannZeta (1 + z) / z) *
        ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
        mellin w (s + t + 1)‖ = _
      rw [norm_mul, norm_mul, norm_mul]
    rw [hf_norm]
    calc
      ‖(Real.pi : ℂ) * R‖ * ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
          ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
          ‖mellin w (s + t + 1)‖
        = (‖(Real.pi : ℂ) * R‖ *
            ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖) *
          (‖riemannZeta z * riemannZeta (1 + z) / z‖ * ‖mellin w (s + t + 1)‖) := by ring
      _ ≤ (φ p.1 + φ p.2) *
          (‖riemannZeta z * riemannZeta (1 + z) / z‖ *
            (370000 * Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|))) := by
          gcongr
      _ = 370000 * ((φ p.1 + φ p.2) *
          (Real.exp (-(1 / 2 : ℝ) * |p.1 + p.2|) *
            ‖riemannZeta z * riemannZeta (1 + z) / z‖)) := by ring
      _ = 370000 * ((φ p.1 + φ p.2) * ψ (p.1 + p.2)) := by rw [hψ_val_p]
      _ = H p := by dsimp [H]; ring
  have hf_int : Integrable f :=
    hH_int.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall hpw)
  refine ⟨hf_int, ?_⟩
  have hmono : (∫ p : ℝ × ℝ, ‖f p‖) ≤ ∫ p : ℝ × ℝ, H p :=
    integral_mono hf_int.norm hH_int hpw
  have hH_eval : (∫ p : ℝ × ℝ, H p) =
      370000 * (2 * ((∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y))) := by
    dsimp [H]
    rw [integral_const_mul, integral_add hconvL.1 hconvR.1, hconvL.2, hconvR.2]
    ring
  have hφ_int_nn : 0 ≤ ∫ u : ℝ, φ u := integral_nonneg hφ_nn
  have hψ_int_nn : 0 ≤ ∫ y : ℝ, ψ y := integral_nonneg hψ_nn
  have hnum : (∫ p : ℝ × ℝ, ‖f p‖) ≤ 370000 * (2 * ((464 / 27 : ℝ) * 1020)) := by
    calc
      (∫ p : ℝ × ℝ, ‖f p‖) ≤ ∫ p : ℝ × ℝ, H p := hmono
      _ = 370000 * (2 * ((∫ u : ℝ, φ u) * (∫ y : ℝ, ψ y))) := hH_eval
      _ ≤ 370000 * (2 * ((464 / 27 : ℝ) * 1020)) := by gcongr
  have hden : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hnum_nn : 0 ≤ ∫ p : ℝ × ℝ, ‖f p‖ := integral_nonneg (fun p => norm_nonneg _)
  calc
    (∫ p : ℝ × ℝ, ‖f p‖) / (2 * Real.pi) ^ 2
      ≤ (370000 * (2 * ((464 / 27 : ℝ) * 1020))) / 36 := by
        exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ ≤ 570000000 := by norm_num

end AlpogeRouteRatiosSqrtReflectedParityAnalyticAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic : (by
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let f := fun p : ℝ × ℝ => G (line (1/96) p.1) (line (1/96) p.2)
    MeasureTheory.Integrable f ∧
      (∫ p : ℝ × ℝ, ‖f p‖)/(2*Real.pi)^2 ≤ 570000000) := by
  exact AlpogeRouteRatiosSqrtReflectedParityAnalyticAux.main_analytic_bound
