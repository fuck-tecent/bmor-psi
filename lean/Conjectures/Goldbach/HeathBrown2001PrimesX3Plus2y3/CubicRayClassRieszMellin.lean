import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassZeroFreeRegion

/-!
# Module 66: Uniform Quantitative Prime Ideal Theorem for Ray-Class Grossencharacters

Uses the uniform zero-free region and logarithmic derivative bound from
`CubicRayClassZeroFreeRegion` (Module 65b) together with Mellin inversion of the
second Riesz mean `R_2(X) = (1/2) * sum_{N(pi) <= X} psi(pi) * log N(pi) * (X - N(pi))^2`
and twice finite-differencing to prove the uniform quantitative Prime Ideal Theorem
at fixed modulus `M >= 1` for all ray characters `chi mod M` and all Grossencharacter
frequencies `|j|, |k| <= (log X)^5`:

1. Exact Perron / Riesz-2 and Pole-3 integral formulas via `Continuous.fourierInv_fourier_eq`.
2. Holomorphic regularized prime-log-derivative extension `rayPrimeReg` on the zero-free
   region `{1 - c_M / log H <= Re(s) <= 2}` with uniform bound `O_M((log H)^2)`.
3. Rectangular Cauchy contour shift (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`)
   yielding `||rayRiesz2 chi j k X - delta_triv * (X - 1)^3 / 6|| <= C_M * X^3 / (log X)^38`.
4. Elementary second finite-difference bounds for monotone step functions yielding:
   - `rayTheta_quant_nontrivial`: `||rayTheta chi j k X|| <= C_M * X / (log X)^10`,
   - `rayTheta_quant_trivial`: `||rayTheta chi 0 0 X - X|| <= C_M * X / (log X)^10`,
   - `rayPi_quant_nontrivial`: `||rayPi chi j k X|| <= C_M * X / (log X)^10`,
   - `rayPi_short_interval_trivial`: short-interval prime ideal count for trivial character.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real FourierTransform

noncomputable section

/-! ### 1. Exact Perron / Riesz-2 and Pole-3 Integral Formulas -/

lemma integrable_inv_cube_shift {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 : ℝ) / (c ^ 2 + t ^ 2)) := by
  have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 := h1.comp_div hc.ne'
  have h3 := h2.const_mul (c ^ 2)⁻¹
  refine h3.congr (Filter.Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

/-- Mellin / Fourier inversion for the 2nd Riesz kernel:
    `(1 / (2*pi)) * int_{-inf}^{inf} u^(c + i*t) / ((c + i*t)*(c + 1 + i*t)*(c + 2 + i*t)) dt`
    equals `(1/2) * (1 - u^(-1))^2` for `u >= 1`, and `0` for `0 < u < 1`. -/
lemma riesz2_mellin_integral {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
      if 1 ≤ u then ((1 / 2 * (1 - u⁻¹) ^ 2 : ℝ) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun x =>
    if 0 ≤ x then ((1 / 2 * (1 - Real.exp (-x)) ^ 2 * Real.exp (-c * x) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
    intro x hx
    rw [← hx]; simp
  have hg_int : Integrable g := by
    have hdom : Integrable (fun x : ℝ => if 0 ≤ x then Real.exp (-c * x) else 0) := by
      have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hIci : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ici (0 : ℝ)) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine (hIci.integrable_indicator measurableSet_Ici).congr (Filter.Eventually.of_forall fun x => ?_)
      simp [Set.indicator]
    refine hdom.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [g]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have hsq : (1 - Real.exp (-x)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [Real.exp_pos (-c * x)]
    · simp
  have hFg : ∀ w : ℝ, 𝓕 g w =
      (1 : ℂ) / (((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)) := by
    intro w
    rw [Real.fourier_eq']
    set s : ℂ := (c : ℂ) + (2 * Real.pi * w : ℂ) * I
    have hs_re : s.re = c := by simp [s]
    have hs_ne0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hs_ne1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hs_ne2 : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hsplit : (∫ x : ℝ, Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) • g x) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) -
            Complex.exp (-(s + 1) * (x : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) := by
      have hind : (fun x : ℝ => Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) • g x) =ᵐ[volume]
          Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ =>
            (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) -
            Complex.exp (-(s + 1) * (x : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) := by
        have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
          rw [ae_iff]; simpa using (measure_singleton (0 : ℝ) (μ := volume))
        filter_upwards [hae0] with x hx0
        by_cases hx : 0 < x
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), g, hx.le, ↓reduceIte, smul_eq_mul]
          have hcast : ((1 / 2 * (1 - Real.exp (-x)) ^ 2 * Real.exp (-c * x) : ℝ) : ℂ) =
              (1 / 2 : ℂ) * (1 - Complex.exp (-(x : ℂ))) ^ 2 * Complex.exp (-(c : ℂ) * (x : ℂ)) := by
            push_cast [Complex.ofReal_exp]; ring
          rw [hcast]
          have h1 : Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
              Complex.exp (-(c : ℂ) * (x : ℂ)) = Complex.exp (-s * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp only [s]; push_cast; ring
          have h2 : Complex.exp (-s * (x : ℂ)) * Complex.exp (-(x : ℂ)) =
              Complex.exp (-(s + 1) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
          have h3 : Complex.exp (-s * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 2 =
              Complex.exp (-(s + 2) * (x : ℂ)) := by
            rw [sq, ← mul_assoc, h2, ← Complex.exp_add]; congr 1; ring
          calc Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
                ((1 / 2 : ℂ) * (1 - Complex.exp (-(x : ℂ))) ^ 2 * Complex.exp (-(c : ℂ) * (x : ℂ)))
              = (1 / 2 : ℂ) * (Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
                  Complex.exp (-(c : ℂ) * (x : ℂ))) * (1 - Complex.exp (-(x : ℂ))) ^ 2 := by ring
            _ = (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) *
                  (1 - 2 * Complex.exp (-(x : ℂ)) + (Complex.exp (-(x : ℂ))) ^ 2) := by rw [h1]; ring
            _ = (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) -
                  Complex.exp (-s * (x : ℂ)) * Complex.exp (-(x : ℂ)) +
                  (1 / 2 : ℂ) * (Complex.exp (-s * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 2) := by ring
            _ = _ := by rw [h2, h3]
        · have hxneg : ¬ (0 ≤ x) := by
            intro hle; exact hx (lt_of_le_of_ne hle (Ne.symm hx0))
          simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), g, hxneg, ↓reduceIte, smul_zero]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioi]
    have hinner : ∀ x : ℝ, inner ℝ x w = x * w := fun x => by simp [mul_comm]
    simp_rw [hinner]
    rw [hsplit]
    have hi0 : IntegrableOn (fun x : ℝ => Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi1 : IntegrableOn (fun x : ℝ => Complex.exp (-(s + 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi2 : IntegrableOn (fun x : ℝ => Complex.exp (-(s + 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi0' : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi0.const_mul (1 / 2 : ℂ)
    have hi2' : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi2.const_mul (1 / 2 : ℂ)
    have hi01 : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) -
        Complex.exp (-(s + 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) := hi0'.sub hi1
    rw [integral_add hi01 hi2', integral_sub hi0' hi1,
      integral_const_mul, integral_const_mul,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hs1_eq : (c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I = s + 1 := by dsimp only [s]; ring
    have hs2_eq : (c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I = s + 2 := by dsimp only [s]; ring
    rw [hs1_eq, hs2_eq]
    field_simp [hs_ne0, hs_ne1, hs_ne2]
    ring
  have hFg_int : Integrable (𝓕 g) := by
    have hdom : Integrable (fun w : ℝ => (1 / c) * ((1 : ℝ) / (c ^ 2 + (2 * Real.pi * w) ^ 2))) := by
      have hbase := (integrable_inv_cube_shift hc).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
      exact hbase.const_mul (1 / c)
    have hcont : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg_int
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [hFg w, norm_div, norm_one, norm_mul, norm_mul]
    set t : ℝ := 2 * Real.pi * w
    have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      have h2re : ((2 : ℂ)).re = 2 := by norm_num
      rw [h2re] at this
      have hpos : 0 ≤ c + 2 := by linarith
      rw [abs_of_nonneg hpos] at this; linarith
    have hprod_ge : (c ^ 2 + t ^ 2) * c ≤
        ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
              mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
      exact mul_le_mul h12 hn2 hc.le (by positivity)
    have hpos : 0 < (c ^ 2 + t ^ 2) * c := by positivity
    have ht_eq : (2 * (Real.pi : ℂ) * (w : ℂ)) = (t : ℂ) := by
      dsimp only [t]; push_cast; ring
    simp only [ht_eq]
    calc 1 / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖)
        ≤ 1 / ((c ^ 2 + t ^ 2) * c) := one_div_le_one_div_of_le hpos hprod_ge
      _ = (1 / c) * (1 / (c ^ 2 + t ^ 2)) := by
          field_simp [hc.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (Real.log u)
  rw [Real.fourierInv_eq'] at hinv
  have hinner2 : ∀ w : ℝ, inner ℝ w (Real.log u) = w * Real.log u := fun w => by simp [mul_comm]
  simp_rw [hinner2, hFg, smul_eq_mul] at hinv
  -- Change variable `t = 2 * pi * w`
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) *
      ((1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))))
    (2 * Real.pi)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi_pos)] at hsub
  have hsub' : (∫ w : ℝ, Complex.exp (((2 * Real.pi * (w * Real.log u) : ℝ) : ℂ) * I) *
      ((1 : ℂ) / (((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) *
          ((1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
            ((c : ℂ) + 2 + (t : ℂ) * I)))) := by
    have heq1 : (fun w : ℝ => Complex.exp (((2 * Real.pi * (w * Real.log u) : ℝ) : ℂ) * I) *
        ((1 : ℂ) / (((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
          ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
          ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)))) =
        (fun w : ℝ => Complex.exp (((2 * Real.pi * w * Real.log u : ℝ) : ℂ) * I) *
          ((1 : ℂ) / (((c : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) *
            ((c : ℂ) + 1 + ((2 * Real.pi * w : ℝ) : ℂ) * I) *
            ((c : ℂ) + 2 + ((2 * Real.pi * w : ℝ) : ℂ) * I)))) := by
      ext w; congr 2 <;> push_cast <;> ring
    rw [heq1, hsub, Complex.real_smul]
    simp [one_div]
  rw [hsub'] at hinv
  -- Multiply both sides by `(u : ℂ)^c = exp(c * log u)`
  have hu_cpow : ∀ t : ℝ, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
      Complex.exp (((c * Real.log u : ℝ) : ℂ)) * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'), ← Complex.ofReal_log hu.le,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmul_int : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
      Complex.exp (((c * Real.log u : ℝ) : ℂ)) * g (Real.log u) := by
    rw [← hinv]
    have hcongr : (fun t : ℝ => (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
        (fun t : ℝ => Complex.exp (((c * Real.log u : ℝ) : ℂ)) *
          (Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) *
            ((1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
              ((c : ℂ) + 2 + (t : ℂ) * I))))) := by
      ext t; rw [hu_cpow t]; ring
    rw [hcongr, integral_const_mul]; ring
  rw [hmul_int]
  dsimp only [g]
  by_cases hu1 : 1 ≤ u
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    simp only [hu1, hlog_nn, ↓reduceIte]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    have h1 : Real.exp (c * Real.log u) * Real.exp (-c * Real.log u) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (-Real.log u) = u⁻¹ := by rw [Real.exp_neg, Real.exp_log hu]
    rw [h2]
    calc Real.exp (c * Real.log u) * (1 / 2 * (1 - u⁻¹) ^ 2 * Real.exp (-c * Real.log u))
        = 1 / 2 * (1 - u⁻¹) ^ 2 * (Real.exp (c * Real.log u) * Real.exp (-c * Real.log u)) := by ring
      _ = 1 / 2 * (1 - u⁻¹) ^ 2 := by rw [h1, mul_one]
  · have hlog_neg : ¬ (0 ≤ Real.log u) := by
      rw [not_le]; exact Real.log_neg hu (not_le.mp hu1)
    simp only [hu1, hlog_neg, ↓reduceIte, mul_zero]

/-- Exact pole-3 Mellin integral for the main term of `rayRiesz2` on the trivial character:
    `(1 / (2*pi)) * int_{-inf}^{inf} X^(c+it+2) / ((c+it-1)*(c+it)*(c+1+it)*(c+2+it)) dt = (X - 1)^3 / 6`. -/
lemma riesz2_pole1_integral {c X : ℝ} (hc : 1 < c) (hX : 1 ≤ X) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
      (((X - 1) ^ 3 / 6 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := by linarith
  have hc1 : 0 < c - 1 := by linarith
  let g : ℝ → ℂ := fun x =>
    if 0 ≤ x then ((1 / 6 * (1 - Real.exp (-x)) ^ 3 * Real.exp (-(c - 1) * x) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
    intro x hx; rw [← hx]; simp
  have hg_int : Integrable g := by
    have hdom : Integrable (fun x : ℝ => if 0 ≤ x then Real.exp (-(c - 1) * x) else 0) := by
      have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-(c - 1) * x)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hIci : IntegrableOn (fun x : ℝ => Real.exp (-(c - 1) * x)) (Set.Ici (0 : ℝ)) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine (hIci.integrable_indicator measurableSet_Ici).congr (Filter.Eventually.of_forall fun x => ?_)
      simp [Set.indicator]
    refine hdom.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [g]
    split_ifs with hx
    · have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have h01 : 0 ≤ 1 - Real.exp (-x) := by linarith
      have hle1 : 1 - Real.exp (-x) ≤ 1 := by linarith
      have hcub : (1 - Real.exp (-x)) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - Real.exp (-x))]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [Real.exp_pos (-(c - 1) * x)]
    · simp
  have hFg : ∀ w : ℝ, 𝓕 g w =
      (1 : ℂ) / ((((c : ℂ) + (2 * Real.pi * w : ℂ) * I) - 1) *
        ((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)) := by
    intro w
    rw [Real.fourier_eq']
    set s : ℂ := (c : ℂ) + (2 * Real.pi * w : ℂ) * I
    have hs_re : s.re = c := by simp [s]
    have hsm1_ne : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hs0_ne : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hs1_ne : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hs2_ne : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hinner : ∀ x : ℝ, inner ℝ x w = x * w := fun x => by simp [mul_comm]
    simp_rw [hinner]
    have hsplit : (∫ x : ℝ, Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) • g x) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ)) -
            (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-(s + 1) * (x : ℂ)) -
            (1 / 6 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) := by
      have hind : (fun x : ℝ => Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) • g x) =ᵐ[volume]
          Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ =>
            (1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ)) -
            (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-(s + 1) * (x : ℂ)) -
            (1 / 6 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) := by
        have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
          rw [ae_iff]; simpa using (measure_singleton (0 : ℝ) (μ := volume))
        filter_upwards [hae0] with x hx0
        by_cases hx : 0 < x
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), g, hx.le, ↓reduceIte, smul_eq_mul]
          have hcast : ((1 / 6 * (1 - Real.exp (-x)) ^ 3 * Real.exp (-(c - 1) * x) : ℝ) : ℂ) =
              (1 / 6 : ℂ) * (1 - Complex.exp (-(x : ℂ))) ^ 3 * Complex.exp (-((c : ℂ) - 1) * (x : ℂ)) := by
            push_cast [Complex.ofReal_exp]; ring
          rw [hcast]
          have h0 : Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
              Complex.exp (-((c : ℂ) - 1) * (x : ℂ)) = Complex.exp (-(s - 1) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp only [s]; push_cast; ring
          have h1 : Complex.exp (-(s - 1) * (x : ℂ)) * Complex.exp (-(x : ℂ)) =
              Complex.exp (-s * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
          have h2 : Complex.exp (-(s - 1) * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 2 =
              Complex.exp (-(s + 1) * (x : ℂ)) := by
            rw [sq, ← mul_assoc, h1, ← Complex.exp_add]; congr 1; ring
          have h3 : Complex.exp (-(s - 1) * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 3 =
              Complex.exp (-(s + 2) * (x : ℂ)) := by
            rw [pow_succ, ← mul_assoc, h2, ← Complex.exp_add]; congr 1; ring
          calc Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
                ((1 / 6 : ℂ) * (1 - Complex.exp (-(x : ℂ))) ^ 3 * Complex.exp (-((c : ℂ) - 1) * (x : ℂ)))
              = (1 / 6 : ℂ) * (Complex.exp (((-2 * Real.pi * (x * w) : ℝ) : ℂ) * I) *
                  Complex.exp (-((c : ℂ) - 1) * (x : ℂ))) * (1 - Complex.exp (-(x : ℂ))) ^ 3 := by ring
            _ = (1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ)) -
                  (1 / 2 : ℂ) * (Complex.exp (-(s - 1) * (x : ℂ)) * Complex.exp (-(x : ℂ))) +
                  (1 / 2 : ℂ) * (Complex.exp (-(s - 1) * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 2) -
                  (1 / 6 : ℂ) * (Complex.exp (-(s - 1) * (x : ℂ)) * (Complex.exp (-(x : ℂ))) ^ 3) := by
                rw [h0]; ring
            _ = _ := by rw [h1, h2, h3]
        · have hxneg : ¬ (0 ≤ x) := by
            intro hle; exact hx (lt_of_le_of_ne hle (Ne.symm hx0))
          simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), g, hxneg, ↓reduceIte, smul_zero]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioi]
    rw [hsplit]
    have hi0 : IntegrableOn (fun x : ℝ => Complex.exp (-(s - 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi1 : IntegrableOn (fun x : ℝ => Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi2 : IntegrableOn (fun x : ℝ => Complex.exp (-(s + 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi3 : IntegrableOn (fun x : ℝ => Complex.exp (-(s + 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0
    have hi0' : IntegrableOn (fun x : ℝ => (1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi0.const_mul (1 / 6 : ℂ)
    have hi1' : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi1.const_mul (1 / 2 : ℂ)
    have hi2' : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * Complex.exp (-(s + 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi2.const_mul (1 / 2 : ℂ)
    have hi3' : IntegrableOn (fun x : ℝ => (1 / 6 : ℂ) * Complex.exp (-(s + 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hi3.const_mul (1 / 6 : ℂ)
    have hi01 : IntegrableOn (fun x : ℝ => (1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ)) -
        (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) := hi0'.sub hi1'
    have hi012 : IntegrableOn (fun x : ℝ => (1 / 6 : ℂ) * Complex.exp (-(s - 1) * (x : ℂ)) -
        (1 / 2 : ℂ) * Complex.exp (-s * (x : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-(s + 1) * (x : ℂ))) (Set.Ioi (0 : ℝ)) := hi01.add hi2'
    rw [integral_sub hi012 hi3', integral_add hi01 hi2', integral_sub hi0' hi1',
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp [hs_re]; linarith) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hs1_eq : (c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I = s + 1 := by dsimp only [s]; ring
    have hs2_eq : (c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I = s + 2 := by dsimp only [s]; ring
    rw [hs1_eq, hs2_eq]
    field_simp [hsm1_ne, hs0_ne, hs1_ne, hs2_ne]
    ring
  have hFg_int : Integrable (𝓕 g) := by
    have hdom : Integrable (fun w : ℝ => (1 / (c - 1) ^ 2) * ((1 : ℝ) / ((c - 1) ^ 2 + (2 * Real.pi * w) ^ 2))) := by
      have hbase := (integrable_inv_cube_shift hc1).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
      exact hbase.const_mul (1 / (c - 1) ^ 2)
    have hcont : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg_int
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [hFg w, norm_div, norm_one, norm_mul, norm_mul, norm_mul]
    set t : ℝ := 2 * Real.pi * w
    have hnm1 : Real.sqrt ((c - 1) ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I - 1‖ ^ 2 = (c - 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn0 : Real.sqrt ((c - 1) ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      calc Real.sqrt ((c - 1) ^ 2 + t ^ 2) ≤ Real.sqrt (c ^ 2 + t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖(c : ℂ) + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn1 : c - 1 ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + 1 + (t : ℂ) * I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      rw [abs_of_nonneg (by linarith)] at this; linarith
    have hn2 : c - 1 ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      have h2re : ((2 : ℂ)).re = 2 := by norm_num
      rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
    have hprod_ge : ((c - 1) ^ 2 + t ^ 2) * (c - 1) ^ 2 ≤
        ‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
          ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have h12 : (c - 1) ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ := by
        calc (c - 1) ^ 2 + t ^ 2 = Real.sqrt ((c - 1) ^ 2 + t ^ 2) * Real.sqrt ((c - 1) ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ :=
              mul_le_mul hnm1 hn0 (Real.sqrt_nonneg _) (norm_nonneg _)
      have h34 : (c - 1) ^ 2 ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        rw [sq]; exact mul_le_mul hn1 hn2 hc1.le (norm_nonneg _)
      have hmul := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith
    have hpos : 0 < ((c - 1) ^ 2 + t ^ 2) * (c - 1) ^ 2 := by positivity
    have ht_eq : (2 * (Real.pi : ℂ) * (w : ℂ)) = (t : ℂ) := by
      dsimp only [t]; push_cast; ring
    simp only [ht_eq]
    calc 1 / (‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
          ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖)
        ≤ 1 / (((c - 1) ^ 2 + t ^ 2) * (c - 1) ^ 2) := one_div_le_one_div_of_le hpos hprod_ge
      _ = (1 / (c - 1) ^ 2) * (1 / ((c - 1) ^ 2 + t ^ 2)) := by
          field_simp [hc1.ne', (show (c - 1) ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (Real.log X)
  rw [Real.fourierInv_eq'] at hinv
  have hinner2 : ∀ w : ℝ, inner ℝ w (Real.log X) = w * Real.log X := fun w => by simp [mul_comm]
  simp_rw [hinner2, hFg, smul_eq_mul] at hinv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (((t * Real.log X : ℝ) : ℂ) * I) *
      ((1 : ℂ) / ((((c : ℂ) + (t : ℂ) * I) - 1) * ((c : ℂ) + (t : ℂ) * I) *
        ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))))
    (2 * Real.pi)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi_pos)] at hsub
  have hsub' : (∫ w : ℝ, Complex.exp (((2 * Real.pi * (w * Real.log X) : ℝ) : ℂ) * I) *
      ((1 : ℂ) / ((((c : ℂ) + (2 * Real.pi * w : ℂ) * I) - 1) *
        ((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
        ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, Complex.exp (((t * Real.log X : ℝ) : ℂ) * I) *
          ((1 : ℂ) / ((((c : ℂ) + (t : ℂ) * I) - 1) * ((c : ℂ) + (t : ℂ) * I) *
            ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))) := by
    have heq1 : (fun w : ℝ => Complex.exp (((2 * Real.pi * (w * Real.log X) : ℝ) : ℂ) * I) *
        ((1 : ℂ) / ((((c : ℂ) + (2 * Real.pi * w : ℂ) * I) - 1) *
          ((c : ℂ) + (2 * Real.pi * w : ℂ) * I) *
          ((c : ℂ) + 1 + (2 * Real.pi * w : ℂ) * I) *
          ((c : ℂ) + 2 + (2 * Real.pi * w : ℂ) * I)))) =
        (fun w : ℝ => Complex.exp (((2 * Real.pi * w * Real.log X : ℝ) : ℂ) * I) *
          ((1 : ℂ) / ((((c : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) - 1) *
            ((c : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) *
            ((c : ℂ) + 1 + ((2 * Real.pi * w : ℝ) : ℂ) * I) *
            ((c : ℂ) + 2 + ((2 * Real.pi * w : ℝ) : ℂ) * I)))) := by
      ext w; congr 2 <;> push_cast <;> ring
    rw [heq1, hsub, Complex.real_smul]; simp [one_div]
  rw [hsub'] at hinv
  have hX_cpow : ∀ t : ℝ, (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) =
      Complex.exp ((((c + 2) * Real.log X : ℝ) : ℂ)) * Complex.exp (((t * Real.log X : ℝ) : ℂ) * I) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hX_pos.ne'), ← Complex.ofReal_log hX_pos.le,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmul_int : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
      Complex.exp ((((c + 2) * Real.log X : ℝ) : ℂ)) * g (Real.log X) := by
    rw [← hinv]
    have hcongr : (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) =
        (fun t : ℝ => Complex.exp ((((c + 2) * Real.log X : ℝ) : ℂ)) *
          (Complex.exp (((t * Real.log X : ℝ) : ℂ) * I) *
            ((1 : ℂ) / ((((c : ℂ) + (t : ℂ) * I) - 1) * ((c : ℂ) + (t : ℂ) * I) *
              ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))))) := by
      ext t; rw [hX_cpow t]; ring
    rw [hcongr, integral_const_mul]; ring
  rw [hmul_int]
  dsimp only [g]
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  simp only [hlog_nn, ↓reduceIte]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  have h1 : Real.exp ((c + 2) * Real.log X) * Real.exp (-(c - 1) * Real.log X) = X ^ 3 := by
    rw [← Real.exp_add]
    have hex : (c + 2) * Real.log X + -(c - 1) * Real.log X = 3 * Real.log X := by ring
    rw [hex, show (3 : ℝ) * Real.log X = ((3 : ℕ) : ℝ) * Real.log X by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos hX_pos 3)]
  have h2 : Real.exp (-Real.log X) = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX_pos]
  rw [h2]
  calc Real.exp ((c + 2) * Real.log X) * (1 / 6 * (1 - X⁻¹) ^ 3 * Real.exp (-(c - 1) * Real.log X))
      = 1 / 6 * (1 - X⁻¹) ^ 3 * (Real.exp ((c + 2) * Real.log X) * Real.exp (-(c - 1) * Real.log X)) := by ring
    _ = 1 / 6 * (1 - X⁻¹) ^ 3 * X ^ 3 := by rw [h1]
    _ = (X - 1) ^ 3 / 6 := by field_simp [hX_pos.ne']

/-- Second Riesz mean of `rayTheta`: `R_2(X; χ, j, k) = (1/2) * ∑_{1 ≤ n ≤ X} b(n) (X - n)^2`. -/
def rayRiesz2 {M : ℕ} (χ : RayChar M) (j k : ℤ) (X : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (((X - (n : ℝ)) : ℝ) : ℂ) ^ 2

/-- Integral representation of `rayRiesz2` on any vertical line `Re(s) = c > 1`. -/
lemma rayRiesz2_eq_integral {M : ℕ} (χ : RayChar M) (j k : ℤ) {c X : ℝ} (hc : 1 < c) (hX : 1 ≤ X) :
    rayRiesz2 χ j k X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I) *
          ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
              ((c : ℂ) + 2 + (t : ℂ) * I)))) := by
  have hc_pos : 0 < c := by linarith
  have hX_pos : 0 < X := by linarith
  let K : ℝ → ℂ := fun t =>
    (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))
  let F : ℕ → ℝ → ℂ := fun n t =>
    (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) * K t
  have hK_norm : ∀ t : ℝ, ‖K t‖ ≤ X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2)) := by
    intro t
    dsimp only [K]
    have hnum : ‖(X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)‖ = X ^ (c + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simp
    rw [norm_div, norm_mul, norm_mul, hnum]
    have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      have h2re : ((2 : ℂ)).re = 2 := by norm_num
      rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
    have hprod : (c ^ 2 + t ^ 2) * c ≤
        ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
      have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
              mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
      exact mul_le_mul h12 hn2 hc_pos.le (by positivity)
    have hpos : 0 < (c ^ 2 + t ^ 2) * c := by positivity
    calc X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖)
        ≤ X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) hpos hprod
      _ = X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2)) := by
          field_simp [hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hK_cont : Continuous K := by
    dsimp only [K]
    have hti : Continuous (fun t : ℝ => (t : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_id).mul continuous_const
    have hnum_c : Continuous (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) :=
      Continuous.const_cpow ((continuous_const.add hti).add continuous_const) (Or.inl (by exact_mod_cast hX_pos.ne'))
    have hden_c : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)) :=
      ((continuous_const.add hti).mul (continuous_const.add hti)).mul (continuous_const.add hti)
    refine hnum_c.div hden_c fun t => ?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp only [F, rayPrimeCoeff_zero, zero_mul, zero_div]
      exact continuous_const.aestronglyMeasurable
    · have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hcont : Continuous (F n) := by
        dsimp only [F]
        refine (continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)) fun t =>
          Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)).mul hK_cont
      exact hcont.aestronglyMeasurable
  have hcoeff_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) *
        (X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2))) := by
    intro n t
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [F, rayPrimeCoeff_zero, primeIdealNormCount_zero]
      · simp [F, rayPrimeCoeff_one, primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      dsimp only [F]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
      rw [hre, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      have h1 : ‖rayPrimeCoeff χ j k n‖ * Real.log (n : ℝ) * (n : ℝ) ^ (-c) ≤
          (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) := by
        gcongr; exact norm_rayPrimeCoeff_le χ j k n
      exact mul_le_mul h1 (hK_norm t) (norm_nonneg _) (by positivity)
  have hint_base : Integrable (fun t : ℝ => X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2))) :=
    (integrable_inv_cube_shift hc_pos).const_mul (X ^ (c + 2) / c)
  have hsum_dom : Summable (fun n : ℕ =>
      ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) *
        (∫ t : ℝ, X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2)))) :=
    (summable_primeIdealNormCount_log_rpow hc).mul_right _
  have htsum_int : ∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ≠ ⊤ := by
    have hle_each : ∀ n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ≤
        ENNReal.ofReal (((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) *
          (∫ t : ℝ, X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2)))) := by
      intro n
      have hnn : 0 ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) := by
        by_cases hn0 : n = 0
        · subst hn0; simp [primeIdealNormCount_zero]
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hdom_n := hint_base.const_mul ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c))
      have hFn_int : Integrable (F n) :=
        hdom_n.mono' (hF_meas n) (Filter.Eventually.of_forall (hcoeff_norm n))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hFn_int]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_const_mul]
      exact integral_mono hFn_int.norm hdom_n (hcoeff_norm n)
    have hne : ∑' n : ℕ, ENNReal.ofReal (((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) *
        (∫ t : ℝ, X ^ (c + 2) / c * (1 / (c ^ 2 + t ^ 2)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        by_cases hn0 : n = 0
        · subst hn0; simp [primeIdealNormCount_zero]
        · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (integral_nonneg fun t => by positivity)) hsum_dom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum hle_each)
  have hpointwise : ∀ t : ℝ, rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I) * K t = ∑' n : ℕ, F n t := by
    intro t
    unfold rayPrimeDirichlet
    rw [← tsum_mul_right]
  simp_rw [show (fun t : ℝ => rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I) *
      ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))) =
      (fun t : ℝ => ∑' n : ℕ, F n t) from funext hpointwise]
  rw [MeasureTheory.integral_tsum hF_meas htsum_int, ← tsum_mul_left]
  -- Evaluate each term `n` using `riesz2_mellin_integral`
  have hterm : ∀ n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F n t) =
      if 1 ≤ n ∧ n ≤ ⌊X⌋₊ then
        (1 / 2 : ℂ) * (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (((X - (n : ℝ)) : ℝ) : ℂ) ^ 2)
      else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [F, rayPrimeCoeff_zero]
    · have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hu_pos : 0 < X / (n : ℝ) := div_pos hX_pos hn_pos
      have hFn_rew : (fun t : ℝ => F n t) = (fun t : ℝ =>
          (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (X : ℂ) ^ 2) *
            (((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
                ((c : ℂ) + 2 + (t : ℂ) * I)))) := by
        ext t
        dsimp only [F, K]
        have hcp1 : (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) =
            (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * (X : ℂ) ^ 2 := by
          rw [Complex.cpow_add _ _ (by exact_mod_cast hX_pos.ne')]; norm_cast
        have hcp2 : ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
            (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu_pos.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hX_pos.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.exp_sub]
          congr 1
          rw [← Complex.ofReal_log hu_pos.le, ← Complex.ofReal_log hX_pos.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
            Real.log_div hX_pos.ne' hn_pos.ne']
          push_cast; ring
        rw [hcp1, hcp2]; ring
      rw [hFn_rew, integral_const_mul]
      have hmel := riesz2_mellin_integral hc_pos hu_pos
      have h1le_iff : (1 : ℝ) ≤ X / (n : ℝ) ↔ n ≤ ⌊X⌋₊ := by
        rw [one_le_div hn_pos, Nat.le_floor_iff hX_pos.le]
      calc ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (X : ℂ) ^ 2) *
              ∫ t : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
                  ((c : ℂ) + 2 + (t : ℂ) * I)))
          = (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (X : ℂ) ^ 2) *
              (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ∫ t : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) *
                    ((c : ℂ) + 2 + (t : ℂ) * I))) := by ring
        _ = (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (X : ℂ) ^ 2) *
              (if 1 ≤ X / (n : ℝ) then ((1 / 2 * (1 - (X / (n : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) else 0) := by
            rw [hmel]
        _ = if 1 ≤ n ∧ n ≤ ⌊X⌋₊ then
              (1 / 2 : ℂ) * (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (((X - (n : ℝ)) : ℝ) : ℂ) ^ 2)
            else 0 := by
            by_cases hle : n ≤ ⌊X⌋₊
            · have h1le : (1 : ℝ) ≤ X / (n : ℝ) := h1le_iff.mpr hle
              simp only [h1le, hn1, hle, and_self, ↓reduceIte]
              have halg : (X : ℂ) ^ 2 * ((1 / 2 * (1 - (X / (n : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) =
                  (1 / 2 : ℂ) * (((X - (n : ℝ)) : ℝ) : ℂ) ^ 2 := by
                have hr : X ^ 2 * (1 / 2 * (1 - (X / (n : ℝ))⁻¹) ^ 2) = 1 / 2 * (X - (n : ℝ)) ^ 2 := by
                  field_simp [hX_pos.ne', hn_pos.ne']
                have hc_eq := congrArg Complex.ofReal hr
                simpa [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div] using hc_eq
              calc rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (X : ℂ) ^ 2 *
                    ((1 / 2 * (1 - (X / (n : ℝ))⁻¹) ^ 2 : ℝ) : ℂ)
                  = rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) *
                      ((X : ℂ) ^ 2 * ((1 / 2 * (1 - (X / (n : ℝ))⁻¹) ^ 2 : ℝ) : ℂ)) := by ring
                _ = rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) *
                      ((1 / 2 : ℂ) * (((X - (n : ℝ)) : ℝ) : ℂ) ^ 2) := by rw [halg]
                _ = _ := by ring
            · have hnot : ¬ ((1 : ℝ) ≤ X / (n : ℝ)) := by rwa [h1le_iff]
              simp only [hnot, hle, and_false, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => by
    have : ¬ (1 ≤ n ∧ n ≤ ⌊X⌋₊) := by simpa [Finset.mem_Icc] using hn
    simp [this])]
  unfold rayRiesz2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmem := Finset.mem_Icc.mp hn
  simp [hmem.1, hmem.2]

/-! ### 2. Holomorphic Regularized Prime Extension & Uniform Bounds -/

/-- Absolute uniform bound on `rayLogDerivDiff χ j k s` for `Re(s) >= 3/4`. -/
lemma norm_rayLogDerivDiff_le_const :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (s : ℂ),
      (3 : ℝ) / 4 ≤ s.re → ‖rayLogDerivDiff χ j k s‖ ≤ C_D := by
  set c0 : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have hlt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hdom : Summable (fun n : ℕ =>
      (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_primeIdealNormCount_log_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (1 / c0)
  refine ⟨(∑' n : ℕ, (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)))) + 1, by
    have hnn : 0 ≤ ∑' n : ℕ, (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_nonneg fun n => by
      by_cases hn0 : n = 0
      · subst hn0; simp [primeIdealNormCount_zero]
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    linarith, fun M χ j k s hs => ?_⟩
  unfold rayLogDerivDiff
  have hterm : ∀ n : ℕ,
      ‖∑ p ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
          ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖ ≤
      (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [primeIdealNormFinset_zero, primeIdealNormCount_zero]
      · simp [primeIdealNormFinset_one, primeIdealNormCount_one]
    · have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      have hpow_le : (n : ℝ) ^ (-(2 * s.re)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
      calc ‖∑ p ∈ primeIdealNormFinset n,
            (rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
              ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖
          ≤ ∑ p ∈ primeIdealNormFinset n,
            ‖(rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
              ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ primeIdealNormFinset n,
            (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_div, norm_mul, norm_mul, sq, norm_mul, ← sq, Complex.norm_real,
              Real.norm_of_nonneg hlog_nn, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hpsi2 : ‖rayGrossenchar χ j k p‖ ^ 2 ≤ 1 := by
              nlinarith [norm_rayGrossenchar_le_one χ j k p, norm_nonneg (rayGrossenchar χ j k p)]
            have hnum : ‖rayGrossenchar χ j k p‖ ^ 2 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
            have hden_ge : c0 * (n : ℝ) ^ s.re ≤ ‖(n : ℂ) ^ s - rayGrossenchar χ j k p‖ := by
              have hrev := norm_sub_norm_le ((n : ℂ) ^ s) (rayGrossenchar χ j k p)
              have hn_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
                rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
              rw [hn_norm] at hrev
              have hpow_ge : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ s.re :=
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs).trans
                  (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn2) (by linarith))
              have h1_le' : (1 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ s.re := by
                have hmul : (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (2 : ℝ) ^ (3 / 4 : ℝ) = 1 := by
                  rw [← Real.rpow_add (by norm_num)]; simp
                calc (1 : ℝ) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (2 : ℝ) ^ (3 / 4 : ℝ) := hmul.symm
                  _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ s.re :=
                      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
              dsimp only [c0]; linarith [norm_rayGrossenchar_le_one χ j k p]
            have hden_pos : 0 < c0 * (n : ℝ) ^ s.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
            have hprod_ge : (n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re) ≤
                (n : ℝ) ^ s.re * ‖(n : ℂ) ^ s - rayGrossenchar χ j k p‖ :=
              mul_le_mul_of_nonneg_left hden_ge (Real.rpow_nonneg hn_pos.le _)
            have hprod_pos : 0 < (n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re) :=
              mul_pos (Real.rpow_pos_of_pos hn_pos _) hden_pos
            have hrew : Real.log (n : ℝ) / ((n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re)) =
                (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by
              have hmul : (n : ℝ) ^ s.re * (n : ℝ) ^ s.re = (n : ℝ) ^ (2 * s.re) := by
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              rw [Real.rpow_neg hn_pos.le, ← hmul]
              field_simp [hc0_pos.ne', (Real.rpow_pos_of_pos hn_pos s.re).ne']
            calc ‖rayGrossenchar χ j k p‖ ^ 2 * Real.log (n : ℝ) /
                  ((n : ℝ) ^ s.re * ‖(n : ℂ) ^ s - rayGrossenchar χ j k p‖)
                ≤ Real.log (n : ℝ) / ((n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re)) :=
                  div_le_div₀ hlog_nn hnum hprod_pos hprod_ge
              _ = (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := hrew
              _ ≤ (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
  have hsn : Summable (fun n : ℕ =>
      ‖∑ p ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
          ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  calc ‖∑' n : ℕ, ∑ p ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
          ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖
      ≤ ∑' n : ℕ, ‖∑ p ∈ primeIdealNormFinset n,
          (rayGrossenchar χ j k p) ^ 2 * (Real.log (n : ℝ) : ℂ) /
            ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k p))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hsn.tsum_le_tsum hterm hdom
    _ ≤ _ := by linarith

/-- Regularized product `(s - 1) * L(s; χ, 0, 0)` for trivial `χ`, holomorphic on `{Re(s) > 2/3}`. -/
private def quantTrivProd {M : ℕ} (χ : RayChar M) (w : ℂ) : ℂ :=
  if w = 1 then (rayPrincipalResidue M : ℂ) else (w - 1) * rayHeckeLExt χ 0 0 w

private lemma differentiableOn_quantTrivProd {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (htriv : ¬ χ.isNontrivial) :
    DifferentiableOn ℂ (quantTrivProd χ) {w : ℂ | (2 : ℝ) / 3 < w.re} := by
  have hg_diff_ne1 : DifferentiableOn ℂ (quantTrivProd χ) ({w : ℂ | (2 : ℝ) / 3 < w.re} \ {1}) := by
    intro w hw
    have hw1 : w ≠ 1 := by simpa using hw.2
    have hev : quantTrivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
      simp only [quantTrivProd, hz, ↓reduceIte]
    have hd : DifferentiableAt ℂ (fun z => (z - 1) * rayHeckeLExt χ 0 0 z) w :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_rayHeckeLExt hM χ 0 0 hw.1 hw1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_cont1 : ContinuousAt (quantTrivProd χ) 1 := by
    have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one
    have hrem_cont : ContinuousAt (rayHeckeLRemainder χ 0 0) 1 :=
      ((differentiableOn_rayHeckeLRemainder hM χ 0 0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt
    have hlim_rem : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hsub : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
      have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w)
          (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * rayHeckeLRemainder χ 0 0 1)) :=
        (hsub.mul hrem_cont).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have heq : quantTrivProd χ =ᶠ[𝓝[≠] (1 : ℂ)] fun w =>
        (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) + (w - 1) * rayHeckeLRemainder χ 0 0 w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
      simp only [quantTrivProd, hw', ↓reduceIte, rayHeckeLExt, hnot]; ring
    have ht := (hlim_zeta.const_mul (rayPrincipalResidue M : ℂ)).add hlim_rem
    rw [mul_one, add_zero] at ht
    exact continuousAt_iff_punctured_nhds.mpr (by simpa [quantTrivProd] using ht.congr' heq.symm)
  have hball_sub : Metric.ball (1 : ℂ) (1 / 4) ⊆ {w : ℂ | (2 : ℝ) / 3 < w.re} := by
    intro w hw
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    have h2 : ‖w - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    change (2 : ℝ) / 3 < w.re; linarith [(abs_le.mp h1).1]
  have hg_diff1 : DifferentiableAt ℂ (quantTrivProd χ) 1 := by
    have h1 : DifferentiableOn ℂ (quantTrivProd χ) (Metric.ball (1 : ℂ) (1 / 4) \ {1}) :=
      hg_diff_ne1.mono fun w hw => ⟨hball_sub hw.1, hw.2⟩
    have hlo : (fun w : ℂ => quantTrivProd χ w - quantTrivProd χ 1) =o[𝓝[≠] (1 : ℂ)] fun w => (w - 1)⁻¹ := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw hinv
        exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)
      · have hlim : Tendsto (fun w : ℂ => (w - 1) * (quantTrivProd χ w - quantTrivProd χ 1)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
          have hsub1 : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
          have hsub2 : ContinuousAt (fun w : ℂ => quantTrivProd χ w - quantTrivProd χ 1) 1 := hg_cont1.sub continuousAt_const
          have h2 : Tendsto (fun w : ℂ => (w - 1) * (quantTrivProd χ w - quantTrivProd χ 1)) (𝓝[≠] (1 : ℂ))
              (𝓝 (((1 : ℂ) - 1) * (quantTrivProd χ 1 - quantTrivProd χ 1))) :=
            (hsub1.mul hsub2).tendsto.mono_left nhdsWithin_le_nhds
          simpa using h2
        exact hlim.congr fun w => by rw [div_inv_eq_mul, mul_comm]
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))) h1 hlo
    have heq_upd : Function.update (quantTrivProd χ) 1 (limUnder (𝓝[≠] 1) (quantTrivProd χ)) = quantTrivProd χ := by
      ext w; by_cases hw : w = 1
      · subst hw; rw [Function.update_self]; exact (continuousAt_iff_punctured_nhds.mp hg_cont1).limUnder_eq
      · rw [Function.update_of_ne hw]
    rw [heq_upd] at hupd
    exact hupd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  intro w hw
  by_cases hw1 : w = 1
  · subst hw1; exact hg_diff1.differentiableWithinAt
  · exact (hg_diff_ne1 w ⟨hw, hw1⟩).differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds ⟨hw, hw1⟩) |>.differentiableWithinAt

/-- Regularized prime-Dirichlet extension `Phi_reg(s; χ, j, k)`:
    equals `rayPrimeDirichlet χ j k s` for nontrivial `(χ, j, k)` on `{Re(s) > 1}`,
    and equals `rayPrimeDirichlet χ 0 0 s - 1 / (s - 1)` for trivial `(χ, 0, 0)` on `{Re(s) > 1}`. -/
def rayPrimeReg {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then
    -(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s) - rayLogDerivDiff χ j k s
  else
    -(deriv (quantTrivProd χ) s / quantTrivProd χ s) - rayLogDerivDiff χ 0 0 s

lemma rayPrimeReg_eq_on_re_gt_one {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    rayPrimeReg χ j k s =
      if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then rayPrimeDirichlet χ j k s
      else rayPrimeDirichlet χ 0 0 s - 1 / (s - 1) := by
  unfold rayPrimeReg
  have hev : rayHeckeLExt χ j k =ᶠ[𝓝 s] rayHeckeL χ j k := by
    have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact rayHeckeLExt_eq_of_re_gt_one hM χ j k hz
  have hval : rayHeckeLExt χ j k s = rayHeckeL χ j k s := rayHeckeLExt_eq_of_re_gt_one hM χ j k hs
  have hder : deriv (rayHeckeLExt χ j k) s = deriv (rayHeckeL χ j k) s := hev.deriv_eq
  have hneg := neg_log_deriv_rayHeckeL χ j k hs
  split_ifs with hnt
  · rw [hder, hval]
    have h1 : -(deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s) =
        -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s := by ring
    rw [h1, hneg]; ring
  · have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
    have hev_tp : quantTrivProd χ =ᶠ[𝓝 s] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      simp only [quantTrivProd, hz, ↓reduceIte]
    have hL_diff : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) s :=
      differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hs1
    have hL_ne : rayHeckeLExt χ 0 0 s ≠ 0 := by
      rw [hval]; exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hs
    have hder_tp : HasDerivAt (quantTrivProd χ)
        (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) s := by
      have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const (1 : ℂ)
      have hmul := hd1.mul hL_diff.hasDerivAt
      simpa [one_mul] using hmul.congr_of_eventuallyEq hev_tp
    rw [hder_tp.deriv]
    have hval_tp : quantTrivProd χ s = (s - 1) * rayHeckeLExt χ 0 0 s := by
      simp only [quantTrivProd, hs1, ↓reduceIte]
    rw [hval_tp]
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hdiv : (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) /
        ((s - 1) * rayHeckeLExt χ 0 0 s) =
        1 / (s - 1) + deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s := by
      field_simp [hsm1, hL_ne]
    rw [hdiv, hder, hval]
    have h1 : -(1 / (s - 1) + deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s) =
        (-deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s) - 1 / (s - 1) := by ring
    rw [h1, hneg]; ring

/-- Uniform holomorphicity and `O_M((log H)^2)` bound for `rayPrimeReg` on the zero-free region. -/
theorem rayPrimeReg_holo_and_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ (c_M C_M : ℝ), 0 < c_M ∧ c_M ≤ 1 / 64 ∧ 0 < C_M ∧
      ∀ (χ : RayChar M) (j k : ℤ),
        (∀ s : ℂ, 1 - c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ s.re → s.re ≤ 2 →
          DifferentiableAt ℂ (rayPrimeReg χ j k) s ∧
          ‖rayPrimeReg χ j k s‖ ≤ C_M * (Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) ^ 2) := by
  obtain ⟨c_zf, hczf_pos, hczf_le32, hzf⟩ := rayHeckeLExt_zero_free_region hM
  obtain ⟨c_ld, C_ld, hcld_pos, hcld_le64, hCld_pos, hld_nt, hld_tr⟩ := norm_logDeriv_rayHeckeLExt_le hM
  obtain ⟨C_D, hCD_pos, hCD⟩ := norm_rayLogDerivDiff_le_const
  set c_M : ℝ := min c_ld (c_zf / 2)
  have hcM_pos : 0 < c_M := lt_min hcld_pos (by linarith)
  have hcM_le64 : c_M ≤ 1 / 64 := le_trans (min_le_left _ _) hcld_le64
  have hcM_le_ld : c_M ≤ c_ld := min_le_left _ _
  have hcM_le_zf2 : c_M ≤ c_zf / 2 := min_le_right _ _
  refine ⟨c_M, C_ld + C_D, hcM_pos, hcM_le64, by linarith, fun χ j k s hs_lo hs_hi => ?_⟩
  set H : ℝ := (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4
  have hH_ge4 : 4 ≤ H := by
    dsimp only [H]
    have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
    linarith [abs_nonneg s.im]
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have hexp : Real.exp 1 ≤ H := (Real.exp_one_lt_d9.le).trans (by linarith)
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hs_ge34 : (3 : ℝ) / 4 ≤ s.re := by
    have hdiv : c_M / Real.log H ≤ 1 / 64 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hD_diff : DifferentiableAt ℂ (rayLogDerivDiff χ j k) s :=
    (differentiableOn_rayLogDerivDiff χ j k).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) / 2 < s.re by linarith))
  have hD_bnd : ‖rayLogDerivDiff χ j k s‖ ≤ C_D := hCD M χ j k s hs_ge34
  have hlogH_sq_ge1 : 1 ≤ (Real.log H) ^ 2 := by nlinarith
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · have hreg_eq : rayPrimeReg χ j k = fun w =>
        -(deriv (rayHeckeLExt χ j k) w / rayHeckeLExt χ j k w) - rayLogDerivDiff χ j k w := by
      funext w; unfold rayPrimeReg; exact if_pos hnt
    rw [hreg_eq]
    have hL_diff_nbhd : DifferentiableOn ℂ (rayHeckeLExt χ j k) {w : ℂ | (2 : ℝ) / 3 < w.re} :=
      fun w hw => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt hw).differentiableWithinAt
    have hL_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_ana : AnalyticAt ℂ (rayHeckeLExt χ j k) s :=
      hL_diff_nbhd.analyticAt (hL_open.mem_nhds (show (2 : ℝ) / 3 < s.re by linarith))
    have hL_ne : rayHeckeLExt χ j k s ≠ 0 :=
      hzf χ j k s (by rcases hnt with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        (by
          have h1 : c_M / Real.log H ≤ c_zf / Real.log H :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          change 1 - c_zf / Real.log H ≤ s.re; linarith) hs_hi
    have hdiff : DifferentiableAt ℂ (fun w => -(deriv (rayHeckeLExt χ j k) w / rayHeckeLExt χ j k w) -
        rayLogDerivDiff χ j k w) s :=
      (((hL_ana.deriv.differentiableAt).div hL_ana.differentiableAt hL_ne).neg).sub hD_diff
    have hld := hld_nt χ j k s hnt (by
      have h1 : c_M / Real.log H ≤ c_ld / Real.log H :=
        div_le_div_of_nonneg_right hcM_le_ld (by linarith)
      change 1 - c_ld / Real.log H ≤ s.re; linarith) hs_hi
    refine ⟨hdiff, ?_⟩
    calc ‖-(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s) - rayLogDerivDiff χ j k s‖
        ≤ ‖-(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s)‖ + ‖rayLogDerivDiff χ j k s‖ :=
          norm_sub_le _ _
      _ = ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ + ‖rayLogDerivDiff χ j k s‖ := by
          rw [norm_neg]
      _ ≤ C_ld * (Real.log H) ^ 2 + C_D := add_le_add hld hD_bnd
      _ ≤ (C_ld + C_D) * (Real.log H) ^ 2 := by nlinarith
  · have htriv : ¬ χ.isNontrivial := fun h => hnt (Or.inl h)
    have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    have hH_eq : H = |s.im| + 4 := by dsimp only [H]; simp
    have hreg_eq : rayPrimeReg χ 0 0 = fun w =>
        -(deriv (quantTrivProd χ) w / quantTrivProd χ w) - rayLogDerivDiff χ 0 0 w := by
      funext w; unfold rayPrimeReg; exact if_neg hnt
    rw [hreg_eq]
    have htp_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have htp_ana : AnalyticAt ℂ (quantTrivProd χ) s :=
      (differentiableOn_quantTrivProd hM χ htriv).analyticAt (htp_open.mem_nhds (show (2 : ℝ) / 3 < s.re by linarith))
    have htp_ne : quantTrivProd χ s ≠ 0 := by
      by_cases hs1 : s = 1
      · subst hs1; simp only [quantTrivProd, ↓reduceIte]
        exact_mod_cast (rayPrincipalResidue_pos hM).ne'
      · simp only [quantTrivProd, hs1, ↓reduceIte]
        refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
        exact hzf χ 0 0 s (Or.inr (Or.inr hs1)) (by
          have h1 : c_M / Real.log H ≤ c_zf / Real.log H :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          change 1 - c_zf / Real.log H ≤ s.re; linarith) hs_hi
    have hdiff_ld : DifferentiableAt ℂ (fun w => deriv (quantTrivProd χ) w / quantTrivProd χ w) s :=
      htp_ana.deriv.differentiableAt.div htp_ana.differentiableAt htp_ne
    have hdiff : DifferentiableAt ℂ (fun w => -(deriv (quantTrivProd χ) w / quantTrivProd χ w) -
        rayLogDerivDiff χ 0 0 w) s := hdiff_ld.neg.sub hD_diff
    have hld_tp : ‖deriv (quantTrivProd χ) s / quantTrivProd χ s‖ ≤ C_ld * (Real.log H) ^ 2 := by
      by_cases hs1 : s = 1
      · -- At `s = 1`, deduce by continuity from `1 + 1/(n+2)`
        have htend_seq : Tendsto (fun n : ℕ => (1 : ℂ) + Complex.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 (1 : ℂ)) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h0c : Tendsto (fun n : ℕ => Complex.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 (0 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp h0
          simpa using (tendsto_const_nhds (x := (1 : ℂ))).add h0c
        have hcont_norm : ContinuousAt (fun w => ‖deriv (quantTrivProd χ) w / quantTrivProd χ w‖) 1 := by
          rw [← hs1]; exact hdiff_ld.continuousAt.norm
        have htend_val := hcont_norm.tendsto.comp htend_seq
        rw [hs1]
        refine le_of_tendsto htend_val (Filter.Eventually.of_forall fun n => ?_)
        dsimp only [Function.comp_apply]
        set w : ℂ := (1 : ℂ) + Complex.ofReal (1 / ((n : ℝ) + 2))
        have hw_ne1 : w ≠ 1 := by
          intro heq; have := congrArg Complex.re heq
          simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hw_im : w.im = 0 := by simp [w]
        have hw_re_gt : 1 < w.re := by
          simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hw_re_le : w.re ≤ 2 := by
          simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re]
          have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hev_w : quantTrivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
          filter_upwards [isOpen_ne.mem_nhds hw_ne1] with z hz; simp only [quantTrivProd, hz, ↓reduceIte]
        have hL_dw : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) w :=
          differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hw_ne1
        have hL_new : rayHeckeLExt χ 0 0 w ≠ 0 := by
          rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hw_re_gt]
          exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hw_re_gt
        have hder_w : HasDerivAt (quantTrivProd χ)
            (rayHeckeLExt χ 0 0 w + (w - 1) * deriv (rayHeckeLExt χ 0 0) w) w := by
          have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 w := (hasDerivAt_id w).sub_const (1 : ℂ)
          simpa [one_mul] using (hd1.mul hL_dw.hasDerivAt).congr_of_eventuallyEq hev_w
        have hval_w : quantTrivProd χ w = (w - 1) * rayHeckeLExt χ 0 0 w := by
          simp only [quantTrivProd, hw_ne1, ↓reduceIte]
        have heq_w : deriv (quantTrivProd χ) w / quantTrivProd χ w =
            deriv (rayHeckeLExt χ 0 0) w / rayHeckeLExt χ 0 0 w + 1 / (w - 1) := by
          rw [hder_w.deriv, hval_w]
          have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
          field_simp [hwm1, hL_new]; ring
        rw [heq_w]
        have hbnd_w := hld_tr χ w htriv hw_ne1 (by
          have hpos : 0 < c_ld / Real.log (|w.im| + 4) := by
            rw [hw_im]; exact div_pos hcld_pos (Real.log_pos (by norm_num))
          linarith) hw_re_le
        have hH1 : H = |w.im| + 4 := by rw [hH_eq, hs1, hw_im]; simp
        simpa [← hH1] using hbnd_w
      · have hev_s : quantTrivProd χ =ᶠ[𝓝 s] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
          filter_upwards [isOpen_ne.mem_nhds hs1] with z hz; simp only [quantTrivProd, hz, ↓reduceIte]
        have hL_ds : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) s :=
          differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hs1
        have hL_nes : rayHeckeLExt χ 0 0 s ≠ 0 :=
          hzf χ 0 0 s (Or.inr (Or.inr hs1)) (by
            have h1 : c_M / Real.log H ≤ c_zf / Real.log H :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            change 1 - c_zf / Real.log H ≤ s.re; linarith) hs_hi
        have hder_s : HasDerivAt (quantTrivProd χ)
            (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) s := by
          have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const (1 : ℂ)
          simpa [one_mul] using (hd1.mul hL_ds.hasDerivAt).congr_of_eventuallyEq hev_s
        have hval_s : quantTrivProd χ s = (s - 1) * rayHeckeLExt χ 0 0 s := by
          simp only [quantTrivProd, hs1, ↓reduceIte]
        have heq_s : deriv (quantTrivProd χ) s / quantTrivProd χ s =
            deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1) := by
          rw [hder_s.deriv, hval_s]
          have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          field_simp [hsm1, hL_nes]; ring
        rw [heq_s]
        have hbnd_s := hld_tr χ s htriv hs1 (by
          rw [← hH_eq]
          have h1 : c_M / Real.log H ≤ c_ld / Real.log H :=
            div_le_div_of_nonneg_right hcM_le_ld (by linarith)
          linarith) hs_hi
        simpa [← hH_eq] using hbnd_s
    refine ⟨hdiff, ?_⟩
    calc ‖-(deriv (quantTrivProd χ) s / quantTrivProd χ s) - rayLogDerivDiff χ 0 0 s‖
        ≤ ‖-(deriv (quantTrivProd χ) s / quantTrivProd χ s)‖ + ‖rayLogDerivDiff χ 0 0 s‖ :=
          norm_sub_le _ _
      _ = ‖deriv (quantTrivProd χ) s / quantTrivProd χ s‖ + ‖rayLogDerivDiff χ 0 0 s‖ := by
          rw [norm_neg]
      _ ≤ C_ld * (Real.log H) ^ 2 + C_D := add_le_add hld_tp hD_bnd
      _ ≤ (C_ld + C_D) * (Real.log H) ^ 2 := by nlinarith


end

end HeathBrown2001
