import Mathlib

/-!
# Module 7K: Rectangle Newman Tauberian Theorem for Bounded Dirichlet Series

This module proves a self-contained, pure-Mathlib version of Newman's analytic Tauberian
theorem for Dirichlet series with bounded coefficients, using rectangular Cauchy contours
(avoiding semicircles and polar coordinates):

If `c : ℕ → ℂ` satisfies `c 0 = 0` and `‖c n‖ ≤ M` for all `n ≥ 1`, and for every `R ≥ 2`
there exists `δ ∈ (0, 1]` such that `g(z) = ∑_{n ≥ 1} c(n) / n^(1 + z)` extends
holomorphically to the closed rectangle `[-δ, R] × [-R, R]` with `g(0) = L`, then
  `∑_{1 ≤ n ≤ N} c(n) / n → L` as `N → ∞`.

Sections:
1. Rectangular boundary integral and Cauchy value formula with Newman kernel `1/z + z/R^2`.
2. Elementary kernel norms and Dirichlet tail / head integral-comparison bounds.
3. Contour deformation on `[-δ, R] × [-R, R]` and `[-R, -δ] × [-R, R]`, and main theorem.
-/

namespace HeathBrown2001

open Filter Topology Complex MeasureTheory

/-! ## Section 1: Rectangular Boundary Integral and Cauchy Formula at 0 -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around the rectangle `[a, b] × [c, d]`,
    matching `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (((∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I))) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Newman's rectangle kernel `K_R(z) = z⁻¹ + z / R^2`, vanishing at `z = ± i * R`. -/
noncomputable def newmanKernel (R : ℝ) (z : ℂ) : ℂ :=
  z⁻¹ + z / ((R : ℂ) ^ 2)

/-- Elementary trigonometry: `arctan x + arctan x⁻¹ = π / 2` for `x > 0`. -/
private lemma arctan_add_arctan_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.arctan u + Real.arctan u⁻¹) 0 t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ht0 : t ≠ 0 := ht_pos.ne'
    have h1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h3 : HasDerivAt (fun u : ℝ => Real.arctan u⁻¹) (1 / (1 + (t⁻¹) ^ 2) * -(t ^ 2)⁻¹) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan t⁻¹).comp t h2
    have hsum := h1.add h3
    convert hsum using 1
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hpos2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    field_simp [hpos, hpos2]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have heq : Real.arctan x + Real.arctan x⁻¹ = Real.arctan 1 + Real.arctan (1 : ℝ)⁻¹ := by linarith
  rw [heq]
  simp only [inv_one, Real.arctan_one]
  ring

/-- Helper: `∫ u in c..d, a / (a^2 + u^2) = arctan (d / a) - arctan (c / a)` for `a ≠ 0`. -/
private lemma integral_const_div_sq_add_sq {a : ℝ} (ha : a ≠ 0) (c d : ℝ) :
    (∫ u : ℝ in c..d, a / (a ^ 2 + u ^ 2)) = Real.arctan (d / a) - Real.arctan (c / a) := by
  have hderiv : ∀ u ∈ Set.uIcc c d,
      HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) u := by
      simpa using (hasDerivAt_id u).div_const a
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (1 / (1 + (u / a) ^ 2) * (1 / a)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (u / a)).comp u h1
    convert h2 using 1
    have hpos : a ^ 2 + u ^ 2 ≠ 0 :=
      ne_of_gt (by have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; linarith [sq_nonneg u])
    field_simp [ha, hpos]
  have hcont : ContinuousOn (fun u : ℝ => a / (a ^ 2 + u ^ 2)) (Set.uIcc c d) := by
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_pow 2)) (fun u _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < a ^ 2 + u ^ 2; have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; linarith [sq_nonneg u])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Helper: `∫ u in -R..R, u / (a^2 + u^2) = 0` for `a ≠ 0`. -/
private lemma integral_id_div_sq_add_sq_symm {a : ℝ} (ha : a ≠ 0) (R : ℝ) :
    (∫ u : ℝ in (-R)..R, u / (a ^ 2 + u ^ 2)) = 0 := by
  have hderiv : ∀ u ∈ Set.uIcc (-R) R,
      HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (a ^ 2 + t ^ 2))
        (u / (a ^ 2 + u ^ 2)) u := by
    intro u _
    have hpos : a ^ 2 + u ^ 2 ≠ 0 :=
      ne_of_gt (by have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; linarith [sq_nonneg u])
    have hinner : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * u) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact hsq.const_add (a ^ 2)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (a ^ 2 + t ^ 2)) ((a ^ 2 + u ^ 2)⁻¹ * (2 * u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hpos).comp u hinner
    have hmul := hlog.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    field_simp [hpos]
  have hcont : ContinuousOn (fun u : ℝ => u / (a ^ 2 + u ^ 2)) (Set.uIcc (-R) R) := by
    refine continuousOn_id.div (continuousOn_const.add (continuousOn_pow 2)) (fun u _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < a ^ 2 + u ^ 2; have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; linarith [sq_nonneg u])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsq : (-R) ^ 2 = R ^ 2 := by ring
  rw [hsq, sub_self]

/-- Helper: `∫ x in a..b, (x + y*I)⁻¹` evaluated explicitly when `y ≠ 0`. -/
private lemma integral_inv_horiz {y : ℝ} (hy : y ≠ 0) (a b : ℝ) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      (((1 / 2 : ℝ) * (Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) : ℝ) : ℂ) -
        ((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) * I := by
  have hsplit : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) - (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * I := by
    intro x
    have hpos : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
    have hne : ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact hy him
    have hdenom' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
    symm
    apply eq_inv_of_mul_eq_one_right
    push_cast
    have h1 : ((x : ℂ) + (y : ℂ) * I) *
        ((x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - (y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * I) =
        ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      field_simp [hdenom']
      linear_combination -((y : ℂ) ^ 2) * hI2
    rw [h1, div_self hdenom']
  have hre_cont : ContinuousOn (fun x : ℝ => x / (x ^ 2 + y ^ 2)) (Set.uIcc a b) := by
    refine continuousOn_id.div ((continuousOn_pow 2).add continuousOn_const) (fun x _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < x ^ 2 + y ^ 2; have : 0 < y ^ 2 := sq_pos_of_ne_zero hy; linarith [sq_nonneg x])
  have him_cont : ContinuousOn (fun x : ℝ => y / (x ^ 2 + y ^ 2)) (Set.uIcc a b) := by
    refine continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const) (fun x _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < x ^ 2 + y ^ 2; have : 0 < y ^ 2 := sq_pos_of_ne_zero hy; linarith [sq_nonneg x])
  have h1 : (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      (∫ x : ℝ in a..b, (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) -
        (∫ x : ℝ in a..b, (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * I) := by
    simp_rw [hsplit]
    exact intervalIntegral.integral_sub
      (Complex.continuous_ofReal.comp_continuousOn hre_cont).intervalIntegrable
      ((Complex.continuous_ofReal.comp_continuousOn him_cont).mul continuousOn_const).intervalIntegrable
  rw [h1, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hre_val : (∫ x : ℝ in a..b, x / (x ^ 2 + y ^ 2)) =
      (1 / 2 : ℝ) * (Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
      intro x _
      have hpos : x ^ 2 + y ^ 2 ≠ 0 :=
        ne_of_gt (by have : 0 < y ^ 2 := sq_pos_of_ne_zero hy; linarith [sq_nonneg x])
      have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact hsq.add_const (y ^ 2)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2)) ((x ^ 2 + y ^ 2)⁻¹ * (2 * x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hpos).comp x hinner
      have hmul := hlog.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      field_simp [hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hre_cont.intervalIntegrable]
    ring
  have him_val : (∫ x : ℝ in a..b, y / (x ^ 2 + y ^ 2)) =
      Real.arctan (b / y) - Real.arctan (a / y) := by
    have hcomm : (fun x : ℝ => y / (x ^ 2 + y ^ 2)) = (fun x : ℝ => y / (y ^ 2 + x ^ 2)) := by
      ext x; ring
    rw [hcomm]
    exact integral_const_div_sq_add_sq hy a b
  rw [hre_val, him_val]

/-- Helper: `∫ y in -R..R, (x + y*I)⁻¹ = 2 * arctan (R / x)` for `x ≠ 0`. -/
private lemma integral_inv_vert {x : ℝ} (hx : x ≠ 0) (R : ℝ) :
    (∫ y : ℝ in (-R)..R, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (R / x) : ℝ) : ℂ) := by
  have hsplit : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) - (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * I := by
    intro y
    have hpos : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
    have hdenom' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
    symm
    apply eq_inv_of_mul_eq_one_right
    push_cast
    have h1 : ((x : ℂ) + (y : ℂ) * I) *
        ((x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - (y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * I) =
        ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      field_simp [hdenom']
      linear_combination -((y : ℂ) ^ 2) * hI2
    rw [h1, div_self hdenom']
  have hre_cont : ContinuousOn (fun y : ℝ => x / (x ^ 2 + y ^ 2)) (Set.uIcc (-R) R) := by
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_pow 2)) (fun y _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < x ^ 2 + y ^ 2; have : 0 < x ^ 2 := sq_pos_of_ne_zero hx; linarith [sq_nonneg y])
  have him_cont : ContinuousOn (fun y : ℝ => y / (x ^ 2 + y ^ 2)) (Set.uIcc (-R) R) := by
    refine continuousOn_id.div (continuousOn_const.add (continuousOn_pow 2)) (fun y _ => ?_)
    exact ne_of_gt (by change (0 : ℝ) < x ^ 2 + y ^ 2; have : 0 < x ^ 2 := sq_pos_of_ne_zero hx; linarith [sq_nonneg y])
  have h1 : (∫ y : ℝ in (-R)..R, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      (∫ y : ℝ in (-R)..R, (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) -
        (∫ y : ℝ in (-R)..R, (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * I) := by
    simp_rw [hsplit]
    exact intervalIntegral.integral_sub
      (Complex.continuous_ofReal.comp_continuousOn hre_cont).intervalIntegrable
      ((Complex.continuous_ofReal.comp_continuousOn him_cont).mul continuousOn_const).intervalIntegrable
  rw [h1, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_id_div_sq_add_sq_symm hx R, integral_const_div_sq_add_sq hx (-R) R]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, neg_div, Real.arctan_neg]
  congr 1
  ring

/-- Fundamental residue formula on a rectangle containing `0`:
    `∮_{∂([a, b] × [-R, R])} z⁻¹ dz = 2 * π * I` for `a < 0 < b` and `R > 0`. -/
theorem rectBoundaryIntegral_inv_eq_two_pi_I {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    rectBoundaryIntegral (fun z : ℂ => z⁻¹) a b (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectBoundaryIntegral
  rw [integral_inv_horiz (neg_ne_zero.mpr hR.ne') a b,
    integral_inv_horiz hR.ne' a b,
    integral_inv_vert hb.ne' R,
    integral_inv_vert ha.ne R]
  have hsq : (-R) ^ 2 = R ^ 2 := by ring
  rw [hsq]
  have hdiv_neg : ∀ u : ℝ, Real.arctan (u / -R) = -Real.arctan (u / R) := by
    intro u; rw [div_neg, Real.arctan_neg]
  rw [hdiv_neg b, hdiv_neg a]
  have ha_pos : 0 < -a := by linarith
  have hba1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
    have hinv : R / b = (b / R)⁻¹ := (inv_div b R).symm
    rw [hinv]
    exact arctan_add_arctan_inv_of_pos (div_pos hb hR)
  have hba2 : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
    have hinv : R / (-a) = ((-a) / R)⁻¹ := (inv_div (-a) R).symm
    rw [hinv]
    exact arctan_add_arctan_inv_of_pos (div_pos ha_pos hR)
  have harc_a1 : Real.arctan (a / R) = -Real.arctan ((-a) / R) := by
    have : a / R = -((-a) / R) := by ring
    rw [this, Real.arctan_neg]
  have harc_a2 : Real.arctan (R / a) = -Real.arctan (R / (-a)) := by
    have : R / a = -(R / (-a)) := by rw [div_neg, neg_neg]
    rw [this, Real.arctan_neg]
  rw [harc_a1, harc_a2]
  have hcomb : 2 * Real.arctan (b / R) + 2 * Real.arctan ((-a) / R) +
      2 * Real.arctan (R / b) + 2 * Real.arctan (R / (-a)) = 2 * Real.pi := by
    linarith
  have hcombC : ((2 * Real.arctan (b / R) + 2 * Real.arctan ((-a) / R) +
      2 * Real.arctan (R / b) + 2 * Real.arctan (R / (-a)) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    rw [hcomb]; push_cast; ring
  push_cast at hcombC ⊢
  linear_combination I * hcombC

/-- Cauchy's theorem on a rectangle in terms of `rectBoundaryIntegral`. -/
lemma rectBoundaryIntegral_eq_zero_of_differentiableAt {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ z.im → z.im ≤ d → DifferentiableAt ℂ f z) :
    rectBoundaryIntegral f a b c d = 0 := by
  have hdiff : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d) := by
    intro z hz
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hz
    exact (hf z hz.1.1 hz.1.2 hz.2.1 hz.2.2).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) (by
      simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] using hdiff)
  simpa [rectBoundaryIntegral, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    smul_eq_mul] using h

/-- Cauchy's value formula at `0` with Newman's kernel `K_R(z) = z⁻¹ + z / R^2`:
    for `f` holomorphic on `[a, b] × [-R, R]` with `a < 0 < b` and `R > 0`,
      `rectBoundaryIntegral (fun z => f z * newmanKernel R z) a b (-R) R = 2 * π * I * f 0`. -/
theorem cauchy_rect_newmanKernel {f : ℂ → ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ f z) :
    rectBoundaryIntegral (fun z : ℂ => f z * newmanKernel R z) a b (-R) R =
      2 * (Real.pi : ℂ) * I * f 0 := by
  have hrect_nhds : (Set.uIcc a b ×ℂ Set.uIcc (-R) R) ∈ nhds (0 : ℂ) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    have hsub : Set.Ioo a b ×ℂ Set.Ioo (-R) R ⊆ Set.Icc a b ×ℂ Set.Icc (-R) R :=
      fun z hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    have hopen : IsOpen (Set.Ioo a b ×ℂ Set.Ioo (-R) R) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hmem : (0 : ℂ) ∈ Set.Ioo a b ×ℂ Set.Ioo (-R) R := by
      simp [Complex.mem_reProdIm, ha, hb, hR]
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub
  have hf_cont : ContinuousOn f (Set.uIcc a b ×ℂ Set.uIcc (-R) R) := by
    intro z hz
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
    exact (hf z hz.1.1 hz.1.2 hz.2.1 hz.2.2).continuousAt.continuousWithinAt
  have hdslope_cont : ContinuousOn (dslope f 0) (Set.uIcc a b ×ℂ Set.uIcc (-R) R) :=
    (continuousOn_dslope hrect_nhds).mpr ⟨hf_cont, hf 0 (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)⟩
  have hdslope_diff : ∀ z ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-R) R) (max (-R) R) \ {(0 : ℂ)},
      DifferentiableAt ℂ (dslope f 0) z := by
    intro z hz
    have hne : z ≠ 0 := hz.2
    have hmem : z ∈ Set.Icc a b ×ℂ Set.Icc (-R) R := by
      have h1 := hz.1
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)] at h1
      exact ⟨Set.Ioo_subset_Icc_self h1.1, Set.Ioo_subset_Icc_self h1.2⟩
    have hfz : DifferentiableAt ℂ f z := hf z hmem.1.1 hmem.1.2 hmem.2.1 hmem.2.2
    have hquot : DifferentiableAt ℂ (fun w : ℂ => (f w - f 0) / w) z :=
      (hfz.sub (differentiableAt_const _)).div differentiableAt_id hne
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    rw [dslope_of_ne f hw, slope_def_field, sub_zero]
  have hdslope_zero : rectBoundaryIntegral (dslope f 0) a b (-R) R = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (dslope f 0) ((a : ℂ) + ((-R : ℝ) : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) {(0 : ℂ)}
      (Set.countable_singleton 0)
      (by simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] using hdslope_cont)
      (by simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] using hdslope_diff)
    simpa [rectBoundaryIntegral, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      smul_eq_mul] using h
  have hlin_zero : rectBoundaryIntegral (fun z : ℂ => f z * (z / ((R : ℂ) ^ 2))) a b (-R) R = 0 := by
    refine rectBoundaryIntegral_eq_zero_of_differentiableAt (by linarith) (by linarith) (fun z h1 h2 h3 h4 => ?_)
    exact (hf z h1 h2 h3 h4).mul (differentiableAt_id.div_const _)
  -- On every edge of the boundary, z ≠ 0 so f z * newmanKernel R z = dslope f 0 z + f 0 * z⁻¹ + f z * (z / R^2)
  have hedge : ∀ z : ℂ, z ≠ 0 →
      f z * newmanKernel R z = dslope f 0 z + f 0 * z⁻¹ + f z * (z / ((R : ℂ) ^ 2)) := by
    intro z hz
    rw [dslope_of_ne f hz, slope_def_field, sub_zero, newmanKernel, mul_add]
    field_simp [hz]
    ring
  have hne_bot : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, ((x : ℂ) + (R : ℂ) * I) ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hcont_inv_h : ∀ y : ℝ, y ≠ 0 →
      ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc a b) := fun y hy =>
    (Complex.continuous_ofReal.continuousOn.add continuousOn_const).inv₀ (fun x _ h => by
      have := congrArg Complex.im h; simp at this; exact hy this)
  have hcont_inv_v : ∀ x : ℝ, x ≠ 0 →
      ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) := fun x hx =>
    (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).inv₀
      (fun y _ h => by have := congrArg Complex.re h; simp at this; exact hx this)
  have hcont_dslope_h : ∀ y : ℝ, -R ≤ y → y ≤ R →
      ContinuousOn (fun x : ℝ => dslope f 0 ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc a b) := by
    intro y hy1 hy2
    refine hdslope_cont.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const) (fun x hx => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only [Complex.mem_reProdIm, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨hx, ⟨hy1, hy2⟩⟩
  have hcont_dslope_v : ∀ x : ℝ, a ≤ x → x ≤ b →
      ContinuousOn (fun y : ℝ => dslope f 0 ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-R) R) := by
    intro x hx1 hx2
    refine hdslope_cont.comp
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      (fun y hy => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only [Complex.mem_reProdIm, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨⟨hx1, hx2⟩, hy⟩
  have hcont_lin_h : ∀ y : ℝ, -R ≤ y → y ≤ R →
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I) * (((x : ℂ) + (y : ℂ) * I) / ((R : ℂ) ^ 2)))
        (Set.uIcc a b) := by
    intro y hy1 hy2
    have hmap : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.uIcc a b) :=
      Complex.continuous_ofReal.continuousOn.add continuousOn_const
    refine (hf_cont.comp hmap (fun x hx => ?_)).mul (hmap.div_const _)
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only [Complex.mem_reProdIm, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨hx, ⟨hy1, hy2⟩⟩
  have hcont_lin_v : ∀ x : ℝ, a ≤ x → x ≤ b →
      ContinuousOn (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I) * (((x : ℂ) + (y : ℂ) * I) / ((R : ℂ) ^ 2)))
        (Set.uIcc (-R) R) := by
    intro x hx1 hx2
    have hmap : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.uIcc (-R) R) :=
      continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    refine (hf_cont.comp hmap (fun y hy => ?_)).mul (hmap.div_const _)
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only [Complex.mem_reProdIm, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨⟨hx1, hx2⟩, hy⟩
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in a..b, dslope f 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      f 0 * (∫ x : ℝ in a..b, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) +
      (∫ x : ℝ in a..b, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((R : ℂ) ^ 2))) := by
    simp_rw [hedge _ (hne_bot _)]
    have i1 := (hcont_dslope_h (-R) le_rfl (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)
    have i2 := ((hcont_inv_h (-R) (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)).const_mul (f 0)
    have i3 := (hcont_lin_h (-R) le_rfl (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I)) =
      (∫ x : ℝ in a..b, dslope f 0 ((x : ℂ) + (R : ℂ) * I)) +
      f 0 * (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I)⁻¹) +
      (∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I) * (((x : ℂ) + (R : ℂ) * I) / ((R : ℂ) ^ 2))) := by
    simp_rw [hedge _ (hne_top _)]
    have i1 := (hcont_dslope_h R (by linarith) le_rfl).intervalIntegrable (μ := MeasureTheory.volume)
    have i2 := ((hcont_inv_h R hR.ne').intervalIntegrable (μ := MeasureTheory.volume)).const_mul (f 0)
    have i3 := (hcont_lin_h R (by linarith) le_rfl).intervalIntegrable (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  have hright : (∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I) * newmanKernel R ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R)..R, dslope f 0 ((b : ℂ) + (y : ℂ) * I)) +
      f 0 * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) +
      (∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I) * (((b : ℂ) + (y : ℂ) * I) / ((R : ℂ) ^ 2))) := by
    simp_rw [hedge _ (hne_right _)]
    have i1 := (hcont_dslope_v b (by linarith) le_rfl).intervalIntegrable (μ := MeasureTheory.volume)
    have i2 := ((hcont_inv_v b hb.ne').intervalIntegrable (μ := MeasureTheory.volume)).const_mul (f 0)
    have i3 := (hcont_lin_v b (by linarith) le_rfl).intervalIntegrable (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  have hleft : (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I) * newmanKernel R ((a : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R)..R, dslope f 0 ((a : ℂ) + (y : ℂ) * I)) +
      f 0 * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) +
      (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I) * (((a : ℂ) + (y : ℂ) * I) / ((R : ℂ) ^ 2))) := by
    simp_rw [hedge _ (hne_left _)]
    have i1 := (hcont_dslope_v a le_rfl (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)
    have i2 := ((hcont_inv_v a ha.ne).intervalIntegrable (μ := MeasureTheory.volume)).const_mul (f 0)
    have i3 := (hcont_lin_v a le_rfl (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  have hsplit_rect : rectBoundaryIntegral (fun z : ℂ => f z * newmanKernel R z) a b (-R) R =
      rectBoundaryIntegral (dslope f 0) a b (-R) R +
      f 0 * rectBoundaryIntegral (fun z : ℂ => z⁻¹) a b (-R) R +
      rectBoundaryIntegral (fun z : ℂ => f z * (z / ((R : ℂ) ^ 2))) a b (-R) R := by
    unfold rectBoundaryIntegral
    rw [hbot, htop, hright, hleft]
    ring
  rw [hsplit_rect, hdslope_zero, hlin_zero, rectBoundaryIntegral_inv_eq_two_pi_I ha hb hR]
  ring

/-! ## Section 2: Kernel Norm Bounds and Dirichlet Tail / Head Estimates -/

/-- Horizontal-edge kernel bound: for `|x| ≤ R` and `y = ± R` (with `R > 0`),
    `‖newmanKernel R (x + y*I)‖ ≤ 3 * |x| / R^2`. -/
lemma norm_newmanKernel_horiz_le {R x y : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (hy : |y| = R) :
    ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_norm_ge : R ≤ ‖z‖ := by
    have h1 : |y| ≤ ‖z‖ := by
      have him : z.im = y := by simp [z]
      rw [← him]; exact Complex.abs_im_le_norm z
    linarith
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz_norm_ge; linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hy2 : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
  have hnum : z ^ 2 + (R : ℂ) ^ 2 = (x : ℂ) * ((x : ℂ) + 2 * (y : ℂ) * I) := by
    have hy2C : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy2
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    dsimp [z]
    linear_combination (y : ℂ) ^ 2 * hI2 - hy2C
  have hrew : newmanKernel R z = (x : ℂ) * ((x : ℂ) + 2 * (y : ℂ) * I) / ((R : ℂ) ^ 2 * z) := by
    unfold newmanKernel
    rw [← hnum]
    field_simp [hz_ne, hR_ne]
    ring
  rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  have hfactor : ‖(x : ℂ) + 2 * (y : ℂ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (y : ℂ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * (y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + 2 * R := by linarith
      _ = 3 * R := by ring
  have hnum_le : |x| * ‖(x : ℂ) + 2 * (y : ℂ) * I‖ ≤ |x| * (3 * R) :=
    mul_le_mul_of_nonneg_left hfactor (abs_nonneg x)
  have hden_ge : R ^ 2 * R ≤ R ^ 2 * ‖z‖ :=
    mul_le_mul_of_nonneg_left hz_norm_ge (sq_nonneg R)
  calc |x| * ‖(x : ℂ) + 2 * (y : ℂ) * I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']

/-- Vertical-edge kernel bound: for `|x| = R` and `|y| ≤ R` (with `R > 0`),
    `‖newmanKernel R (x + y*I)‖ ≤ 3 / R`. -/
lemma norm_newmanKernel_vert_le {R x y : ℝ} (hR : 0 < R) (hx : |x| = R) (hy : |y| ≤ R) :
    ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_ge : R ≤ ‖z‖ := by
    have hre : z.re = x := by simp [z]
    have h1 : |x| ≤ ‖z‖ := by rw [← hre]; exact Complex.abs_re_le_norm z
    linarith
  have hz_le : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + R := by linarith
      _ = 2 * R := by ring
  unfold newmanKernel
  calc ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 := by
        have h1 : ‖z‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hz_ge
        have h2 : ‖z‖ / R ^ 2 ≤ (2 * R) / R ^ 2 := div_le_div_of_nonneg_right hz_le (sq_nonneg R)
        linarith
    _ = 3 / R := by field_simp [hR.ne']; ring

/-- Tail bound for `∑_{n > N} n^{-(1+x)} ≤ N^{-x} / x` for `N ≥ 1` and `x > 0`. -/
lemma tsum_tail_rpow_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x)) ≤ (N : ℝ) ^ (-x) / x := by
  have hsum : Summable (fun k : ℕ => 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x)) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + x)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff (N + 1)).mpr h1
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x) ≤
      (N : ℝ) ^ (-x) / x := by
    intro K
    have hstep : ∀ k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x) ≤
        (((k + N : ℕ) : ℝ) ^ (-x) - ((k + N + 1 : ℕ) : ℝ) ^ (-x)) / x := by
      intro k
      set a : ℝ := ((k + N : ℕ) : ℝ)
      set b : ℝ := ((k + N + 1 : ℕ) : ℝ)
      have ha : 0 < a := by
        dsimp [a]; exact_mod_cast (show 0 < k + N by omega)
      have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun u : ℝ => -(u ^ (-x)) / x) (t ^ (-(1 + x))) t := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        have h1 : HasDerivAt (fun u : ℝ => u ^ (-x)) ((-x) * t ^ (-x - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
        have h2 := (h1.neg).div_const x
        convert h2 using 1
        have hexp : -x - 1 = -(1 + x) := by ring
        rw [hexp]
        field_simp [hx.ne']
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 + x))) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_id.rpow_const (fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne')
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
      have hle_int : (b ^ (-(1 + x))) ≤ ∫ t : ℝ in a..b, t ^ (-(1 + x)) := by
        have hconst_int : ∫ _t : ℝ in a..b, b ^ (-(1 + x)) = b ^ (-(1 + x)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hba, one_mul]
        rw [← hconst_int]
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable ?_
        intro t ht
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha ht.1) ht.2 (by linarith)
      rw [hint] at hle_int
      have hb_eq : (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x) = b ^ (-(1 + x)) := by
        have hbn : ((k + (N + 1) : ℕ) : ℝ) = b := by dsimp [b]; push_cast; ring
        rw [hbn, Real.rpow_neg (lt_of_lt_of_le ha hab).le, one_div]
      rw [hb_eq]
      calc b ^ (-(1 + x)) ≤ -(b ^ (-x)) / x - -(a ^ (-x)) / x := hle_int
        _ = (a ^ (-x) - b ^ (-x)) / x := by ring
    have htele : ∑ k ∈ Finset.range K,
        (((k + N : ℕ) : ℝ) ^ (-x) - ((k + N + 1 : ℕ) : ℝ) ^ (-x)) / x =
        ((N : ℝ) ^ (-x) - ((K + N : ℕ) : ℝ) ^ (-x)) / x := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have hrew : K + 1 + N = K + N + 1 := by omega
        rw [hrew]
        ring
    calc ∑ k ∈ Finset.range K, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + x)
        ≤ ∑ k ∈ Finset.range K, (((k + N : ℕ) : ℝ) ^ (-x) - ((k + N + 1 : ℕ) : ℝ) ^ (-x)) / x :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ = ((N : ℝ) ^ (-x) - ((K + N : ℕ) : ℝ) ^ (-x)) / x := htele
      _ ≤ (N : ℝ) ^ (-x) / x := by
          have hnn : 0 ≤ ((K + N : ℕ) : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          exact div_le_div_of_nonneg_right (by linarith) hx.le
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

/-- Head bound for `∑_{1 ≤ n ≤ N} n^{α - 1}` for `N ≥ 1` and `α > 0`:
    - if `α ≥ 1`: `N^{-α} * ∑_{1 ≤ n ≤ N} n^{α - 1} ≤ 1 / α + 1 / N`.
    - if `0 < α ≤ 1`: `N^{-α} * ∑_{1 ≤ n ≤ N} n^{α - 1} ≤ 1 / α + 1`. -/
lemma head_rpow_sum_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    (N : ℝ) ^ (-α) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1)) ≤
      1 / α + if 1 ≤ α then 1 / (N : ℝ) else 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_mul : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
  by_cases h1 : 1 ≤ α
  · rw [ite_eq_left h1]
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1) ≤
        (N : ℝ) ^ α / α + (N : ℝ) ^ (α - 1) := by
      have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1) =
          (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (α - 1)) + (N : ℝ) ^ (α - 1) := by
        cases N with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          ring
      rw [hsplit]
      suffices h : ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ α / α by linarith
      have hstep : ∀ n ∈ Finset.Icc 1 (N - 1),
          (n : ℝ) ^ (α - 1) ≤ (((n + 1 : ℕ) : ℝ) ^ α - (n : ℝ) ^ α) / α := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => u ^ α / α) (t ^ (α - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
          have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht_pos.ne')).div_const α
          convert hd using 1
          field_simp [hα.ne']
        have hcont : ContinuousOn (fun t : ℝ => t ^ (α - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact continuousOn_id.rpow_const (fun t ht => Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
        have hle_int : (n : ℝ) ^ (α - 1) ≤ ∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (α - 1) := by
          have hc : ∫ _t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (α - 1) = (n : ℝ) ^ (α - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
            rw [this, one_mul]
          rw [← hc]
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            intervalIntegrable_const hcont.intervalIntegrable ?_
          intro t ht
          exact Real.rpow_le_rpow hn_pos.le ht.1 (by linarith)
        rw [hint] at hle_int
        linarith [show (((n + 1 : ℕ) : ℝ) ^ α / α - (n : ℝ) ^ α / α) =
          (((n + 1 : ℕ) : ℝ) ^ α - (n : ℝ) ^ α) / α by ring]
      have htele : ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ) ^ α - (n : ℝ) ^ α) / α =
          ((N : ℝ) ^ α - 1) / α := by
        have haux : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, (((n + 1 : ℕ) : ℝ) ^ α - (n : ℝ) ^ α) / α =
            (((m + 1 : ℕ) : ℝ) ^ α - 1) / α := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp), ih]
            ring
        have hN_eq : (N - 1) + 1 = N := by omega
        simpa [hN_eq] using haux (N - 1)
      calc ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (α - 1)
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ) ^ α - (n : ℝ) ^ α) / α :=
            Finset.sum_le_sum (fun n hn => hstep n hn)
        _ = ((N : ℝ) ^ α - 1) / α := htele
        _ ≤ (N : ℝ) ^ α / α := div_le_div_of_nonneg_right (by linarith) hα.le
    calc (N : ℝ) ^ (-α) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1)
        ≤ (N : ℝ) ^ (-α) * ((N : ℝ) ^ α / α + (N : ℝ) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hN_pos.le _)
      _ = ((N : ℝ) ^ (-α) * (N : ℝ) ^ α) / α + (N : ℝ) ^ (-α) * (N : ℝ) ^ (α - 1) := by ring
      _ = 1 / α + 1 / (N : ℝ) := by
          rw [hN_mul, ← Real.rpow_add hN_pos, show -α + (α - 1) = -1 by ring,
            Real.rpow_neg_one, one_div]
          ring
  · rw [ite_eq_right h1]
    have hα_le : α ≤ 1 := le_of_not_ge h1
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ α / α + 1 := by
      have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1) =
          1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (α - 1) := by
        rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      rw [hsplit]
      suffices h : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ α / α by linarith
      have hstep : ∀ n ∈ Finset.Icc 2 N,
          (n : ℝ) ^ (α - 1) ≤ ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
        have hderiv : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
            HasDerivAt (fun u : ℝ => u ^ α / α) (t ^ (α - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le hle] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
          have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht_pos.ne')).div_const α
          convert hd using 1
          field_simp [hα.ne']
        have hcont : ContinuousOn (fun t : ℝ => t ^ (α - 1)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
          rw [Set.uIcc_of_le hle]
          exact continuousOn_id.rpow_const (fun t ht => Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
        have hle_int : (n : ℝ) ^ (α - 1) ≤ ∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (α - 1) := by
          have hc : ∫ _t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (α - 1) = (n : ℝ) ^ (α - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
              have : (n - 1) + 1 = n := by omega
              have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
              linarith
            rw [hdiff, one_mul]
          rw [← hc]
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
          intro t ht
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_pos ht.1) ht.2 (by linarith)
        rw [hint] at hle_int
        linarith [show ((n : ℝ) ^ α / α - ((n - 1 : ℕ) : ℝ) ^ α / α) =
          ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α by ring]
      have htele : ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α =
          ((N : ℝ) ^ α - 1) / α := by
        have haux : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 (m + 1), ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α =
            (((m + 1 : ℕ) : ℝ) ^ α - 1) / α := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp), ih]
            have hsub : m + 2 - 1 = m + 1 := by omega
            rw [hsub]
            ring
        have hN_eq : (N - 1) + 1 = N := by omega
        simpa [hN_eq] using haux (N - 1)
      calc ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (α - 1)
          ≤ ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α :=
            Finset.sum_le_sum hstep
        _ = ((N : ℝ) ^ α - 1) / α := htele
        _ ≤ (N : ℝ) ^ α / α := div_le_div_of_nonneg_right (by linarith) hα.le
    have hN_neg_le : (N : ℝ) ^ (-α) ≤ 1 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc (N : ℝ) ^ (-α) ≤ (1 : ℝ) ^ (-α) := Real.rpow_le_rpow_of_nonpos zero_lt_one h1N (by linarith)
        _ = 1 := Real.one_rpow _
    calc (N : ℝ) ^ (-α) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (α - 1)
        ≤ (N : ℝ) ^ (-α) * ((N : ℝ) ^ α / α + 1) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hN_pos.le _)
      _ = ((N : ℝ) ^ (-α) * (N : ℝ) ^ α) / α + (N : ℝ) ^ (-α) := by ring
      _ ≤ 1 / α + 1 := by rw [hN_mul]; linarith

/-! ## Section 3: Rectangle Newman Tauberian Theorem -/

/-- Helper: bound the integral of `N^x` on `[-δ, 0]` by `1 / log N` for `N ≥ 2` and `δ > 0`. -/
private lemma integral_rpow_neg_delta_zero {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (_hδ : 0 < δ) :
    (∫ x : ℝ in (-δ)..0, (N : ℝ) ^ x) ≤ 1 / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hderiv : ∀ x ∈ Set.uIcc (-δ) 0,
      HasDerivAt (fun t : ℝ => (N : ℝ) ^ t / Real.log (N : ℝ)) ((N : ℝ) ^ x) x := by
    intro x _
    have hrew : (fun t : ℝ => (N : ℝ) ^ t / Real.log (N : ℝ)) =
        (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t) / Real.log (N : ℝ)) := by
      ext t; rw [Real.rpow_def_of_pos hN_pos]
    have hinner : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log (N : ℝ))
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t))
        (Real.exp (Real.log (N : ℝ) * x) * Real.log (N : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (Real.log (N : ℝ) * x)).comp x hinner
    have hd : HasDerivAt (fun t : ℝ => (N : ℝ) ^ t / Real.log (N : ℝ))
        (Real.exp (Real.log (N : ℝ) * x) * Real.log (N : ℝ) / Real.log (N : ℝ)) x := by
      rw [hrew]; exact hexp.div_const (Real.log (N : ℝ))
    convert hd using 1
    rw [Real.rpow_def_of_pos hN_pos]
    field_simp [hlog_pos.ne']
  have hcont : ContinuousOn (fun x : ℝ => (N : ℝ) ^ x) (Set.uIcc (-δ) 0) :=
    continuousOn_const.rpow continuousOn_id (fun _ _ => Or.inl hN_pos.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, Real.rpow_zero]
  have hnn : 0 ≤ (N : ℝ) ^ (-δ) / Real.log (N : ℝ) := div_nonneg (Real.rpow_nonneg hN_pos.le _) hlog_pos.le
  linarith

/-- Nine-term triangle inequality helper (kept top-level so `linarith` has zero local context). -/
private lemma norm_nine_terms_le (a b c d e f1 g1 h1 i1 : ℂ) :
    ‖a - b + c + d - e - f1 - g1 + h1 + i1‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by
  calc ‖a - b + c + d - e - f1 - g1 + h1 + i1‖
      ≤ ‖a - b + c + d - e - f1 - g1 + h1‖ + ‖i1‖ := norm_add_le _ _
    _ ≤ ‖a - b + c + d - e - f1 - g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_add_le (a - b + c + d - e - f1 - g1) h1]
    _ ≤ ‖a - b + c + d - e - f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_sub_le (a - b + c + d - e - f1) g1]
    _ ≤ ‖a - b + c + d - e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_sub_le (a - b + c + d - e) f1]
    _ ≤ ‖a - b + c + d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_sub_le (a - b + c + d) e]
    _ ≤ ‖a - b + c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_add_le (a - b + c) d]
    _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_add_le (a - b) c]
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1‖ + ‖i1‖ := by linarith [norm_sub_le a b]

set_option maxHeartbeats 800000 in
/-- Rectangle Newman Tauberian Theorem for Dirichlet series with bounded coefficients:
    if `c 0 = 0`, `‖c n‖ ≤ M` for all `n ≥ 1`, and for every `R ≥ 2` there exist `δ ∈ (0, 1]`
    and a function `g` holomorphic on `[-δ, R] × [-R, R]` agreeing with
    `∑' n, c n / n^(1 + z)` on `(0, R] × [-R, R]` with `g 0 = L`, then
    `∑ n ∈ Finset.Icc 1 N, c n / n → L` as `N → ∞`. -/
theorem newman_tauberian_dirichlet
    {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hc0 : c 0 = 0)
    (hc_bound : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ M)
    (L : ℂ)
    (h_ext : ∀ R : ℝ, 2 ≤ R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∃ g : ℂ → ℂ,
        (∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ g z) ∧
        (∀ z : ℂ, 0 < z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
          g z = ∑' n : ℕ, c n / (n : ℂ) ^ ((1 : ℂ) + z)) ∧
        g 0 = L) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose R >= 2 large enough that (36 * M) / (2 * pi * R) < ε / 2
  set R : ℝ := max 2 ((36 * M + 1) / (Real.pi * ε) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_bound : 36 * M / (2 * Real.pi * R) ≤ ε / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR_gt : (36 * M + 1) / (Real.pi * ε) < R := by
      have : (36 * M + 1) / (Real.pi * ε) + 1 ≤ R := le_max_right _ _
      linarith
    have h1 : 36 * M < Real.pi * ε * R := by
      have := (div_lt_iff₀ (mul_pos hpi hε)).mp hR_gt
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨δ, hδ_pos, hδ_le1, g, hg_diff, hg_eq, hg0⟩ := h_ext R hR2
  -- Define truncated sum g_N(z) = sum_{1 <= n <= N} c n / n^(1 + z)
  let gN : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ) ^ ((1 : ℂ) + z)
  have hgN_diff : ∀ N : ℕ, ∀ z : ℂ, DifferentiableAt ℂ (gN N) z := by
    intro N z
    refine DifferentiableAt.fun_sum (fun n hn => ?_)
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ ((1 : ℂ) + w)) z :=
      DifferentiableAt.const_cpow (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id) (Or.inl hne)
    exact (differentiableAt_const _).div hpow (Complex.cpow_ne_zero_iff.mpr (Or.inl hne))
  -- Bound on left vertical segment x = -δ, y ∈ [-R, R]
  have hleft_vert_bdd : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ y ∈ Set.Icc (-R) R,
      ‖g ((-δ : ℝ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)‖ ≤ B₁ := by
    have hcont : ContinuousOn
        (fun y : ℝ => ‖g ((-δ : ℝ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)‖)
        (Set.Icc (-R) R) := by
      refine ContinuousOn.norm ?_
      have hg_c : ContinuousOn (fun y : ℝ => g ((-δ : ℝ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
        intro y hy
        have hd := hg_diff ((-δ : ℝ) + (y : ℂ) * I)
          (by simp) (by simp; linarith) (by simp; exact hy.1) (by simp; exact hy.2)
        have hmap : ContinuousAt (fun u : ℝ => ((-δ : ℝ) : ℂ) + (u : ℂ) * I) y :=
          continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
        exact (ContinuousAt.comp (f := fun u : ℝ => ((-δ : ℝ) : ℂ) + (u : ℂ) * I) hd.continuousAt hmap).continuousWithinAt
      have hK_c : ContinuousOn (fun y : ℝ => newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
        have hmap : ContinuousOn (fun u : ℝ => ((-δ : ℝ) : ℂ) + (u : ℂ) * I) (Set.Icc (-R) R) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        refine (hmap.inv₀ (fun y _ h => ?_)).add (hmap.div_const _)
        have := congrArg Complex.re h; simp at this; linarith
      exact hg_c.mul hK_c
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hcont
    exact ⟨max (‖g ((-δ : ℝ) + (y₀ : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y₀ : ℂ) * I)‖) 0,
      le_max_right _ _, fun y hy => le_trans (hy₀ hy) (le_max_left _ _)⟩
  -- Bound on left-half horizontal segments x ∈ [-δ, 0], y = ±R
  have hleft_horiz_bdd : ∀ y : ℝ, |y| = R → ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖g ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ B₂ := by
    intro y hy
    have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    have hy_lo : -R ≤ y := by linarith [(abs_le.mp hy.le).1]
    have hy_hi : y ≤ R := (abs_le.mp hy.le).2
    have hcont : ContinuousOn
        (fun x : ℝ => ‖g ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖)
        (Set.Icc (-δ) 0) := by
      refine ContinuousOn.norm ?_
      have hg_c : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
        intro x hx
        have hd := hg_diff ((x : ℂ) + (y : ℂ) * I)
          (by simp; exact hx.1) (by simp; linarith [hx.2]) (by simp; exact hy_lo) (by simp; exact hy_hi)
        have hmap : ContinuousAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) x :=
          Complex.continuous_ofReal.continuousAt.add continuousAt_const
        exact (ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + (y : ℂ) * I) hd.continuousAt hmap).continuousWithinAt
      have hK_c : ContinuousOn (fun x : ℝ => newmanKernel R ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
        have hmap : ContinuousOn (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) 0) :=
          Complex.continuous_ofReal.continuousOn.add continuousOn_const
        refine (hmap.inv₀ (fun x _ h => ?_)).add (hmap.div_const _)
        have := congrArg Complex.im h; simp at this; exact hy_ne this
      exact hg_c.mul hK_c
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, le_rfl⟩ hcont
    exact ⟨max (‖g ((x₀ : ℂ) + (y : ℂ) * I) * newmanKernel R ((x₀ : ℂ) + (y : ℂ) * I)‖) 0,
      le_max_right _ _, fun x hx => le_trans (hx₀ hx) (le_max_left _ _)⟩
  obtain ⟨B_v, hBv_nn, hBv⟩ := hleft_vert_bdd
  obtain ⟨B_top, hBtop_nn, hBtop⟩ := hleft_horiz_bdd R (abs_of_pos hR_pos)
  obtain ⟨B_bot, hBbot_nn, hBbot⟩ := hleft_horiz_bdd (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  set B_tot : ℝ := 2 * R * B_v + B_top + B_bot
  have hBtot_nn : 0 ≤ B_tot := by positivity
  -- Choose N₀ >= max 2 ⌈R⌉ so that B_tot * (N^(-δ) + 1 / log N) / (2 * π) < ε / 2
  have htend_err : Tendsto (fun N : ℕ =>
      (2 * R * B_v * (N : ℝ) ^ (-δ) + (B_top + B_bot) / Real.log (N : ℝ)) / (2 * Real.pi))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log (N : ℝ)) atTop (nhds 0) := by
      have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog
    have h3 := (h1.const_mul (2 * R * B_v)).add (h2.const_mul (B_top + B_bot))
    have h4 := h3.div_const (2 * Real.pi)
    simp only [mul_zero, add_zero, zero_div] at h4
    refine h4.congr (fun N => ?_)
    ring
  rw [Metric.tendsto_atTop] at htend_err
  obtain ⟨N₁, hN₁⟩ := htend_err (ε / 2) (by linarith)
  refine ⟨max (max N₁ 2) (Nat.ceil R), fun N hN => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNR : R ≤ (N : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast (le_trans (le_max_right _ _) hN))
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  -- Apply Cauchy formula to F(z) = (g z - gN N z) * N^z on [-δ, R] × [-R, R]
  let F : ℂ → ℂ := fun z => (g z - gN N z) * (N : ℂ) ^ z
  have hF_diff : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ F z := by
    intro z h1 h2 h3 h4
    exact ((hg_diff z h1 h2 h3 h4).sub (hgN_diff N z)).mul
      (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN_ne))
  have hF0 : F 0 = L - ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ) := by
    dsimp [F, gN]
    rw [hg0, Complex.cpow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp
  have hcauchy := cauchy_rect_newmanKernel (f := F) (a := -δ) (b := R) (R := R)
    (by linarith) hR_pos hR_pos hF_diff
  rw [hF0] at hcauchy
  -- Also apply Cauchy's theorem to H(z) = gN N z * N^z * newmanKernel R z on [-R, -δ] × [-R, R]
  let H : ℂ → ℂ := fun z => gN N z * (N : ℂ) ^ z * newmanKernel R z
  have hH_diff : ∀ z : ℂ, -R ≤ z.re → z.re ≤ -δ → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ H z := by
    intro z h1 h2 _ _
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at h2; linarith
    have hK_diff : DifferentiableAt ℂ (newmanKernel R) z :=
      (differentiableAt_inv hz_ne).add (differentiableAt_id.div_const _)
    exact ((hgN_diff N z).mul (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN_ne))).mul hK_diff
  have hH_zero : rectBoundaryIntegral H (-R) (-δ) (-R) R = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiableAt (by linarith) (by linarith) hH_diff
  -- Continuity helper for splitting integrals at 0 and decomposing F * K_R = g * N^z * K_R - H on [-δ, 0]
  have hFK_cont_h : ∀ y : ℝ, |y| = R →
      ContinuousOn (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I))
        (Set.Icc (-δ) R) := by
    intro y hy
    have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    have hy_lo : -R ≤ y := by linarith [(abs_le.mp hy.le).1]
    have hy_hi : y ≤ R := (abs_le.mp hy.le).2
    have hF_c : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) R) := fun x hx =>
      ((hF_diff _ (by simp; exact hx.1) (by simp; exact hx.2) (by simp; exact hy_lo) (by simp; exact hy_hi)).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)).continuousWithinAt
    have hK_c : ContinuousOn (fun x : ℝ => newmanKernel R ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) R) := by
      have hm : ContinuousOn (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) R) :=
        Complex.continuous_ofReal.continuousOn.add continuousOn_const
      refine (hm.inv₀ (fun x _ h => ?_)).add (hm.div_const _)
      have := congrArg Complex.im h; simp at this; exact hy_ne this
    exact hF_c.mul hK_c
  have hG_cont_h : ∀ y : ℝ, |y| = R →
      ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
    intro y hy
    have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    have hy_lo : -R ≤ y := by linarith [(abs_le.mp hy.le).1]
    have hy_hi : y ≤ R := (abs_le.mp hy.le).2
    have hg_c : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := fun x hx =>
      ((hg_diff _ (by simp; exact hx.1) (by simp; linarith [hx.2]) (by simp; exact hy_lo) (by simp; exact hy_hi)).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)).continuousWithinAt
    have hN_c : ContinuousOn (fun x : ℝ => (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := fun x _ =>
      ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN_ne)).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)).continuousWithinAt
    have hK_c : ContinuousOn (fun x : ℝ => newmanKernel R ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
      have hm : ContinuousOn (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) 0) :=
        Complex.continuous_ofReal.continuousOn.add continuousOn_const
      refine (hm.inv₀ (fun x _ h => ?_)).add (hm.div_const _)
      have := congrArg Complex.im h; simp at this; exact hy_ne this
    exact (hg_c.mul hN_c).mul hK_c
  have hH_cont_h : ∀ y : ℝ, |y| = R →
      ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) := by
    intro y hy
    have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    have h1 : ContinuousOn (fun x : ℝ => gN N ((x : ℂ) + (y : ℂ) * I) *
        (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) := fun x _ =>
      (((hgN_diff N _).mul (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN_ne))).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)).continuousWithinAt
    have hK_c : ContinuousOn (fun x : ℝ => newmanKernel R ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) := by
      have hm : ContinuousOn (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) (Set.Icc (-R) 0) :=
        Complex.continuous_ofReal.continuousOn.add continuousOn_const
      refine (hm.inv₀ (fun x _ h => ?_)).add (hm.div_const _)
      have := congrArg Complex.im h; simp at this; exact hy_ne this
    exact h1.mul hK_c
  have hG_cont_v : ContinuousOn (fun y : ℝ => g ((-δ : ℝ) + (y : ℂ) * I) *
      (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I))
      (Set.Icc (-R) R) := by
    have hg_c : ContinuousOn (fun y : ℝ => g ((-δ : ℝ) + (y : ℂ) * I)) (Set.Icc (-R) R) := fun y hy =>
      ((hg_diff _ (by simp) (by simp; linarith) (by simp; exact hy.1) (by simp; exact hy.2)).continuousAt.comp
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
    have hN_c : ContinuousOn (fun y : ℝ => (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := fun y _ =>
      ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN_ne)).continuousAt.comp
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
    have hK_c : ContinuousOn (fun y : ℝ => newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      have hm : ContinuousOn (fun u : ℝ => ((-δ : ℝ) : ℂ) + (u : ℂ) * I) (Set.Icc (-R) R) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      refine (hm.inv₀ (fun y _ h => ?_)).add (hm.div_const _)
      have := congrArg Complex.re h; simp at this; linarith
    exact (hg_c.mul hN_c).mul hK_c
  have hH_cont_v_delta : ContinuousOn (fun y : ℝ => H ((-δ : ℝ) + (y : ℂ) * I)) (Set.Icc (-R) R) :=
    fun y hy => ((hH_diff _ (by simp; linarith) (by simp) (by simp; exact hy.1) (by simp; exact hy.2)).continuousAt.comp
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
  -- Combine hcauchy - hH_zero: the x = -δ edge of H cancels!
  have hsplit_horiz : ∀ y : ℝ, |y| = R →
      (∫ x : ℝ in (-δ)..R, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)) -
        (∫ x : ℝ in (-R)..(-δ), H ((x : ℂ) + (y : ℂ) * I)) =
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((x : ℂ) + (y : ℂ) * I)) -
      (∫ x : ℝ in (-R)..0, H ((x : ℂ) + (y : ℂ) * I)) := by
    intro y hy
    have hFK_i1 : IntervalIntegrable
        (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I))
        volume (-δ) 0 :=
      ((hFK_cont_h y hy).mono (Set.Icc_subset_Icc_right hR_pos.le)).intervalIntegrable_of_Icc (by linarith)
    have hFK_i2 : IntervalIntegrable
        (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I))
        volume 0 R :=
      ((hFK_cont_h y hy).mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hR_pos.le
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hFK_i1 hFK_i2).symm
    have hG_i : IntervalIntegrable
        (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) *
          newmanKernel R ((x : ℂ) + (y : ℂ) * I)) volume (-δ) 0 :=
      (hG_cont_h y hy).intervalIntegrable_of_Icc (by linarith)
    have hH_i1 : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) volume (-R) (-δ) :=
      ((hH_cont_h y hy).mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hH_i2 : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) volume (-δ) 0 :=
      ((hH_cont_h y hy).mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have h2 : (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) *
          newmanKernel R ((x : ℂ) + (y : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..0, H ((x : ℂ) + (y : ℂ) * I)) := by
      have hsub_eq : ∀ x : ℝ, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I) =
          g ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) *
            newmanKernel R ((x : ℂ) + (y : ℂ) * I) - H ((x : ℂ) + (y : ℂ) * I) := by
        intro x; dsimp [F, H]; ring
      simp_rw [hsub_eq]
      exact intervalIntegral.integral_sub hG_i hH_i2
    have h3 := intervalIntegral.integral_add_adjacent_intervals hH_i1 hH_i2
    rw [h1, h2]
    linear_combination -h3
  have hsplit_v_delta :
      (∫ y : ℝ in (-R)..R, F ((-δ : ℝ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)) +
        (∫ y : ℝ in (-R)..R, H ((-δ : ℝ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((-δ : ℝ) + (y : ℂ) * I) := by
    have hsub_eq : ∀ y : ℝ, F ((-δ : ℝ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I) =
        g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
          newmanKernel R ((-δ : ℝ) + (y : ℂ) * I) - H ((-δ : ℝ) + (y : ℂ) * I) := by
      intro y; dsimp [F, H]; ring
    simp_rw [hsub_eq]
    rw [intervalIntegral.integral_sub
      (hG_cont_v.intervalIntegrable_of_Icc (by linarith))
      (hH_cont_v_delta.intervalIntegrable_of_Icc (by linarith))]
    ring
  have hmaster : 2 * (Real.pi : ℂ) * I * (L - ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) =
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I) * newmanKernel R ((R : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (R : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) *
        newmanKernel R ((x : ℂ) + (R : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)) -
      (∫ x : ℝ in (-R)..0, H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..0, H ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, H ((-R : ℝ) + (y : ℂ) * I)) := by
    have hcomb : rectBoundaryIntegral (fun z : ℂ => F z * newmanKernel R z) (-δ) R (-R) R -
        rectBoundaryIntegral H (-R) (-δ) (-R) R =
        2 * (Real.pi : ℂ) * I * (L - ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) := by
      rw [hcauchy, hH_zero, sub_zero]
    rw [← hcomb]
    unfold rectBoundaryIntegral
    have hsb := hsplit_horiz (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have hst := hsplit_horiz R (abs_of_pos hR_pos)
    linear_combination hsb - hst - I * hsplit_v_delta
  -- Now bound each of the 9 terms!
  -- Right half (Re z > 0): ‖F z‖ ≤ M / z.re
  have hF_right_le : ∀ z : ℂ, 0 < z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
      ‖F z‖ ≤ M / z.re := by
    intro z hz1 hz2 hz3 hz4
    have hsum_c : Summable (fun n : ℕ => ‖c n / (n : ℂ) ^ ((1 : ℂ) + z)‖) := by
      have hr : Summable (fun n : ℕ => M * (1 / (n : ℝ) ^ (1 + z.re))) :=
        (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left M
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hr
      cases n with
      | zero => simp [hc0]; positivity
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hcast : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by rfl
        rw [norm_div, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
        have hre : ((1 : ℂ) + z).re = 1 + z.re := by simp
        rw [hre, mul_one_div]
        exact div_le_div_of_nonneg_right (hc_bound (m + 1) (by omega)) (by positivity)
    have htail_eq : g z - gN N z = ∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℂ) ^ ((1 : ℂ) + z) := by
      rw [hg_eq z hz1 hz2 hz3 hz4]
      have hsplit := Summable.sum_add_tsum_nat_add (N + 1) (Summable.of_norm hsum_c)
      have hhead : ∑ n ∈ Finset.range (N + 1), c n / (n : ℂ) ^ ((1 : ℂ) + z) = gN N z := by
        dsimp [gN]
        rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), hc0, zero_div, zero_add]
      rw [← hsplit, hhead, add_sub_cancel_left]
    have hshift : Summable (fun k : ℕ => ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℂ) ^ ((1 : ℂ) + z)‖) :=
      (summable_nat_add_iff (N + 1)).mpr hsum_c
    have htail_norm : ‖g z - gN N z‖ ≤ M * ((N : ℝ) ^ (-z.re) / z.re) := by
      rw [htail_eq]
      have h1 : ‖∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℂ) ^ ((1 : ℂ) + z)‖ ≤
          ∑' k : ℕ, ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℂ) ^ ((1 : ℂ) + z)‖ :=
        norm_tsum_le_tsum_norm hshift
      have hr_shift : Summable (fun k : ℕ => M * (1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + z.re))) :=
        ((summable_nat_add_iff (N + 1)).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith))).mul_left M
      have h2 : (∑' k : ℕ, ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℂ) ^ ((1 : ℂ) + z)‖) ≤
          ∑' k : ℕ, M * (1 / ((k + (N + 1) : ℕ) : ℝ) ^ (1 + z.re)) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hshift hr_shift
        have hk_pos : (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) := by positivity
        have hcast : ((k + (N + 1) : ℕ) : ℂ) = (((k + (N + 1) : ℕ) : ℝ) : ℂ) := by rfl
        rw [norm_div, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
        have hre : ((1 : ℂ) + z).re = 1 + z.re := by simp
        rw [hre, mul_one_div]
        exact div_le_div_of_nonneg_right (hc_bound _ (by omega)) (by positivity)
      rw [tsum_mul_left] at h2
      have h3 := mul_le_mul_of_nonneg_left (tsum_tail_rpow_le hN1 hz1) hM
      linarith
    dsimp [F]
    rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    calc ‖g z - gN N z‖ * (N : ℝ) ^ z.re
        ≤ (M * ((N : ℝ) ^ (-z.re) / z.re)) * (N : ℝ) ^ z.re :=
          mul_le_mul_of_nonneg_right htail_norm (Real.rpow_nonneg hN_pos.le _)
      _ = M / z.re * ((N : ℝ) ^ (-z.re) * (N : ℝ) ^ z.re) := by ring
      _ = M / z.re := by rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  -- Left half (Re z < 0): ‖gN N z * N^z‖ ≤ M * (1 / (-z.re) + if 1 ≤ -z.re then 1/N else 1)
  have hH_left_le : ∀ z : ℂ, z.re < 0 →
      ‖gN N z * (N : ℂ) ^ z‖ ≤ M * (1 / (-z.re) + if 1 ≤ -z.re then 1 / (N : ℝ) else 1) := by
    intro z hz
    have hα : 0 < -z.re := by linarith
    have hgn : ‖gN N z‖ ≤ M * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-z.re - 1) := by
      dsimp [gN]
      calc ‖∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ) ^ ((1 : ℂ) + z)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n / (n : ℂ) ^ ((1 : ℂ) + z)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, M * (n : ℝ) ^ (-z.re - 1) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by rfl
            rw [norm_div, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hre : ((1 : ℂ) + z).re = 1 + z.re := by simp
            rw [hre, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, show -(1 + z.re) = -z.re - 1 by ring]
            exact mul_le_mul_of_nonneg_right (hc_bound n (Finset.mem_Icc.mp hn).1)
              (Real.rpow_nonneg hn_pos.le _)
        _ = M * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-z.re - 1) := by rw [← Finset.mul_sum]
    rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hrew : (N : ℝ) ^ z.re = (N : ℝ) ^ (-(-z.re)) := by rw [neg_neg]
    rw [hrew]
    calc ‖gN N z‖ * (N : ℝ) ^ (-(-z.re))
        ≤ (M * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-z.re - 1)) * (N : ℝ) ^ (-(-z.re)) :=
          mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg hN_pos.le _)
      _ = M * ((N : ℝ) ^ (-(-z.re)) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-z.re - 1)) := by ring
      _ ≤ M * (1 / (-z.re) + if 1 ≤ -z.re then 1 / (N : ℝ) else 1) :=
          mul_le_mul_of_nonneg_left (head_rpow_sum_le hN1 hα) hM
  -- Bound 1 & 2: right horizontal edges x ∈ [0, R], y = ±R: each ≤ 3 * M / R
  have hbound_rh : ∀ y : ℝ, |y| = R →
      ‖∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤
        3 * M / R := by
    intro y hy
    have hy_lo : -R ≤ y := by linarith [(abs_le.mp hy.le).1]
    have hy_hi : y ≤ R := (abs_le.mp hy.le).2
    have hpt : ∀ x ∈ Set.uIoc (0 : ℝ) R,
        ‖F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le hR_pos.le] at hx
      rw [norm_mul]
      have hF1 : ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ M / x := by
        simpa using hF_right_le ((x : ℂ) + (y : ℂ) * I) (by simp; exact hx.1)
          (by simp; exact hx.2) (by simp; exact hy_lo) (by simp; exact hy_hi)
      have hK1 : ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * x / R ^ 2 := by
        have h := norm_newmanKernel_horiz_le hR_pos (by rw [abs_of_pos hx.1]; exact hx.2) hy
        rwa [abs_of_pos hx.1] at h
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ * ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖
          ≤ (M / x) * (3 * x / R ^ 2) := mul_le_mul hF1 hK1 (norm_nonneg _) (div_nonneg hM hx.1.le)
        _ = 3 * M / R ^ 2 := by field_simp [hx.1.ne', hR_pos.ne']
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hR_pos] at hni
    calc ‖∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (y : ℂ) * I) * newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖
        ≤ 3 * M / R ^ 2 * R := hni
      _ = 3 * M / R := by field_simp [hR_pos.ne']
  -- Bound 3: right vertical edge x = R, y ∈ [-R, R]: ≤ 6 * M / R
  have hbound_rv :
      ‖∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I) * newmanKernel R ((R : ℂ) + (y : ℂ) * I)‖ ≤
        6 * M / R := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖F ((R : ℂ) + (y : ℂ) * I) * newmanKernel R ((R : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      rw [norm_mul]
      have hF1 : ‖F ((R : ℂ) + (y : ℂ) * I)‖ ≤ M / R := by
        simpa using hF_right_le ((R : ℂ) + (y : ℂ) * I) (by simp; exact hR_pos)
          (by simp) (by simp; exact hy.1.le) (by simp; exact hy.2)
      have hK1 : ‖newmanKernel R ((R : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R :=
        norm_newmanKernel_vert_le hR_pos (abs_of_pos hR_pos) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      calc ‖F ((R : ℂ) + (y : ℂ) * I)‖ * ‖newmanKernel R ((R : ℂ) + (y : ℂ) * I)‖
          ≤ (M / R) * (3 / R) := mul_le_mul hF1 hK1 (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by ring
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    rw [hlen] at hni
    calc ‖∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I) * newmanKernel R ((R : ℂ) + (y : ℂ) * I)‖
        ≤ 3 * M / R ^ 2 * (2 * R) := hni
      _ = 6 * M / R := by field_simp [hR_pos.ne']; ring
  -- Bound 4 & 5: left horizontal edges of H, x ∈ [-R, 0], y = ±R: each ≤ 6 * M / R
  have hbound_lh : ∀ y : ℝ, |y| = R →
      ‖∫ x : ℝ in (-R)..0, H ((x : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    intro y hy
    have hpt : ∀ x ∈ Set.uIoc (-R) 0,
        ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      by_cases hx0 : x = 0
      · subst hx0
        have hK0 : ‖newmanKernel R ((0 : ℂ) + (y : ℂ) * I)‖ ≤ 0 := by
          have := norm_newmanKernel_horiz_le (x := 0) hR_pos (by rw [abs_zero]; exact hR_pos.le) hy
          simpa using this
        have hKeq : ‖newmanKernel R ((0 : ℂ) + (y : ℂ) * I)‖ = 0 :=
          le_antisymm hK0 (norm_nonneg _)
        dsimp [H]
        rw [norm_mul, hKeq, mul_zero]
        positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        dsimp [H]
        rw [norm_mul]
        have hH1 : ‖gN N ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            M * (1 / (-x) + if 1 ≤ -x then 1 / (N : ℝ) else 1) := by
          simpa using hH_left_le ((x : ℂ) + (y : ℂ) * I) (by simp; exact hx_neg)
        have hK1 : ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * (-x) / R ^ 2 := by
          have h := norm_newmanKernel_horiz_le hR_pos
            (by rw [abs_of_neg hx_neg]; linarith [hx.1]) hy
          rwa [abs_of_neg hx_neg] at h
        have hcomb_le : (1 / (-x) + if 1 ≤ -x then 1 / (N : ℝ) else 1) * (3 * (-x) / R ^ 2) ≤
            6 / R ^ 2 := by
          by_cases h1x : 1 ≤ -x
          · rw [ite_eq_left h1x]
            have h1 : 1 / (-x) * (3 * (-x) / R ^ 2) = 3 / R ^ 2 := by
              field_simp [(show -x ≠ 0 by linarith), hR_pos.ne']
            have h2 : (1 / (N : ℝ)) * (3 * (-x) / R ^ 2) ≤ 3 / R ^ 2 := by
              have hxN : -x ≤ (N : ℝ) := by linarith [hx.1]
              have : 3 * (-x) / ((N : ℝ) * R ^ 2) ≤ 3 * (N : ℝ) / ((N : ℝ) * R ^ 2) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              have hrw : (1 / (N : ℝ)) * (3 * (-x) / R ^ 2) = 3 * (-x) / ((N : ℝ) * R ^ 2) := by ring
              have hrw2 : 3 * (N : ℝ) / ((N : ℝ) * R ^ 2) = 3 / R ^ 2 := by
                field_simp [hN_pos.ne', hR_pos.ne']
              linarith
            rw [add_mul, h1]
            have hsum3 : 3 / R ^ 2 + 3 / R ^ 2 = 6 / R ^ 2 := by ring
            linarith
          · rw [ite_eq_right h1x]
            have hx1 : -x ≤ 1 := by linarith
            have h1 : 1 / (-x) * (3 * (-x) / R ^ 2) = 3 / R ^ 2 := by
              field_simp [(show -x ≠ 0 by linarith), hR_pos.ne']
            have h2 : 3 * (-x) / R ^ 2 ≤ 3 / R ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
            rw [add_mul, h1, one_mul]
            have hsum3 : 3 / R ^ 2 + 3 / R ^ 2 = 6 / R ^ 2 := by ring
            linarith
        have hx_neg_pos : 0 < -x := by linarith
        have hM_nn : 0 ≤ M * (1 / (-x) + if 1 ≤ -x then 1 / (N : ℝ) else 1) :=
          mul_nonneg hM (by split_ifs <;> positivity)
        calc ‖gN N ((x : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ *
              ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖
            ≤ (M * (1 / (-x) + if 1 ≤ -x then 1 / (N : ℝ) else 1)) * (3 * (-x) / R ^ 2) :=
              mul_le_mul hH1 hK1 (norm_nonneg _) hM_nn
          _ = M * ((1 / (-x) + if 1 ≤ -x then 1 / (N : ℝ) else 1) * (3 * (-x) / R ^ 2)) := by ring
          _ ≤ M * (6 / R ^ 2) := mul_le_mul_of_nonneg_left hcomb_le hM
          _ = 6 * M / R ^ 2 := by ring
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(0 : ℝ) - -R| = R := by rw [zero_sub, neg_neg, abs_of_pos hR_pos]
    rw [hlen] at hni
    calc ‖∫ x : ℝ in (-R)..0, H ((x : ℂ) + (y : ℂ) * I)‖
        ≤ 6 * M / R ^ 2 * R := hni
      _ = 6 * M / R := by field_simp [hR_pos.ne']
  -- Bound 6: left vertical edge of H, x = -R, y ∈ [-R, R]: ≤ 12 * M / R
  have hbound_lv :
      ‖∫ y : ℝ in (-R)..R, H ((-R : ℝ) + (y : ℂ) * I)‖ ≤ 12 * M / R := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖H ((-R : ℝ) + (y : ℂ) * I)‖ ≤ 6 * M / R ^ 2 := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      dsimp [H]
      rw [norm_mul]
      have hH1 : ‖gN N ((-R : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          M * (2 / R) := by
        have h := hH_left_le (((-R : ℝ) : ℂ) + (y : ℂ) * I) (by simp; exact hR_pos)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, neg_neg] at h
        rw [ite_eq_left (by linarith : 1 ≤ R)] at h
        have hNinv : 1 / (N : ℝ) ≤ 1 / R := one_div_le_one_div_of_le hR_pos hNR
        calc ‖gN N ((-R : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖
            ≤ M * (1 / R + 1 / (N : ℝ)) := h
          _ ≤ M * (1 / R + 1 / R) := mul_le_mul_of_nonneg_left (by linarith) hM
          _ = M * (2 / R) := by ring
      have hK1 : ‖newmanKernel R ((-R : ℝ) + (y : ℂ) * I)‖ ≤ 3 / R :=
        norm_newmanKernel_vert_le hR_pos (by rw [abs_neg, abs_of_pos hR_pos])
          (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      calc ‖gN N ((-R : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            ‖newmanKernel R ((-R : ℝ) + (y : ℂ) * I)‖
          ≤ (M * (2 / R)) * (3 / R) := mul_le_mul hH1 hK1 (norm_nonneg _) (by positivity)
        _ = 6 * M / R ^ 2 := by ring
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    rw [hlen] at hni
    calc ‖∫ y : ℝ in (-R)..R, H ((-R : ℝ) + (y : ℂ) * I)‖
        ≤ 6 * M / R ^ 2 * (2 * R) := hni
      _ = 12 * M / R := by field_simp [hR_pos.ne']; ring
  -- Bound 7 & 8: left horizontal edges of g, x ∈ [-δ, 0], y = ±R
  have hbound_g_bot :
      ‖∫ x : ℝ in (-δ)..0, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ B_bot / Real.log (N : ℝ) := by
    have hnorm : ‖∫ x : ℝ in (-δ)..0, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
          (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
        ∫ x : ℝ in (-δ)..0, B_bot * (N : ℝ) ^ x := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (a := -δ) (b := 0) (by linarith)
        (f := fun x : ℝ => g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
          (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      refine le_trans h1 ?_
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hG_cont_h (-R) (by rw [abs_neg, abs_of_pos hR_pos])).norm.intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul (continuousOn_const.rpow continuousOn_id (fun _ _ => Or.inl hN_pos.ne'))).intervalIntegrable_of_Icc (by linarith))
        (fun x hx => ?_)
      have hrew : g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
            newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
          (g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
            (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by ring
      rw [hrew, norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      have hre : ((x : ℂ) + ((-R : ℝ) : ℂ) * I).re = x := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hBbot x hx) (Real.rpow_nonneg hN_pos.le _)
    rw [intervalIntegral.integral_const_mul] at hnorm
    calc _ ≤ B_bot * ∫ x : ℝ in (-δ)..0, (N : ℝ) ^ x := hnorm
      _ ≤ B_bot * (1 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (integral_rpow_neg_delta_zero hN2 hδ_pos) hBbot_nn
      _ = B_bot / Real.log (N : ℝ) := by ring
  have hbound_g_top :
      ‖∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (R : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) *
        newmanKernel R ((x : ℂ) + (R : ℂ) * I)‖ ≤ B_top / Real.log (N : ℝ) := by
    have hnorm : ‖∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (R : ℂ) * I) *
          (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I)‖ ≤
        ∫ x : ℝ in (-δ)..0, B_top * (N : ℝ) ^ x := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (a := -δ) (b := 0) (by linarith)
        (f := fun x : ℝ => g ((x : ℂ) + (R : ℂ) * I) *
          (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I))
      refine le_trans h1 ?_
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hG_cont_h R (abs_of_pos hR_pos)).norm.intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul (continuousOn_const.rpow continuousOn_id (fun _ _ => Or.inl hN_pos.ne'))).intervalIntegrable_of_Icc (by linarith))
        (fun x hx => ?_)
      have hrew : g ((x : ℂ) + (R : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) *
            newmanKernel R ((x : ℂ) + (R : ℂ) * I) =
          (g ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I)) *
            (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) := by ring
      rw [hrew, norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      have hre : ((x : ℂ) + (R : ℂ) * I).re = x := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hBtop x hx) (Real.rpow_nonneg hN_pos.le _)
    rw [intervalIntegral.integral_const_mul] at hnorm
    calc _ ≤ B_top * ∫ x : ℝ in (-δ)..0, (N : ℝ) ^ x := hnorm
      _ ≤ B_top * (1 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (integral_rpow_neg_delta_zero hN2 hδ_pos) hBtop_nn
      _ = B_top / Real.log (N : ℝ) := by ring
  -- Bound 9: left vertical edge of g, x = -δ, y ∈ [-R, R]: ≤ 2 * R * B_v * N^(-δ)
  have hbound_g_v :
      ‖∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)‖ ≤ 2 * R * B_v * (N : ℝ) ^ (-δ) := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
          newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)‖ ≤ B_v * (N : ℝ) ^ (-δ) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hrew : g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
            newmanKernel R ((-δ : ℝ) + (y : ℂ) * I) =
          (g ((-δ : ℝ) + (y : ℂ) * I) * newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)) *
            (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) := by ring
      rw [hrew, norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      have hre : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re = -δ := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hBv y ⟨hy.1.le, hy.2⟩) (Real.rpow_nonneg hN_pos.le _)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    rw [hlen] at hni
    linarith
  -- Combine all 9 bounds via triangle inequality on hmaster
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (L - ∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ))‖ =
      2 * Real.pi * ‖(∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) - L‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, norm_sub_rev]
  have htri : 2 * Real.pi * ‖(∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) - L‖ ≤
      36 * M / R + 2 * R * B_v * (N : ℝ) ^ (-δ) + (B_top + B_bot) / Real.log (N : ℝ) := by
    rw [← hnorm_lhs, hmaster]
    have h1 := hbound_rh (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have h2 := hbound_rh R (abs_of_pos hR_pos)
    have h3 := hbound_rv
    have h4 := hbound_g_bot
    have h5 := hbound_g_top
    have h6 := hbound_g_v
    have h7 := hbound_lh (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have h8 := hbound_lh R (abs_of_pos hR_pos)
    have h9 := hbound_lv
    have hI_mul : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
    have hle := norm_nine_terms_le
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I) * newmanKernel R ((x : ℂ) + (R : ℂ) * I))
      (I * (∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I) * newmanKernel R ((R : ℂ) + (y : ℂ) * I)))
      (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        newmanKernel R ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (∫ x : ℝ in (-δ)..0, g ((x : ℂ) + (R : ℂ) * I) * (N : ℂ) ^ ((x : ℂ) + (R : ℂ) * I) *
        newmanKernel R ((x : ℂ) + (R : ℂ) * I))
      (I * (∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + (y : ℂ) * I) * (N : ℂ) ^ (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)))
      (∫ x : ℝ in (-R)..0, H ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (∫ x : ℝ in (-R)..0, H ((x : ℂ) + (R : ℂ) * I))
      (I * (∫ y : ℝ in (-R)..R, H ((-R : ℝ) + (y : ℂ) * I)))
    rw [hI_mul, hI_mul, hI_mul] at hle
    have hsumB : B_bot / Real.log (N : ℝ) + B_top / Real.log (N : ℝ) =
        (B_top + B_bot) / Real.log (N : ℝ) := by ring
    have hsumM : 3 * M / R + 3 * M / R + 6 * M / R + 6 * M / R + 6 * M / R + 12 * M / R =
        36 * M / R := by ring
    linarith [hle, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsumB, hsumM]
  rw [dist_eq_norm]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖(∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) - L‖ ≤
      36 * M / (2 * Real.pi * R) +
      (2 * R * B_v * (N : ℝ) ^ (-δ) + (B_top + B_bot) / Real.log (N : ℝ)) / (2 * Real.pi) := by
    rw [← le_div_iff₀' h2pi_pos] at htri
    calc ‖(∑ n ∈ Finset.Icc 1 N, c n / (n : ℂ)) - L‖
        ≤ (36 * M / R + 2 * R * B_v * (N : ℝ) ^ (-δ) +
            (B_top + B_bot) / Real.log (N : ℝ)) / (2 * Real.pi) := htri
      _ = 36 * M / (2 * Real.pi * R) +
            (2 * R * B_v * (N : ℝ) ^ (-δ) + (B_top + B_bot) / Real.log (N : ℝ)) / (2 * Real.pi) := by
          field_simp [hR_pos.ne', Real.pi_pos.ne']
          ring
  have herr_lt := hN₁ N hN_ge1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    positivity)] at herr_lt
  linarith

end HeathBrown2001
