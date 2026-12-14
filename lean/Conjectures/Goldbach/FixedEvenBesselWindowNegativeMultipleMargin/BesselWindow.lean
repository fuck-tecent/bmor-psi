import Mathlib

/-!
# Bessel Window Basic Analysis (`BesselWindow`)

Defines `gWin`, `MWin`, `WWin` matching the frozen statement of
`FixedEvenBesselWindowNegativeMultipleMargin`, and establishes:
- Cosine representation, evenness, continuity, and strict positivity at `0` of `gWin B`.
- Exponential tail decay `|gWin B y| ≤ C * exp (-(77/100) * |y|)` via Cauchy's theorem
  on a horizontal strip.
- Convergence and positivity of `MWin B (1/2)` and `MWin B (3/2)`, with `0 < a < 1/2`.
- Pointwise upper bounds for `WWin B a x`, a short strictly positive interval `[u₁, u₂] ⊂ (0, 1)`,
  and summability of the multiple-row series `j ↦ T (j + 3)`.
-/

noncomputable section

namespace FixedEvenBesselMargin

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators

def gWin (B y : ℝ) : ℝ :=
  ((∫ t : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
    Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re) / (2 * Real.pi)

def MWin (B c : ℝ) : ℝ :=
  ∫ y : ℝ, Real.exp (c * y) * (gWin B y) ^ 2

def WWin (B a x : ℝ) : ℝ :=
  if 0 < x then
    (x / a) ^ (-(1 / 2) : ℝ) * (gWin B (Real.log (x / a))) ^ 2 / (a * MWin B (1 / 2))
  else 0

def aWin (B : ℝ) : ℝ := MWin B (1 / 2) / (2 * MWin B (3 / 2))

lemma abs_le_cosh_two (t : ℝ) : |t| ≤ Real.cosh (2 * t) := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : 1 - 2 * t ≤ Real.exp (-(2 * t)) := by linarith [Real.add_one_le_exp (-(2 * t))]
  have hpos1 : 0 ≤ Real.exp (2 * t) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ Real.exp (-(2 * t)) := (Real.exp_pos _).le
  rw [Real.cosh_eq]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith
  · rw [abs_of_neg ht]; linarith

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-c * (-t))) (Set.Iic 0) := by
    have hcomp : IntegrableOn (fun t : ℝ => Real.exp (c * t)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic hc 0
    exact hcomp.congr_fun (fun t _ => by ring_nf) measurableSet_Iic
  have h1' : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Ioi 0) :=
    h1.congr_fun (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  have h2' : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iic 0) :=
    h2.congr_fun (fun t ht => by rw [abs_of_nonpos (Set.mem_Iic.mp ht)]) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2'.union h1'

lemma integrable_exp_neg_mul_cosh {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * Real.cosh (2 * t))) := by
  refine (integrable_exp_neg_mul_abs hc).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with t
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_le_cosh_two t])

lemma integrable_gWin_integrand (B y : ℝ) :
    Integrable (fun t : ℝ => (Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
      Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)) := by
  refine (integrable_exp_neg_mul_cosh (Real.exp_pos (-B))).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      have : -((t * y : ℝ) : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]

lemma gWin_eq_cos (B y : ℝ) :
    gWin B y = (∫ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) * Real.cos (t * y)) /
      (2 * Real.pi) := by
  unfold gWin
  congr 1
  have hre : (∫ t : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
      Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re =
      ∫ t : ℝ, ((Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
        Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re :=
    (Complex.reCLM.integral_comp_comm (integrable_gWin_integrand B y)).symm
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hce : -((t * y : ℝ) : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hce, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma gWin_even (B y : ℝ) : gWin B (-y) = gWin B y := by
  rw [gWin_eq_cos, gWin_eq_cos]
  have hint : (∫ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) * Real.cos (t * -y)) =
      ∫ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) * Real.cos (t * y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_neg, Real.cos_neg]
  rw [hint]

lemma continuous_gWin (B : ℝ) : Continuous (gWin B) := by
  have hfun : gWin B = fun y =>
      (∫ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) * Real.cos (t * y)) /
        (2 * Real.pi) := funext (gWin_eq_cos B)
  rw [hfun]
  refine Continuous.div_const ?_ _
  refine continuous_of_dominated (bound := fun t => Real.exp (-Real.exp (-B) * Real.cosh (2 * t)))
    ?_ ?_ (integrable_exp_neg_mul_cosh (Real.exp_pos (-B))) ?_
  · intro y; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro y
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · filter_upwards with t
    fun_prop

lemma gWin_zero_pos (B : ℝ) : 0 < gWin B 0 := by
  rw [gWin_eq_cos]
  apply div_pos _ (by positivity)
  have h1 : ∀ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) * Real.cos (t * 0) =
      Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) := fun t => by simp
  simp_rw [h1]
  have hint : Integrable (fun t : ℝ => Real.exp (-Real.exp (-B) * Real.cosh (2 * t))) :=
    integrable_exp_neg_mul_cosh (Real.exp_pos (-B))
  have hle : (∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-Real.exp (-B) * Real.cosh (2 * t))) ≤
      ∫ t : ℝ, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
  have hpos : 0 < ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) := by
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-Real.exp (-B) * Real.cosh 2) ≤ Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) := by
      intro t ht
      apply Real.exp_le_exp.mpr
      have hcosh : Real.cosh (2 * t) ≤ Real.cosh 2 := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by norm_num)]
        linarith [ht.2]
      nlinarith [Real.exp_pos (-B)]
    have hc : 0 < Real.exp (-Real.exp (-B) * Real.cosh 2) := Real.exp_pos _
    calc 0 < ∫ _t in Set.Icc (0 : ℝ) 1, Real.exp (-Real.exp (-B) * Real.cosh 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
          positivity
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc hlow
  linarith

private lemma re_cosh_add_mul_I (x v : ℝ) :
    (Complex.cosh (2 * ((x : ℂ) + (v : ℂ) * Complex.I))).re =
      Real.cosh (2 * x) * Real.cos (2 * v) := by
  have h : 2 * ((x : ℂ) + (v : ℂ) * Complex.I) = ((2 * x : ℝ) : ℂ) + ((2 * v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]

private lemma norm_contour_integrand (B y x v : ℝ) :
    ‖Complex.exp (-(Real.exp (-B) : ℂ) * Complex.cosh (2 * ((x : ℂ) + (v : ℂ) * Complex.I)) -
      ((y : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I)) * Complex.I)‖ =
      Real.exp (-Real.exp (-B) * Real.cosh (2 * x) * Real.cos (2 * v) + y * v) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(Real.exp (-B) : ℂ) * Complex.cosh (2 * ((x : ℂ) + (v : ℂ) * Complex.I))).re =
      -Real.exp (-B) * Real.cosh (2 * x) * Real.cos (2 * v) := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, re_cosh_add_mul_I]
    ring
  have h2 : (((y : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I)) * Complex.I).re = -(y * v) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.sub_re, h1, h2]
  ring

private lemma cos_two_ge_of_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (-(77 / 100 : ℝ)) 0) :
    Real.cos (154 / 100 : ℝ) ≤ Real.cos (2 * v) := by
  have hpi : (154 / 100 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  rw [← Real.cos_neg (2 * v)]
  have h1 : -(2 * v) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hv.2], by linarith [hv.1, hpi]⟩
  have h2 : (154 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by norm_num, by linarith [hpi]⟩
  exact Real.strictAntiOn_cos.antitoneOn h1 h2 (by linarith [hv.1])

lemma gWin_abs_le_exp_decay (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, |gWin B y| ≤ C * Real.exp (-(77 / 100 : ℝ) * |y|) := by
  set c0 : ℝ := Real.cos (154 / 100 : ℝ)
  have hc0 : 0 < c0 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_d2]
  set δ : ℝ := Real.exp (-B) * c0
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) hc0
  have hint_shift : Integrable (fun x : ℝ => Real.exp (-δ * Real.cosh (2 * x))) :=
    integrable_exp_neg_mul_cosh hδ
  set I0 : ℝ := ∫ x : ℝ, Real.exp (-δ * Real.cosh (2 * x))
  have hI0_pos : 0 < I0 := by
    have hle : (∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-δ * Real.cosh (2 * x))) ≤ I0 :=
      setIntegral_le_integral hint_shift (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hlow : 0 < ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-δ * Real.cosh (2 * x)) := by
      have hc : 0 < Real.exp (-δ * Real.cosh 2) := Real.exp_pos _
      calc 0 < ∫ _x in Set.Icc (0 : ℝ) 1, Real.exp (-δ * Real.cosh 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
            positivity
        _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-δ * Real.cosh (2 * x)) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_shift.integrableOn
              measurableSet_Icc fun x hx => by
                apply Real.exp_le_exp.mpr
                have hcosh : Real.cosh (2 * x) ≤ Real.cosh 2 := by
                  rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hx.1]),
                    abs_of_nonneg (by norm_num)]
                  linarith [hx.2]
                nlinarith
    linarith
  refine ⟨I0 / (2 * Real.pi), by positivity, ?_⟩
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → |gWin B y| ≤ I0 / (2 * Real.pi) * Real.exp (-(77 / 100 : ℝ) * y) by
    intro y
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact hnonneg y hy
    · rw [← gWin_even, abs_of_neg hy]; exact hnonneg (-y) (by linarith)
  intro y hy
  let f : ℂ → ℂ := fun w =>
    Complex.exp (-(Real.exp (-B) : ℂ) * Complex.cosh (2 * w) - ((y : ℂ) * w) * Complex.I)
  have hf_diff : Differentiable ℂ f := by
    dsimp only [f]; fun_prop
  have htop_eq : ∀ x : ℝ, f ((x : ℂ) + (0 : ℝ) * Complex.I) =
      (Real.exp (-Real.exp (-B) * Real.cosh (2 * x)) : ℂ) *
        Complex.exp (-((x * y : ℝ) : ℂ) * Complex.I) := by
    intro x
    simp only [f, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_cosh,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, sub_eq_add_neg, Complex.exp_add,
      Complex.ofReal_exp]
    congr 2; push_cast; ring
  have htop_int : Integrable (fun x : ℝ => f ((x : ℂ) + (0 : ℝ) * Complex.I)) := by
    simp_rw [htop_eq]; exact integrable_gWin_integrand B y
  set v0 : ℝ := -(77 / 100 : ℝ)
  have hv0_eq : v0 = -(77 / 100 : ℝ) := rfl
  have hbot_int : Integrable (fun x : ℝ => f ((x : ℂ) + (v0 : ℂ) * Complex.I)) := by
    refine (hint_shift.mul_const (Real.exp (v0 * y))).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by dsimp only [f]; fun_prop)
    · filter_upwards with x
      have hnorm := norm_contour_integrand B y x v0
      dsimp only [f]
      rw [hnorm, hv0_eq, show 2 * (-(77 / 100 : ℝ)) = -(154 / 100 : ℝ) by ring, Real.cos_neg]
      have : -Real.exp (-B) * Real.cosh (2 * x) * c0 + y * -(77 / 100 : ℝ) =
          (-δ * Real.cosh (2 * x)) + (-(77 / 100 : ℝ) * y) := by dsimp [δ]; ring
      rw [this, Real.exp_add]
  -- Cauchy rectangle identity on [-R, R] × [v0, 0]
  have hrect (R : ℝ) (_hR : 0 ≤ R) :
      (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (0 : ℝ) * Complex.I)) =
      (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (v0 : ℂ) * Complex.I)) +
      Complex.I * (∫ v : ℝ in v0..0, f ((R : ℂ) + (v : ℂ) * Complex.I)) -
      Complex.I * (∫ v : ℝ in v0..0, f (((-R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) := by
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (((-R : ℝ) : ℂ) + (v0 : ℂ) * Complex.I) ((R : ℂ) + (0 : ℝ) * Complex.I)
      hf_diff.differentiableOn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul, Complex.ofReal_zero, Complex.zero_re,
      Complex.zero_im, sub_self] at hcauchy
    linear_combination -hcauchy
  have hside_tendsto (s : ℝ) (hs : |s| = 1) :
      Tendsto (fun R : ℝ =>
        ∫ v : ℝ in v0..0, f (((s * R : ℝ) : ℂ) + (v : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => (77 / 100 : ℝ) * Real.exp (-δ * R)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      have hbound : ∀ v ∈ Set.uIoc v0 0,
          ‖f (((s * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ Real.exp (-δ * R) := by
        intro v hv
        rw [hv0_eq, Set.uIoc_of_le (by norm_num)] at hv
        have hvIcc : v ∈ Set.Icc (-(77 / 100 : ℝ)) 0 := ⟨hv.1.le, hv.2⟩
        dsimp only [f]
        rw [norm_contour_integrand]
        apply Real.exp_le_exp.mpr
        have hcos := cos_two_ge_of_mem_Icc hvIcc
        have hcosh : R ≤ Real.cosh (2 * (s * R)) := by
          have := abs_le_cosh_two (s * R)
          rw [abs_mul, hs, one_mul, abs_of_nonneg hR] at this
          exact this
        have hy_v : y * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy hvIcc.2
        have h1 : δ * R ≤ Real.exp (-B) * Real.cosh (2 * (s * R)) * Real.cos (2 * v) := by
          dsimp [δ]
          calc Real.exp (-B) * c0 * R
              ≤ Real.exp (-B) * c0 * Real.cosh (2 * (s * R)) :=
                mul_le_mul_of_nonneg_left hcosh (by positivity)
            _ = Real.exp (-B) * Real.cosh (2 * (s * R)) * c0 := by ring
            _ ≤ Real.exp (-B) * Real.cosh (2 * (s * R)) * Real.cos (2 * v) :=
                mul_le_mul_of_nonneg_left hcos (by positivity)
        linarith
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [hv0_eq] at hint_bound
      simpa only [sub_neg_eq_add, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 77 / 100),
        mul_comm] using hint_bound
    · have h0 : Tendsto (fun R : ℝ => Real.exp (-δ * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using h0.const_mul (77 / 100 : ℝ)
  have htop_lim : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (0 : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, f ((x : ℂ) + (0 : ℝ) * Complex.I))) :=
    intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hbot_lim : Tendsto (fun R : ℝ =>
      ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (v0 : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, f ((x : ℂ) + (v0 : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id
  have hside1 := (hside_tendsto 1 (by norm_num)).const_mul Complex.I
  have hside2 := (hside_tendsto (-1) (by norm_num)).const_mul Complex.I
  have hrhs_lim : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (v0 : ℂ) * Complex.I)) +
      Complex.I * (∫ v : ℝ in v0..0, f ((R : ℂ) + (v : ℂ) * Complex.I)) -
      Complex.I * (∫ v : ℝ in v0..0, f (((-R : ℝ) : ℂ) + (v : ℂ) * Complex.I)))
      atTop (𝓝 (∫ x : ℝ, f ((x : ℂ) + (v0 : ℂ) * Complex.I))) := by
    have := (hbot_lim.add hside1).sub hside2
    simpa only [one_mul, neg_one_mul, mul_zero, add_zero, sub_zero] using this
  have heq_int : (∫ x : ℝ, f ((x : ℂ) + (0 : ℝ) * Complex.I)) =
      ∫ x : ℝ, f ((x : ℂ) + (v0 : ℂ) * Complex.I) := by
    refine tendsto_nhds_unique htop_lim (hrhs_lim.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have hnorm_eq : ‖∫ x : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * x)) : ℂ) *
      Complex.exp (-((x * y : ℝ) : ℂ) * Complex.I)‖ ≤ I0 * Real.exp (-(77 / 100 : ℝ) * y) := by
    have hrew : (∫ x : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * x)) : ℂ) *
        Complex.exp (-((x * y : ℝ) : ℂ) * Complex.I)) =
        ∫ x : ℝ, f ((x : ℂ) + (0 : ℝ) * Complex.I) := by
      simp_rw [htop_eq]
    rw [hrew, heq_int]
    calc ‖∫ x : ℝ, f ((x : ℂ) + (v0 : ℂ) * Complex.I)‖
        ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (v0 : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, Real.exp (-δ * Real.cosh (2 * x)) * Real.exp (-(77 / 100 : ℝ) * y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          change ‖Complex.exp (-(Real.exp (-B) : ℂ) * Complex.cosh (2 * ((x : ℂ) + (v0 : ℂ) * Complex.I)) -
            ((y : ℂ) * ((x : ℂ) + (v0 : ℂ) * Complex.I)) * Complex.I)‖ =
            Real.exp (-δ * Real.cosh (2 * x)) * Real.exp (-(77 / 100 : ℝ) * y)
          rw [norm_contour_integrand, hv0_eq, show 2 * (-(77 / 100 : ℝ)) = -(154 / 100 : ℝ) by ring,
            Real.cos_neg, ← Real.exp_add]
          have hδ_eq : δ = Real.exp (-B) * Real.cos (154 / 100 : ℝ) := rfl
          rw [hδ_eq]
          exact congrArg Real.exp (by ring)
      _ = I0 * Real.exp (-(77 / 100 : ℝ) * y) := integral_mul_const _ _
  unfold gWin
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Complex.abs_re_le_norm _).trans hnorm_eq

lemma integrable_MWin (B c : ℝ) (hc : |c| < 154 / 100) :
    Integrable (fun y : ℝ => Real.exp (c * y) * (gWin B y) ^ 2) := by
  obtain ⟨C, hC, hdec⟩ := gWin_abs_le_exp_decay B
  have hgap : 0 < 154 / 100 - |c| := by linarith
  refine ((integrable_exp_neg_mul_abs hgap).const_mul (C ^ 2)).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by have := continuous_gWin B; fun_prop)
  · filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hg : (gWin B y) ^ 2 ≤ (C * Real.exp (-(77 / 100 : ℝ) * |y|)) ^ 2 := by
      rw [← sq_abs (gWin B y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdec y) 2
    have hcy : c * y ≤ |c| * |y| := by
      calc c * y ≤ |c * y| := le_abs_self _
        _ = |c| * |y| := abs_mul c y
    calc Real.exp (c * y) * (gWin B y) ^ 2
        ≤ Real.exp (|c| * |y|) * (C * Real.exp (-(77 / 100 : ℝ) * |y|)) ^ 2 :=
          mul_le_mul (Real.exp_le_exp.mpr hcy) hg (sq_nonneg _) (Real.exp_pos _).le
      _ = C ^ 2 * Real.exp (-(154 / 100 - |c|) * |y|) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (Real.exp (|c| * |y|)), mul_assoc,
            ← Real.exp_add]
          congr 2; push_cast; ring

lemma MWin_pos (B c : ℝ) (hc : |c| < 154 / 100) : 0 < MWin B c := by
  unfold MWin
  have hcont : Continuous (fun y : ℝ => Real.exp (c * y) * (gWin B y) ^ 2) := by
    have := continuous_gWin B; fun_prop
  have h0 : 0 < Real.exp (c * 0) * (gWin B 0) ^ 2 := by
    simp [pow_pos (gWin_zero_pos B) 2]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    ((Real.exp (c * 0) * (gWin B 0) ^ 2) / 2) (by linarith)
  have hlow : ∀ y ∈ Set.Icc (0 : ℝ) (δ / 2),
      (Real.exp (c * 0) * (gWin B 0) ^ 2) / 2 ≤ Real.exp (c * y) * (gWin B y) ^ 2 := by
    intro y hy
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; linarith [hy.2]
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  have hint := integrable_MWin B c hc
  have hle : (∫ y in Set.Icc (0 : ℝ) (δ / 2), Real.exp (c * y) * (gWin B y) ^ 2) ≤
      ∫ y : ℝ, Real.exp (c * y) * (gWin B y) ^ 2 :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hpos : 0 < ∫ y in Set.Icc (0 : ℝ) (δ / 2), Real.exp (c * y) * (gWin B y) ^ 2 := by
    calc 0 < ∫ _y in Set.Icc (0 : ℝ) (δ / 2), (Real.exp (c * 0) * (gWin B 0) ^ 2) / 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          have hg0 := gWin_zero_pos B
          have hlen : 0 < δ / 2 - 0 := by linarith
          positivity
      _ ≤ ∫ y in Set.Icc (0 : ℝ) (δ / 2), Real.exp (c * y) * (gWin B y) ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Icc hlow
  linarith

lemma MWin_eq_cosh (B c : ℝ) (hc : |c| < 154 / 100) :
    MWin B c = ∫ y : ℝ, Real.cosh (c * y) * (gWin B y) ^ 2 := by
  have hneg : MWin B c = ∫ y : ℝ, Real.exp (-(c * y)) * (gWin B y) ^ 2 := by
    unfold MWin
    rw [← integral_neg_eq_self (fun y : ℝ => Real.exp (c * y) * (gWin B y) ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [gWin_even, mul_neg]
  have hint1 : Integrable (fun y : ℝ => Real.exp (c * y) * (gWin B y) ^ 2) := integrable_MWin B c hc
  have hint2 : Integrable (fun y : ℝ => Real.exp (-(c * y)) * (gWin B y) ^ 2) := by
    have := integrable_MWin B (-c) (by simpa [abs_neg] using hc)
    exact this.congr (Filter.Eventually.of_forall fun y => by dsimp only; ring_nf)
  have h2 : 2 * MWin B c = ∫ y : ℝ, (Real.exp (c * y) + Real.exp (-(c * y))) * (gWin B y) ^ 2 := by
    calc 2 * MWin B c = MWin B c + MWin B c := by ring
      _ = (∫ y : ℝ, Real.exp (c * y) * (gWin B y) ^ 2) +
            (∫ y : ℝ, Real.exp (-(c * y)) * (gWin B y) ^ 2) := by
            conv_lhs => rhs; rw [hneg]
            rfl
      _ = ∫ y : ℝ, (Real.exp (c * y) * (gWin B y) ^ 2 + Real.exp (-(c * y)) * (gWin B y) ^ 2) :=
            (integral_add hint1 hint2).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have h3 : (∫ y : ℝ, Real.cosh (c * y) * (gWin B y) ^ 2) =
      (∫ y : ℝ, (Real.exp (c * y) + Real.exp (-(c * y))) * (gWin B y) ^ 2) / 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.cosh_eq]; ring
  linarith

lemma MWin_half_lt_three_halves (B : ℝ) : MWin B (1 / 2) < MWin B (3 / 2) := by
  have hc1 : |(1 / 2 : ℝ)| < 154 / 100 := by norm_num
  have hc3 : |(3 / 2 : ℝ)| < 154 / 100 := by norm_num
  rw [MWin_eq_cosh B (1 / 2) hc1, MWin_eq_cosh B (3 / 2) hc3]
  have hint1 : Integrable (fun y : ℝ => Real.cosh ((1 / 2 : ℝ) * y) * (gWin B y) ^ 2) := by
    have ha := integrable_MWin B (1 / 2) hc1
    have hb := integrable_MWin B (-(1 / 2)) (by norm_num)
    exact ((ha.add hb).div_const 2).congr (Filter.Eventually.of_forall fun y => by
      change (Real.exp ((1 / 2 : ℝ) * y) * (gWin B y) ^ 2 +
        Real.exp (-(1 / 2 : ℝ) * y) * (gWin B y) ^ 2) / 2 =
        Real.cosh ((1 / 2 : ℝ) * y) * (gWin B y) ^ 2
      rw [Real.cosh_eq, neg_mul]; ring)
  have hint3 : Integrable (fun y : ℝ => Real.cosh ((3 / 2 : ℝ) * y) * (gWin B y) ^ 2) := by
    have ha := integrable_MWin B (3 / 2) hc3
    have hb := integrable_MWin B (-(3 / 2)) (by norm_num)
    exact ((ha.add hb).div_const 2).congr (Filter.Eventually.of_forall fun y => by
      change (Real.exp ((3 / 2 : ℝ) * y) * (gWin B y) ^ 2 +
        Real.exp (-(3 / 2 : ℝ) * y) * (gWin B y) ^ 2) / 2 =
        Real.cosh ((3 / 2 : ℝ) * y) * (gWin B y) ^ 2
      rw [Real.cosh_eq, neg_mul]; ring)
  have hdiff_nonneg : ∀ y : ℝ, 0 ≤ (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) *
      (gWin B y) ^ 2 := by
    intro y
    apply mul_nonneg _ (sq_nonneg _)
    have : Real.cosh ((1 / 2 : ℝ) * y) ≤ Real.cosh ((3 / 2 : ℝ) * y) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      nlinarith [abs_nonneg y]
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuous_gWin B).continuousAt
    (gWin B 0 / 2) (by linarith [gWin_zero_pos B])
  have hg_low : ∀ y ∈ Set.Icc (δ / 4) (δ / 2), gWin B 0 / 2 ≤ gWin B y := by
    intro y hy
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  have hcosh_diff_eq : ∀ t : ℝ,
      Real.cosh ((3 / 2 : ℝ) * t) - Real.cosh ((1 / 2 : ℝ) * t) =
        2 * Real.sinh t * Real.sinh ((1 / 2 : ℝ) * t) := by
    intro t
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp ((3 / 2 : ℝ) * t) = Real.exp t * Real.exp ((1 / 2 : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-((3 / 2 : ℝ) * t)) = Real.exp (-t) * Real.exp (-((1 / 2 : ℝ) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp t * Real.exp (-((1 / 2 : ℝ) * t)) = Real.exp ((1 / 2 : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) = Real.exp (-((1 / 2 : ℝ) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show 2 * ((Real.exp t - Real.exp (-t)) / 2) *
        ((Real.exp ((1 / 2 : ℝ) * t) - Real.exp (-((1 / 2 : ℝ) * t))) / 2) =
        (Real.exp t * Real.exp ((1 / 2 : ℝ) * t) - Real.exp t * Real.exp (-((1 / 2 : ℝ) * t)) -
         Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) +
         Real.exp (-t) * Real.exp (-((1 / 2 : ℝ) * t))) / 2 by ring]
  have hstrict : 0 < ∫ y : ℝ, (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) *
      (gWin B y) ^ 2 := by
    have hint_diff : Integrable (fun y : ℝ =>
        (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) * (gWin B y) ^ 2) :=
      (hint3.sub hint1).congr (Filter.Eventually.of_forall fun y => by
        change Real.cosh ((3 / 2 : ℝ) * y) * (gWin B y) ^ 2 -
          Real.cosh ((1 / 2 : ℝ) * y) * (gWin B y) ^ 2 = _
        ring)
    have hle := setIntegral_le_integral (s := Set.Icc (δ / 4) (δ / 2)) hint_diff
      (Filter.Eventually.of_forall hdiff_nonneg)
    have hcosh_gap : 0 < Real.cosh ((3 / 2 : ℝ) * (δ / 4)) - Real.cosh ((1 / 2 : ℝ) * (δ / 4)) := by
      rw [hcosh_diff_eq]
      exact mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith)))
        (Real.sinh_pos_iff.mpr (by linarith))
    set c_lo := (Real.cosh ((3 / 2 : ℝ) * (δ / 4)) - Real.cosh ((1 / 2 : ℝ) * (δ / 4))) *
      (gWin B 0 / 2) ^ 2
    have hc_lo : 0 < c_lo := mul_pos hcosh_gap (pow_pos (by linarith [gWin_zero_pos B]) 2)
    have hlow_on : ∀ y ∈ Set.Icc (δ / 4) (δ / 2),
        c_lo ≤ (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) * (gWin B y) ^ 2 := by
      intro y hy
      have hcd : Real.cosh ((3 / 2 : ℝ) * (δ / 4)) - Real.cosh ((1 / 2 : ℝ) * (δ / 4)) ≤
          Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y) := by
        rw [hcosh_diff_eq, hcosh_diff_eq]
        have hs1 : Real.sinh (δ / 4) ≤ Real.sinh y := Real.sinh_le_sinh.mpr hy.1
        have hs2 : Real.sinh ((1 / 2 : ℝ) * (δ / 4)) ≤ Real.sinh ((1 / 2 : ℝ) * y) :=
          Real.sinh_le_sinh.mpr (by linarith [hy.1])
        have hnn1 : 0 ≤ Real.sinh (δ / 4) := Real.sinh_nonneg_iff.mpr (by linarith)
        have hnn2 : 0 ≤ Real.sinh ((1 / 2 : ℝ) * (δ / 4)) := Real.sinh_nonneg_iff.mpr (by linarith)
        have hnn3 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr (by linarith [hy.1])
        nlinarith
      exact mul_le_mul hcd
        (pow_le_pow_left₀ (by linarith [gWin_zero_pos B]) (hg_low y hy) 2)
        (by positivity) (hcosh_gap.le.trans hcd)
    have hpos : 0 < ∫ y in Set.Icc (δ / 4) (δ / 2),
        (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) * (gWin B y) ^ 2 := by
      calc 0 < ∫ _y in Set.Icc (δ / 4) (δ / 2), c_lo := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            exact mul_pos (by linarith) hc_lo
        _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) hint_diff.integrableOn
            measurableSet_Icc hlow_on
    linarith
  have heq : (∫ y : ℝ, (Real.cosh ((3 / 2 : ℝ) * y) - Real.cosh ((1 / 2 : ℝ) * y)) * (gWin B y) ^ 2) =
      (∫ y : ℝ, Real.cosh ((3 / 2 : ℝ) * y) * (gWin B y) ^ 2) -
      (∫ y : ℝ, Real.cosh ((1 / 2 : ℝ) * y) * (gWin B y) ^ 2) := by
    rw [← integral_sub hint3 hint1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  linarith

lemma aWin_pos (B : ℝ) : 0 < aWin B := by
  unfold aWin
  exact div_pos (MWin_pos B (1 / 2) (by norm_num))
    (mul_pos two_pos (MWin_pos B (3 / 2) (by norm_num)))

lemma aWin_lt_half (B : ℝ) : aWin B < 1 / 2 := by
  unfold aWin
  have h3 := MWin_pos B (3 / 2) (by norm_num)
  have hlt := MWin_half_lt_three_halves B
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  linarith

lemma WWin_nonneg (B a x : ℝ) (ha : 0 < a) : 0 ≤ WWin B a x := by
  unfold WWin
  split_ifs with hx
  · have hM := MWin_pos B (1 / 2) (by norm_num)
    positivity
  · exact le_rfl

lemma exists_short_window (B : ℝ) :
    ∃ u₁ u₂ η₁ : ℝ, 0 < u₁ ∧ u₁ < u₂ ∧ u₂ < 1 ∧ 0 < η₁ ∧
      ∀ x ∈ Set.Icc u₁ u₂, η₁ ≤ WWin B (aWin B) x := by
  set a := aWin B
  have ha_pos : 0 < a := aWin_pos B
  have ha_lt : a < 1 / 2 := aWin_lt_half B
  have hM : 0 < MWin B (1 / 2) := MWin_pos B (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuous_gWin B).continuousAt
    (gWin B 0 / 2) (by linarith [gWin_zero_pos B])
  set ε : ℝ := min (δ / 2) (1 / 4)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set u₁ := a * Real.exp (-ε)
  set u₂ := a * Real.exp ε
  have hu1_pos : 0 < u₁ := by positivity
  have hu1_lt_u2 : u₁ < u₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha_pos
  have hu2_lt_1 : u₂ < 1 := by
    have hexp : Real.exp ε < 2 := by
      calc Real.exp ε ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hε_le
        _ < 2 := by
          have := Real.exp_one_lt_d9
          have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ)),
            sq_nonneg ((Real.exp (1 / 4 : ℝ)) ^ 2 - 2)]
    nlinarith
  set η₁ := Real.exp (-(1 / 2 : ℝ) * ε) * (gWin B 0 / 2) ^ 2 / (a * MWin B (1 / 2))
  have hη1 : 0 < η₁ := by
    have hg0 := gWin_zero_pos B
    dsimp [η₁]; positivity
  refine ⟨u₁, u₂, η₁, hu1_pos, hu1_lt_u2, hu2_lt_1, hη1, ?_⟩
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hu1_pos hx.1
  unfold WWin
  rw [ite_eq_left hx_pos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hratio_ge : Real.exp (-ε) ≤ x / a := (le_div_iff₀ ha_pos).mpr (by linarith [hx.1])
  have hratio_le : x / a ≤ Real.exp ε := (div_le_iff₀ ha_pos).mpr (by linarith [hx.2])
  have hlog_abs : |Real.log (x / a)| ≤ ε := by
    rw [abs_le]
    constructor
    · calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp _).symm
        _ ≤ Real.log (x / a) := Real.log_le_log (Real.exp_pos _) hratio_ge
    · calc Real.log (x / a) ≤ Real.log (Real.exp ε) := Real.log_le_log (by positivity) hratio_le
        _ = ε := Real.log_exp _
  have hg_ge : gWin B 0 / 2 ≤ gWin B (Real.log (x / a)) := by
    have hd : dist (Real.log (x / a)) 0 < δ := by
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hlog_abs hε_lt
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  have hrpow_ge : Real.exp (-(1 / 2 : ℝ) * ε) ≤ (x / a) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < x / a)]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (x / a) ≤ ε := (abs_le.mp hlog_abs).2
    nlinarith
  exact mul_le_mul hrpow_ge
    (pow_le_pow_left₀ (by linarith [gWin_zero_pos B]) hg_ge 2)
    (by positivity) (Real.rpow_nonneg (by positivity) _)

lemma WWin_upper_bounds (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 0 < x → WWin B (aWin B) x ≤ C) ∧
      (∀ x : ℝ, 1 ≤ x → WWin B (aWin B) x ≤ C * x ^ (-(204 / 100 : ℝ))) := by
  set a := aWin B
  have ha_pos : 0 < a := aWin_pos B
  have ha_lt : a < 1 / 2 := aWin_lt_half B
  have hM : 0 < MWin B (1 / 2) := MWin_pos B (1 / 2) (by norm_num)
  obtain ⟨C0, hC0, hdec⟩ := gWin_abs_le_exp_decay B
  have hcore (x : ℝ) (hx : 0 < x) :
      WWin B a x ≤ (C0 ^ 2 / (a * MWin B (1 / 2))) *
        (x / a) ^ (-(1 / 2) : ℝ) * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|) := by
    unfold WWin
    rw [ite_eq_left hx]
    have hg2 : (gWin B (Real.log (x / a))) ^ 2 ≤
        C0 ^ 2 * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|) := by
      rw [← sq_abs (gWin B _)]
      calc |gWin B (Real.log (x / a))| ^ 2
          ≤ (C0 * Real.exp (-(77 / 100 : ℝ) * |Real.log (x / a)|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hdec _) 2
        _ = C0 ^ 2 * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc (x / a) ^ (-(1 / 2) : ℝ) * (gWin B (Real.log (x / a))) ^ 2 / (a * MWin B (1 / 2))
        ≤ (x / a) ^ (-(1 / 2) : ℝ) * (C0 ^ 2 * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|)) /
            (a * MWin B (1 / 2)) := by
          gcongr
      _ = _ := by ring
  set C1 := C0 ^ 2 / (a * MWin B (1 / 2)) * max 1 (a ^ (204 / 100 : ℝ))
  have hC1 : 0 < C1 := by positivity
  refine ⟨C1, hC1, ?_, ?_⟩
  · intro x hx
    have hc := hcore x hx
    have hprod : (x / a) ^ (-(1 / 2) : ℝ) * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|) ≤ 1 := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < x / a), ← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      rcases le_or_gt 0 (Real.log (x / a)) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    calc WWin B a x
        ≤ (C0 ^ 2 / (a * MWin B (1 / 2))) *
            ((x / a) ^ (-(1 / 2) : ℝ) * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|)) := by
          simpa only [mul_assoc] using hc
      _ ≤ (C0 ^ 2 / (a * MWin B (1 / 2))) * 1 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ C1 := by
          dsimp [C1]; rw [mul_one]
          exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · intro x hx
    have hx_pos : 0 < x := by linarith
    have hc := hcore x hx_pos
    have hratio_ge : 1 ≤ x / a := (one_le_div ha_pos).mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log (x / a) := Real.log_nonneg hratio_ge
    have hprod : (x / a) ^ (-(1 / 2) : ℝ) * Real.exp (-(154 / 100 : ℝ) * |Real.log (x / a)|) =
        a ^ (204 / 100 : ℝ) * x ^ (-(204 / 100 : ℝ)) := by
      rw [abs_of_nonneg hlog_nn, Real.rpow_def_of_pos (by positivity : 0 < x / a), ← Real.exp_add]
      have hcomb : Real.log (x / a) * -(1 / 2) + -(154 / 100) * Real.log (x / a) =
          Real.log (x / a) * -(204 / 100) := by ring
      rw [hcomb, ← Real.rpow_def_of_pos (by positivity : 0 < x / a),
        Real.div_rpow hx_pos.le ha_pos.le, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le, neg_neg,
        mul_comm]
    calc WWin B a x
        ≤ (C0 ^ 2 / (a * MWin B (1 / 2))) * (a ^ (204 / 100 : ℝ) * x ^ (-(204 / 100 : ℝ))) := by
          simpa only [mul_assoc, hprod] using hc
      _ = (C0 ^ 2 / (a * MWin B (1 / 2)) * a ^ (204 / 100 : ℝ)) * x ^ (-(204 / 100 : ℝ)) := by ring
      _ ≤ C1 * x ^ (-(204 / 100 : ℝ)) := by
          gcongr; dsimp [C1]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private lemma sum_WWin_le (B : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, (∑ m ∈ Finset.Ico 1 M, WWin B (aWin B) ((m : ℝ) / N)) ≤ K := by
  obtain ⟨C, hC, hbdd, hdec⟩ := WWin_upper_bounds B
  have hsum : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-(204 / 100 : ℝ))) := by
    have h1 : Summable (fun m : ℕ => ((m : ℝ)) ^ (-(204 / 100 : ℝ))) := by
      have h0 := (Real.summable_nat_rpow_inv (p := (204 / 100 : ℝ))).mpr (by norm_num)
      exact h0.congr fun m => (Real.rpow_neg (Nat.cast_nonneg m) _).symm
    have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ)) ^ (-(204 / 100 : ℝ))) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.congr fun m => by rw [Nat.cast_add, Nat.cast_one]
  refine ⟨C * (N : ℝ) + C * (N : ℝ) ^ (204 / 100 : ℝ) * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(204 / 100 : ℝ))),
    by positivity, ?_⟩
  intro M
  let S1 := (Finset.Ico 1 M).filter (fun m => m < N)
  let S2 := (Finset.Ico 1 M).filter (fun m => ¬ m < N)
  have hsplit : (∑ m ∈ Finset.Ico 1 M, WWin B (aWin B) ((m : ℝ) / N)) =
      (∑ m ∈ S1, WWin B (aWin B) ((m : ℝ) / N)) +
      (∑ m ∈ S2, WWin B (aWin B) ((m : ℝ) / N)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  apply add_le_add
  · calc (∑ m ∈ S1, WWin B (aWin B) ((m : ℝ) / N))
        ≤ ∑ _m ∈ S1, C := Finset.sum_le_sum fun m hm => by
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
          exact hbdd _ (by positivity)
      _ = (S1.card : ℝ) * C := by simp
      _ ≤ (N : ℝ) * C := by
          gcongr
          have hsub : S1 ⊆ Finset.range N := fun m hm =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
      _ = C * N := mul_comm _ _
  · calc (∑ m ∈ S2, WWin B (aWin B) ((m : ℝ) / N))
        ≤ ∑ m ∈ S2, C * (N : ℝ) ^ (204 / 100 : ℝ) * (((m - 1 : ℕ) : ℝ) + 1) ^ (-(204 / 100 : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
          have hmN : N ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
          have hge1 : (1 : ℝ) ≤ (m : ℝ) / N := (one_le_div (by positivity)).mpr (by exact_mod_cast hmN)
          have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
            rw [Nat.cast_sub hm1, Nat.cast_one]; ring
          rw [hcast]
          calc WWin B (aWin B) ((m : ℝ) / N)
              ≤ C * ((m : ℝ) / N) ^ (-(204 / 100 : ℝ)) := hdec _ hge1
            _ = C * (N : ℝ) ^ (204 / 100 : ℝ) * (m : ℝ) ^ (-(204 / 100 : ℝ)) := by
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← Real.rpow_neg (by positivity), neg_neg]; ring
      _ = C * (N : ℝ) ^ (204 / 100 : ℝ) *
            ∑ m ∈ S2, (((m - 1 : ℕ) : ℝ) + 1) ^ (-(204 / 100 : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ C * (N : ℝ) ^ (204 / 100 : ℝ) * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(204 / 100 : ℝ)) := by
          gcongr
          let T := S2.image (fun m => m - 1)
          have hinj : Set.InjOn (fun m => m - 1) (S2 : Set ℕ) := by
            intro a ha b hb hab
            have ha1 : 1 ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
            have hb1 : 1 ≤ b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
            dsimp only at hab
            omega
          rw [← Finset.sum_image (f := fun n : ℕ => ((n : ℝ) + 1) ^ (-(204 / 100 : ℝ))) hinj]
          exact hsum.sum_le_tsum T (fun m _ => by positivity)

lemma summable_T_shift (B : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    let T := fun j : ℕ =>
      (2 - (j : ℝ)) * (∑ m ∈ (Finset.Ico 1 (j * N)).filter
        (fun m => (m * (j * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (j * N - m) *
          WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((j * N - m : ℕ) : ℝ) / N))
    Summable (fun j : ℕ => T (j + 3)) := by
  intro T
  obtain ⟨C, hC, _, hdec⟩ := WWin_upper_bounds B
  obtain ⟨K, hK, hsumW⟩ := sum_WWin_le B N hN
  have hbase : Summable (fun j : ℕ => (((j + 3 : ℕ) : ℝ)) ^ (-(102 / 100 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-(102 / 100 : ℝ))) := by
      have h0 := (Real.summable_nat_rpow_inv (p := (102 / 100 : ℝ))).mpr (by norm_num)
      exact h0.congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) _).symm
    exact (summable_nat_add_iff 3).mpr h1
  have hlog_bd : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ 100 * t ^ (1 / 100 : ℝ) := by
    intro t ht
    have h1 : Real.log (t ^ (1 / 100 : ℝ)) ≤ t ^ (1 / 100 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) (1 / 100 : ℝ))]
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  set M_const : ℝ := 2 * C * K * (2 : ℝ) ^ (204 / 100 : ℝ) * (100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 2
  refine Summable.of_norm_bounded (g := fun j : ℕ => M_const * (((j + 3 : ℕ) : ℝ)) ^ (-(102 / 100 : ℝ)))
    (hbase.mul_left M_const) ?_
  intro j
  set k : ℕ := j + 3
  have hk3 : 3 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkN_ge1 : (1 : ℝ) ≤ (k * N : ℕ) := by exact_mod_cast (show 1 ≤ k * N by nlinarith)
  have hS_le :
      (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) ≤
      (Real.log ((k * N : ℕ) : ℝ)) ^ 2 *
        (2 * C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) * K) := by
    have h1 : (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) ≤
        ∑ m ∈ Finset.Ico 1 (k * N),
          (Real.log ((k * N : ℕ) : ℝ)) ^ 2 *
            (WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_).trans
        (Finset.sum_le_sum fun m hm => ?_)
      · exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg) (WWin_nonneg B (aWin B) _ (aWin_pos B)))
          (WWin_nonneg B (aWin B) _ (aWin_pos B))
      · have hm_lt : m < k * N := (Finset.mem_Ico.mp hm).2
        have hm_pos : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hΛ1 : ArithmeticFunction.vonMangoldt m ≤ Real.log ((k * N : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by positivity) (by exact_mod_cast hm_lt.le))
        have hΛ2 : ArithmeticFunction.vonMangoldt (k * N - m) ≤ Real.log ((k * N : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans (by
            exact Real.log_le_log (by exact_mod_cast (show 0 < k * N - m by omega))
              (by exact_mod_cast Nat.sub_le (k * N) m))
        have hΛprod : ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) ≤
            (Real.log ((k * N : ℕ) : ℝ)) ^ 2 := by
          rw [sq]
          exact mul_le_mul hΛ1 hΛ2 ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg hkN_ge1)
        have hWnn : 0 ≤ WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N) :=
          mul_nonneg (WWin_nonneg B (aWin B) _ (aWin_pos B)) (WWin_nonneg B (aWin B) _ (aWin_pos B))
        calc ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
              WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)
            = (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m)) *
              (WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hΛprod hWnn
    rw [← Finset.mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    -- Split Ico 1 (k*N) into 2*m ≤ k*N and 2*m > k*N
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (k * N)) (fun m => 2 * m ≤ k * N)]
    have hhalf_ge1 : (1 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hpart1 : (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => 2 * m ≤ k * N),
        WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) ≤
        C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) * K := by
      calc _ ≤ ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => 2 * m ≤ k * N),
            WWin B (aWin B) ((m : ℝ) / N) * (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) := by
            apply Finset.sum_le_sum; intro m hm
            have hm_le : 2 * m ≤ k * N := (Finset.mem_filter.mp hm).2
            have hge : (k : ℝ) / 2 ≤ ((k * N - m : ℕ) : ℝ) / N := by
              rw [div_le_div_iff₀ two_pos (by positivity)]
              have hmle' : m ≤ k * N := by omega
              rw [Nat.cast_sub hmle', Nat.cast_mul]
              have h2m : 2 * (m : ℝ) ≤ (k : ℝ) * (N : ℝ) := by exact_mod_cast hm_le
              linarith
            have hW2 : WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N) ≤
                C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) := by
              refine (hdec _ (hhalf_ge1.trans hge)).trans ?_
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)) hC.le
            exact mul_le_mul_of_nonneg_left hW2 (WWin_nonneg B (aWin B) _ (aWin_pos B))
        _ = (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => 2 * m ≤ k * N),
              WWin B (aWin B) ((m : ℝ) / N)) * (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) :=
            (Finset.sum_mul ..).symm
        _ ≤ K * (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) := by
            gcongr
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              WWin_nonneg B (aWin B) _ (aWin_pos B)).trans (hsumW (k * N))
        _ = _ := by ring
    have hpart2 : (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => ¬ 2 * m ≤ k * N),
        WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)) ≤
        C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) * K := by
      -- Map m ↦ k*N - m, which is an injection into Ico 1 (k*N)
      calc _ ≤ ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => ¬ 2 * m ≤ k * N),
            (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N) := by
            apply Finset.sum_le_sum; intro m hm
            have hm_gt : k * N < 2 * m := not_le.mp (Finset.mem_filter.mp hm).2
            have hge : (k : ℝ) / 2 ≤ (m : ℝ) / N := by
              rw [div_le_div_iff₀ two_pos (by positivity)]
              have : (k : ℝ) * (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_gt.le
              linarith
            have hW1 : WWin B (aWin B) ((m : ℝ) / N) ≤ C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) := by
              refine (hdec _ (hhalf_ge1.trans hge)).trans ?_
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)) hC.le
            exact mul_le_mul_of_nonneg_right hW1 (WWin_nonneg B (aWin B) _ (aWin_pos B))
        _ = (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) *
              ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => ¬ 2 * m ≤ k * N),
                WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N) := (Finset.mul_sum ..).symm
        _ ≤ (C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) * K := by
            gcongr
            let S := (Finset.Ico 1 (k * N)).filter (fun m => ¬ 2 * m ≤ k * N)
            have hinj : Set.InjOn (fun m => k * N - m) (S : Set ℕ) := by
              intro a ha b hb hab
              have ha' := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
              have hb' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
              dsimp only at hab
              omega
            have hsub : S.image (fun m => k * N - m) ⊆ Finset.Ico 1 (k * N) := by
              intro n hn
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
              have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            calc ∑ m ∈ S, WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N)
                = ∑ n ∈ S.image (fun m => k * N - m), WWin B (aWin B) ((n : ℝ) / N) :=
                  (Finset.sum_image (f := fun n : ℕ => WWin B (aWin B) ((n : ℝ) / N)) hinj).symm
              _ ≤ ∑ n ∈ Finset.Ico 1 (k * N), WWin B (aWin B) ((n : ℝ) / N) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                    WWin_nonneg B (aWin B) _ (aWin_pos B)
              _ ≤ K := hsumW (k * N)
    linarith
  have hS_nn : 0 ≤ ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
        WWin B (aWin B) ((m : ℝ) / N) * WWin B (aWin B) (((k * N - m : ℕ) : ℝ) / N) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) (WWin_nonneg B (aWin B) _ (aWin_pos B)))
      (WWin_nonneg B (aWin B) _ (aWin_pos B))
  change ‖T k‖ ≤ M_const * (k : ℝ) ^ (-(102 / 100 : ℝ))
  dsimp only [T]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS_nn]
  have h2k : |2 - (k : ℝ)| ≤ (k : ℝ) := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    rw [abs_of_neg (by linarith)]; linarith
  have hlog2 : (Real.log ((k * N : ℕ) : ℝ)) ^ 2 ≤
      (100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 2 * (k : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 := hlog_bd ((k * N : ℕ) : ℝ) hkN_ge1
    have h2 : (Real.log ((k * N : ℕ) : ℝ)) ^ 2 ≤ (100 * ((k * N : ℕ) : ℝ) ^ (1 / 100 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hkN_ge1) h1 2
    refine h2.trans_eq ?_
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    have hsq : ((k : ℝ) ^ (1 / 100 : ℝ)) ^ 2 = (k : ℝ) ^ (2 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    calc (100 * ((k : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ))) ^ 2
        = (100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 2 * ((k : ℝ) ^ (1 / 100 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have hrpow_combine : (k : ℝ) * ((k : ℝ) ^ (2 / 100 : ℝ) * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ))) =
      (2 : ℝ) ^ (204 / 100 : ℝ) * (k : ℝ) ^ (-(102 / 100 : ℝ)) := by
    have hdiv : ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) =
        (k : ℝ) ^ (-(204 / 100 : ℝ)) * (2 : ℝ) ^ (204 / 100 : ℝ) := by
      rw [Real.div_rpow hk_pos.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul]
    rw [hdiv]
    have hmul : (k : ℝ) * ((k : ℝ) ^ (2 / 100 : ℝ) * (k : ℝ) ^ (-(204 / 100 : ℝ))) =
        (k : ℝ) ^ (-(102 / 100 : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      congr 1; norm_num
    calc (k : ℝ) * ((k : ℝ) ^ (2 / 100 : ℝ) * ((k : ℝ) ^ (-(204 / 100 : ℝ)) * (2 : ℝ) ^ (204 / 100 : ℝ)))
        = (2 : ℝ) ^ (204 / 100 : ℝ) * ((k : ℝ) * ((k : ℝ) ^ (2 / 100 : ℝ) * (k : ℝ) ^ (-(204 / 100 : ℝ)))) := by ring
      _ = _ := by rw [hmul]
  calc |2 - (k : ℝ)| * (∑ m ∈ _, _)
      ≤ (k : ℝ) * ((Real.log ((k * N : ℕ) : ℝ)) ^ 2 *
          (2 * C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) * K)) :=
        mul_le_mul h2k hS_le hS_nn hk_pos.le
    _ ≤ (k : ℝ) * (((100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 2 * (k : ℝ) ^ (2 / 100 : ℝ)) *
          (2 * C * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)) * K)) := by
        gcongr
    _ = 2 * C * K * (100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 2 *
          ((k : ℝ) * ((k : ℝ) ^ (2 / 100 : ℝ) * ((k : ℝ) / 2) ^ (-(204 / 100 : ℝ)))) := by ring
    _ = M_const * (k : ℝ) ^ (-(102 / 100 : ℝ)) := by
        rw [hrpow_combine]; dsimp [M_const]; ring

end FixedEvenBesselMargin
