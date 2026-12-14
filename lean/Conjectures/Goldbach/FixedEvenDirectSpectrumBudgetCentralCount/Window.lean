import Mathlib

open MeasureTheory Real Filter Set Topology FourierTransform
open scoped Classical Convolution

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Window

/-!
### Exact definitions matching the frozen statement
-/

def g (B y : ℝ) : ℝ :=
  ((∫ t : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
    Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re) / (2 * Real.pi)

def M (B c : ℝ) : ℝ := ∫ y : ℝ, Real.exp (c * y) * (g B y) ^ 2

def W (B a x : ℝ) : ℝ := if 0 < x then
  (x / a) ^ (-(1 / 2) : ℝ) * (g B (Real.log (x / a))) ^ 2 / (a * M B (1 / 2)) else 0

def hR (B t : ℝ) : ℝ := Real.exp (-Real.exp (-B) * Real.cosh (2 * t))

def hC (B : ℝ) (z : ℂ) : ℂ := Complex.exp (-(Real.exp (-B) : ℂ) * Complex.cosh (2 * z))

def gC (B : ℝ) (w : ℂ) : ℂ :=
  (∫ t : ℝ, hC B (t : ℂ) * Complex.exp (-((t : ℂ) * w) * Complex.I)) / (2 * Real.pi : ℂ)

/-!
### Elementary hyperbolic / exponential helpers
-/

def η₀ : ℝ := 77 / 100
def c₀ : ℝ := Real.cos (2 * η₀)

lemma c₀_pos : 0 < c₀ := by
  unfold c₀ η₀
  apply Real.cos_pos_of_mem_Ioo
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  constructor <;> linarith

lemma cos_ge_c₀ {s : ℝ} (hs : |s| ≤ η₀) : c₀ ≤ Real.cos (2 * s) := by
  have h2s : |2 * s| ≤ 2 * η₀ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2η_le : 2 * η₀ ≤ Real.pi := by
    unfold η₀; linarith [Real.pi_gt_three]
  rw [← Real.cos_abs (2 * s)]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, h2s.trans h2η_le⟩ ⟨by unfold η₀; norm_num, h2η_le⟩ h2s

lemma cosh_re_eq (a b : ℝ) :
    (Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.cosh a * Real.cos b := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma differentiable_hC (B : ℝ) : Differentiable ℂ (hC B) :=
  ((Complex.differentiable_cosh.comp (differentiable_id.const_mul (2 : ℂ))).const_mul _).cexp

lemma continuous_hC (B : ℝ) : Continuous (hC B) := (differentiable_hC B).continuous

lemma cosh_two_abs (t : ℝ) : Real.cosh (2 * |t|) = Real.cosh (2 * t) := by
  rw [← Real.cosh_abs (2 * t), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma η₀_nonneg : 0 ≤ η₀ := by unfold η₀; norm_num
lemma abs_η₀ : |η₀| = η₀ := abs_of_nonneg η₀_nonneg

lemma norm_hC_eq (B t s : ℝ) :
    ‖hC B ((t : ℂ) + (s : ℂ) * Complex.I)‖ =
      Real.exp (-(Real.exp (-B) * Real.cos (2 * s)) * Real.cosh (2 * t)) := by
  unfold hC
  rw [Complex.norm_exp]
  congr 1
  have h2 : (2 : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I) =
      ((2 * t : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2, Complex.mul_re]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    zero_mul, sub_zero, cosh_re_eq]
  ring

lemma norm_hC_le {B t s : ℝ} (hs : |s| ≤ η₀) :
    ‖hC B ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t)) := by
  rw [norm_hC_eq]
  apply Real.exp_le_exp.mpr
  have hc := cos_ge_c₀ hs
  have hpos : 0 ≤ Real.exp (-B) * Real.cosh (2 * t) := by positivity
  nlinarith

lemma norm_exp_neg_mul_I (t s : ℝ) (w : ℂ) :
    ‖Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)‖ =
      Real.exp (s * w.re + t * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma exp_super_bound (α A : ℝ) (hα : 0 < α) (t : ℝ) :
    Real.exp (-α * Real.cosh (2 * t) + A * t) ≤
      Real.exp ((|A| + 1) * (1 + max 0 (Real.log (2 * (|A| + 1) / α)) / 2)) *
        Real.exp (-|t|) := by
  -- Use cosh(2t) ≥ exp(2|t|)/2 and exp(u) ≥ 1 + u ≥ u
  have hcosh : Real.exp (2 * |t|) / 2 ≤ Real.cosh (2 * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * |t|))]
  set M₀ : ℝ := |A| + 1
  have hM0 : 0 < M₀ := by positivity
  set R : ℝ := max 0 (Real.log (2 * M₀ / α)) / 2
  have hR_nn : 0 ≤ R := by unfold R; positivity
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hAt : A * t ≤ |A| * |t| := by
    calc A * t ≤ |A * t| := le_abs_self _
      _ = |A| * |t| := abs_mul A t
  by_cases ht : |t| ≤ R + 1
  · have hneg : -α * Real.cosh (2 * t) ≤ 0 := by
      have := Real.cosh_pos (2 * t); nlinarith
    have h1 : M₀ * |t| ≤ M₀ * (1 + R) := by nlinarith
    unfold M₀ at h1 ⊢
    linarith
  · push Not at ht
    -- For |t| > R + 1, 2*|t| - log(2 M₀ / α) ≥ 2*(|t| - R) > 2,
    -- so (α/2) * exp(2|t|) = M₀ * exp(2|t| - log(2 M₀/α)) ≥ M₀ * (1 + 2(|t| - R)) ≥ M₀ * |t|
    have hlog_le : Real.log (2 * M₀ / α) ≤ 2 * R := by
      unfold R
      linarith [le_max_right (0 : ℝ) (Real.log (2 * M₀ / α))]
    have hexp_ge : M₀ * (2 * (|t| - R)) ≤ α * (Real.exp (2 * |t|) / 2) := by
      have hsub : 2 * (|t| - R) ≤ 2 * |t| - Real.log (2 * M₀ / α) := by linarith
      have hadd := Real.add_one_le_exp (2 * |t| - Real.log (2 * M₀ / α))
      have heq : Real.exp (2 * |t| - Real.log (2 * M₀ / α)) =
          Real.exp (2 * |t|) / (2 * M₀ / α) := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
      rw [heq] at hadd
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (|t| - R) ≤ Real.exp (2 * |t|) / (2 * M₀ / α) by linarith) hM0.le
      have hsimp : M₀ * (Real.exp (2 * |t|) / (2 * M₀ / α)) = α * (Real.exp (2 * |t|) / 2) := by
        field_simp [hM0.ne', hα.ne']
      linarith
    have halpha_cosh : M₀ * (2 * (|t| - R)) ≤ α * Real.cosh (2 * t) :=
      hexp_ge.trans (mul_le_mul_of_nonneg_left hcosh hα.le)
    -- Note 2(|t| - R) - |t| = |t| - 2R ≥ -R (and M₀ * (1 + R) ≥ 2 M₀ R? Wait:
    -- |t| > R + 1 → 2(|t| - R) - |t| = |t| - 2R, wait if R is huge then 2(|t|-R) - |t| could be negative!)
    -- Fix: for |t| ≥ 2R + 1 we get 2(|t|-R) ≥ |t|; better yet, simply use exp(u) ≥ u for ALL t!
    -- Wait: let's just prove |t| ≤ 2R + 1 case separately? No, if we change R to 2R it's still O(1)!
    -- Actually check the RHS: M₀ * (1 + R) - |t| vs |A| * |t| - 2 M₀ (|t| - R) = -|t| - M₀(|t| - 2R)
    -- Wait: if |t| = R + 1.5, then -M₀(|t| - 2R) = +M₀(R - 1.5) ≤ M₀(1 + R)!!
    -- CHECK THAT!! -2 M₀ (|t| - R) + M₀ |t| = M₀ (2 R - |t|) ≤ M₀ (2 R - R) = M₀ R ≤ M₀ (1 + R)!!
    have hkey : M₀ * |t| - M₀ * (2 * (|t| - R)) ≤ M₀ * (1 + R) := by
      have : M₀ * (2 * R - |t|) ≤ M₀ * (1 + R) := by nlinarith
      linarith
    unfold M₀ at hkey halpha_cosh ⊢
    linarith

lemma integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun (fun x hx => by
      rw [abs_of_nonpos (mem_Iic.mp hx), neg_neg]) measurableSet_Iic
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => by
      rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  simpa using h1.union h2

lemma integral_exp_neg_abs : (∫ t : ℝ, Real.exp (-|t|)) = 2 := by
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

lemma exp_super_bound_exists (α A : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, Real.exp (-α * Real.cosh (2 * t) + A * t) ≤ K * Real.exp (-|t|) :=
  ⟨_, Real.exp_pos _, exp_super_bound α A hα⟩

lemma integrable_hC_shift (B s : ℝ) (hs : |s| ≤ η₀) (w : ℂ) :
    Integrable (fun t : ℝ =>
      hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
        Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)) := by
  have hline : Continuous (fun t : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hcont : Continuous (fun t : ℝ =>
      hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
        Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)) :=
    ((continuous_hC B).comp hline).mul
      (Complex.continuous_exp.comp (((hline.mul continuous_const).neg).mul continuous_const))
  obtain ⟨K, _, hK⟩ := exp_super_bound_exists (c₀ * Real.exp (-B)) w.im (mul_pos c₀_pos (Real.exp_pos _))
  refine (integrable_exp_neg_abs.const_mul (Real.exp (s * w.re) * K)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_exp_neg_mul_I]
  calc ‖hC B ((t : ℂ) + (s : ℂ) * Complex.I)‖ * Real.exp (s * w.re + t * w.im)
      ≤ Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t)) * Real.exp (s * w.re + t * w.im) :=
        mul_le_mul_of_nonneg_right (norm_hC_le hs) (Real.exp_pos _).le
    _ = Real.exp (s * w.re) * Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t) + w.im * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (s * w.re) * (K * Real.exp (-|t|)) :=
        mul_le_mul_of_nonneg_left (hK t) (Real.exp_pos _).le
    _ = Real.exp (s * w.re) * K * Real.exp (-|t|) := by ring

lemma gC_shift (B s : ℝ) (hs : |s| ≤ η₀) (w : ℂ) :
    gC B w = (∫ t : ℝ, hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
      Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)) / (2 * Real.pi : ℂ) := by
  unfold gC
  refine congrArg (· / (2 * Real.pi : ℂ)) ?_
  let F : ℂ → ℂ := fun z => hC B z * Complex.exp (-(z * w) * Complex.I)
  have hF_diff : Differentiable ℂ F :=
    (differentiable_hC B).mul
      ((((differentiable_id.mul_const w).neg).mul_const Complex.I).cexp)
  have hrect (R : ℝ) :
      (∫ x in (-R)..R, F ((x : ℂ) + (0 : ℂ) * Complex.I)) -
      (∫ x in (-R)..R, F ((x : ℂ) + (s : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..s, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..s, F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-R : ℝ) : ℂ) ((R : ℂ) + (s : ℂ) * Complex.I) hF_diff.differentiableOn
    simpa [smul_eq_mul, mul_comm Complex.I] using h
  obtain ⟨K, _, hK⟩ := exp_super_bound_exists (c₀ * Real.exp (-B)) w.im (mul_pos c₀_pos (Real.exp_pos _))
  set C₀ : ℝ := Real.exp (η₀ * |w.re|) * K
  have hside (x : ℝ) :
      ‖∫ y in (0 : ℝ)..s, F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ |s| * C₀ * Real.exp (-|x|) := by
    have hbd : ∀ y ∈ Set.uIoc (0 : ℝ) s, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₀ * Real.exp (-|x|) := by
      intro y hy
      have hy_abs : |y| ≤ η₀ := by
        have hmem : y ∈ Set.uIcc (0 : ℝ) s := Set.uIoc_subset_uIcc hy
        rw [Set.mem_uIcc] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans (le_trans (le_abs_self s) hs)
        · rw [abs_of_nonpos h2]; linarith [(abs_le.mp hs).1]
      unfold F
      rw [norm_mul, norm_exp_neg_mul_I]
      have hsy : y * w.re ≤ η₀ * |w.re| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy_abs (abs_nonneg _))
      calc ‖hC B ((x : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (y * w.re + x * w.im)
          ≤ Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * x)) * Real.exp (η₀ * |w.re| + x * w.im) :=
            mul_le_mul (norm_hC_le hy_abs) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (η₀ * |w.re|) * Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * x) + w.im * x) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ C₀ * Real.exp (-|x|) := by
            unfold C₀; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using hnorm
  have hdec : Tendsto (fun R : ℝ => |s| * C₀ * Real.exp (-|R|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun R : ℝ => |s| * C₀ * Real.exp (-R)) atTop (𝓝 0) := by
      simpa using h1.const_mul (|s| * C₀)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [abs_of_nonneg hR]
  have hR_right : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..s, F ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := squeeze_zero_norm (fun R => hside R) hdec
  have hR_left : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..s, F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => by simpa [abs_neg] using hside (-R)) hdec
  have h0_int : Integrable (fun t : ℝ => F ((t : ℂ) + (0 : ℂ) * Complex.I)) :=
    integrable_hC_shift B 0 (by simpa using η₀_nonneg) w
  have hs_int : Integrable (fun t : ℝ => F ((t : ℂ) + (s : ℂ) * Complex.I)) :=
    integrable_hC_shift B s hs w
  have hT0 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F ((x : ℂ) + (0 : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((t : ℂ) + (0 : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral h0_int tendsto_neg_atTop_atBot tendsto_id
  have hTs : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F ((x : ℂ) + (s : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((t : ℂ) + (s : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hs_int tendsto_neg_atTop_atBot tendsto_id
  have hcomb := ((hT0.sub hTs).add (hR_right.const_mul Complex.I)).sub (hR_left.const_mul Complex.I)
  have hzero : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, F ((x : ℂ) + (0 : ℂ) * Complex.I)) -
      (∫ x in (-R)..R, F ((x : ℂ) + (s : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..s, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..s, F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    simp_rw [hrect]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hcomb hzero
  simp only [mul_zero, add_zero, sub_zero] at heq
  have hsub0 := sub_eq_zero.mp heq
  simpa [F] using hsub0

/-!
### Connection between `g`, `gC`, and real cosine integral
-/

lemma g_eq_cos_integral (B y : ℝ) :
    g B y = (∫ t : ℝ, hR B t * Real.cos (t * y)) / (2 * Real.pi) := by
  unfold g
  congr 1
  have hint : Integrable (fun t : ℝ => (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)) := by
    have h := integrable_hC_shift B 0 (by simpa using η₀_nonneg) (y : ℂ)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp [hC, hR, Complex.ofReal_exp, Complex.ofReal_cosh]
  have hre : (∫ t : ℝ, (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re =
      ∫ t : ℝ, ((hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  change (∫ t : ℝ, (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).re = _
  rw [hre]
  congr 1
  funext t
  have hexp : Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t * y) : ℂ) - (Real.sin (t * y) : ℂ) * Complex.I := by
    rw [show -((t * y : ℝ) : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_sub]

lemma gC_ofReal (B y : ℝ) : gC B (y : ℂ) = (g B y : ℂ) := by
  have hint : Integrable (fun t : ℝ => (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)) := by
    have h := integrable_hC_shift B 0 (by simpa using η₀_nonneg) (y : ℂ)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp [hC, hR, Complex.ofReal_exp, Complex.ofReal_cosh]
  have him_zero : (∫ t : ℝ, (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).im = 0 := by
    have him : (∫ t : ℝ, (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).im =
        ∫ t : ℝ, ((hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).im := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    rw [him]
    have hodd : (fun t : ℝ => ((hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I)).im) =
        fun t : ℝ => -(hR B t * Real.sin (t * y)) := by
      funext t
      have hexp : Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) =
          (Real.cos (t * y) : ℂ) - (Real.sin (t * y) : ℂ) * Complex.I := by
        rw [show -((t * y : ℝ) : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_sub]
      ring
    rw [hodd]
    have hneg : (∫ t : ℝ, -(hR B t * Real.sin (t * y))) = -(∫ t : ℝ, -(hR B t * Real.sin (t * y))) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      congr 1; funext t
      simp [hR, Real.cosh_neg, neg_mul, Real.sin_neg]
    linarith
  have heq : (∫ t : ℝ, hC B (t : ℂ) * Complex.exp (-((t : ℂ) * (y : ℂ)) * Complex.I)) =
      ∫ t : ℝ, (hR B t : ℂ) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hh : hC B (t : ℂ) = (hR B t : ℂ) := by
      unfold hC hR
      rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    dsimp only
    rw [hh, Complex.ofReal_mul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
  apply Complex.ext
  · unfold gC g
    rw [heq, ← hpi, Complex.div_ofReal_re, Complex.ofReal_re]
    rfl
  · unfold gC g
    rw [heq, ← hpi, Complex.div_ofReal_im, him_zero, zero_div, Complex.ofReal_im]

/-!
### Holomorphicity and strip exponential decay of `gC`
-/

lemma gC_differentiable (B : ℝ) : Differentiable ℂ (gC B) := by
  intro w₀
  unfold gC
  refine DifferentiableAt.div_const ?_ _
  -- Use hasDerivAt_integral_of_dominated_loc_of_deriv_le on ball w₀ 1
  set α : ℝ := Real.exp (-B)
  have hα : 0 < α := Real.exp_pos _
  set A₀ : ℝ := |w₀.im| + 1
  have hdom_bound : ∃ K : ℝ, 0 < K ∧ ∀ w ∈ Metric.ball w₀ 1, ∀ t : ℝ,
      ‖hC B (t : ℂ) * Complex.exp (-((t : ℂ) * w) * Complex.I) * (-(t : ℂ) * Complex.I)‖ ≤
        K * Real.exp (-|t|) := by
    -- |t| ≤ exp(|t|), and w.im ≤ |w₀.im| + 1 = A₀
    -- Bound exp(-α cosh(2t) + (A₀ + 1)|t|) by C * exp(-|t|)
    set K : ℝ := Real.exp ((A₀ + 2) * (1 + max 0 (Real.log (2 * (A₀ + 2) / α)) / 2))
    refine ⟨K, Real.exp_pos _, fun w hw t => ?_⟩
    have hwim : |w.im| ≤ A₀ := by
      have hd : ‖w - w₀‖ < 1 := mem_ball_iff_norm.mp hw
      have him : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
      have := abs_sub_abs_le_abs_sub w.im w₀.im
      unfold A₀; linarith
    have ht_le : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have hnorm_h : ‖hC B (t : ℂ)‖ = Real.exp (-α * Real.cosh (2 * t)) := by
      simpa [α] using norm_hC_eq B t 0
    have hnorm_e : ‖Complex.exp (-((t : ℂ) * w) * Complex.I)‖ = Real.exp (t * w.im) := by
      simpa using norm_exp_neg_mul_I t 0 w
    rw [norm_mul, norm_mul, hnorm_h, hnorm_e, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    have htw : t * w.im ≤ A₀ * |t| := by
      calc t * w.im ≤ |t * w.im| := le_abs_self _
        _ = |t| * |w.im| := abs_mul t w.im
        _ ≤ |t| * A₀ := mul_le_mul_of_nonneg_left hwim (abs_nonneg _)
        _ = A₀ * |t| := mul_comm _ _
    calc Real.exp (-α * Real.cosh (2 * t)) * Real.exp (t * w.im) * |t|
        ≤ Real.exp (-α * Real.cosh (2 * t)) * Real.exp (A₀ * |t|) * Real.exp |t| := by gcongr
      _ = Real.exp (-α * Real.cosh (2 * t) + (A₀ + 1) * |t|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ K * Real.exp (-|t|) := by
          have hb := exp_super_bound α (A₀ + 1) hα |t|
          rw [cosh_two_abs, abs_abs, abs_of_pos (by positivity : 0 < A₀ + 1)] at hb
          simpa [K, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using hb
  rcases hdom_bound with ⟨K, _, hK⟩
  have hcont_w (w : ℂ) : Continuous (fun t : ℝ =>
      hC B (t : ℂ) * Complex.exp (-((t : ℂ) * w) * Complex.I)) :=
    ((continuous_hC B).comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (((Complex.continuous_ofReal.mul continuous_const).neg).mul continuous_const))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball w₀ 1)
    (F := fun w t => hC B (t : ℂ) * Complex.exp (-((t : ℂ) * w) * Complex.I))
    (F' := fun w t => hC B (t : ℂ) * Complex.exp (-((t : ℂ) * w) * Complex.I) * (-(t : ℂ) * Complex.I))
    (bound := fun t => K * Real.exp (-|t|))
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w => (hcont_w w).aestronglyMeasurable)
    (by simpa using integrable_hC_shift B 0 (by simpa using η₀_nonneg) w₀)
    ((hcont_w w₀).mul ((Complex.continuous_ofReal.neg).mul continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun t w hw => hK w hw t)
    (integrable_exp_neg_abs.const_mul K)
    (Eventually.of_forall fun t w _ => by
      have h1 : HasDerivAt (fun z : ℂ => -((t : ℂ) * z) * Complex.I) (-(t : ℂ) * Complex.I) w := by
        simpa [mul_assoc, neg_mul] using
          (((hasDerivAt_id w).const_mul (t : ℂ)).neg.mul_const Complex.I)
      simpa [mul_assoc] using (h1.cexp.const_mul (hC B (t : ℂ))))
  exact hderiv.2.differentiableAt

lemma gC_strip_bound (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, |w.im| ≤ 1 →
      ‖gC B w‖ ≤ C * Real.exp (-η₀ * |w.re|) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exp_super_bound_exists (c₀ * Real.exp (-B)) 1 (mul_pos c₀_pos (Real.exp_pos _))
  refine ⟨C₀ / Real.pi, by positivity, fun w hw => ?_⟩
  set s : ℝ := if 0 ≤ w.re then -η₀ else η₀
  have hs : |s| ≤ η₀ := by
    by_cases h : 0 ≤ w.re <;> simp [s, h, abs_η₀]
  have hsw : s * w.re = -η₀ * |w.re| := by
    by_cases h : 0 ≤ w.re
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  rw [gC_shift B s hs w, norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_bd : ‖∫ t : ℝ, hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
      Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)‖ ≤
      2 * C₀ * Real.exp (-η₀ * |w.re|) := by
    refine (norm_integral_le_of_norm_le
      (integrable_exp_neg_abs.const_mul (C₀ * Real.exp (-η₀ * |w.re|)))
      (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_mul, norm_exp_neg_mul_I, hsw]
      have htw : t * w.im ≤ |t| := by
        calc t * w.im ≤ |t * w.im| := le_abs_self _
          _ = |t| * |w.im| := abs_mul t w.im
          _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
          _ = |t| := mul_one _
      have hb' : Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t) + 1 * |t|) ≤ C₀ * Real.exp (-|t|) := by
        simpa [cosh_two_abs, abs_abs] using hC₀ |t|
      calc ‖hC B ((t : ℂ) + (s : ℂ) * Complex.I)‖ * Real.exp (-η₀ * |w.re| + t * w.im)
          ≤ Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t)) * Real.exp (-η₀ * |w.re| + |t|) :=
            mul_le_mul (norm_hC_le hs) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-η₀ * |w.re|) * Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t) + 1 * |t|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-η₀ * |w.re|) * (C₀ * Real.exp (-|t|)) :=
            mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le
        _ = C₀ * Real.exp (-η₀ * |w.re|) * Real.exp (-|t|) := by ring
    · rw [integral_const_mul, integral_exp_neg_abs]; ring
  calc ‖∫ t : ℝ, hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * w) * Complex.I)‖ / (2 * Real.pi)
      ≤ (2 * C₀ * Real.exp (-η₀ * |w.re|)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hint_bd (by positivity)
    _ = C₀ / Real.pi * Real.exp (-η₀ * |w.re|) := by field_simp

/-!
### Uniform-in-`B` decay `|g B y| ≤ C_g * B * exp(-η₀ * |y|) / (1 + B * |y|)`
-/

private lemma integral_exp_neg_alpha_cosh_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (∫ t : ℝ, Real.exp (-α * Real.cosh (2 * t))) ≤ Real.log (1 / α) + 4 := by
  set R : ℝ := Real.log (1 / α) / 2
  have hR_nn : 0 ≤ R := by
    unfold R
    have : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
    exact div_nonneg (Real.log_nonneg this) (by norm_num)
  have hdom : ∀ t : ℝ, Real.exp (-α * Real.cosh (2 * t)) ≤
      (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t +
      Real.exp (-|t - R|) + Real.exp (-|t + R|) := by
    intro t
    by_cases ht : |t| ≤ R
    · have hm : t ∈ Icc (-R) R := abs_le.mp ht
      rw [indicator_of_mem hm]
      have hle1 : Real.exp (-α * Real.cosh (2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos (2 * t)])
      linarith [Real.exp_pos (-|t - R|), Real.exp_pos (-|t + R|)]
    · have hm : t ∉ Icc (-R) R := fun h => ht (abs_le.mpr h)
      rw [indicator_of_notMem hm, zero_add]
      have hgt : R < |t| := lt_of_not_ge ht
      have hcosh : Real.exp (2 * |t|) / 2 ≤ Real.cosh (2 * t) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
        linarith [Real.exp_pos (-(2 * |t|))]
      have h2R : Real.exp (2 * R) = 1 / α := by
        unfold R; rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (by positivity)]
      have hprod : α * Real.cosh (2 * t) ≥ Real.exp (2 * (|t| - R)) / 2 := by
        have h1 : α * (Real.exp (2 * |t|) / 2) = Real.exp (2 * (|t| - R)) / 2 := by
          rw [mul_sub, Real.exp_sub, h2R]; field_simp [hα.ne']
        nlinarith [mul_le_mul_of_nonneg_left hcosh hα.le]
      have hlin : |t| - R ≤ Real.exp (2 * (|t| - R)) / 2 := by
        have := Real.add_one_le_exp (2 * (|t| - R))
        linarith
      have hexp_le : Real.exp (-α * Real.cosh (2 * t)) ≤ Real.exp (-(|t| - R)) :=
        Real.exp_le_exp.mpr (by linarith)
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0] at hexp_le hgt
        have : |t - R| = t - R := abs_of_pos (by linarith)
        rw [this]
        linarith [Real.exp_pos (-|t + R|)]
      · rw [abs_of_neg (lt_of_not_ge ht0)] at hexp_le hgt
        have : |t + R| = -t - R := by
          rw [abs_of_neg (by linarith)]; ring
        rw [this]
        linarith [Real.exp_pos (-|t - R|)]
  have hint_lhs : Integrable (fun t : ℝ => Real.exp (-α * Real.cosh (2 * t))) := by
    refine (integrable_exp_neg_abs.const_mul
      (Real.exp (1 * (1 + max 0 (Real.log (2 * 1 / α)) / 2)))).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-α * Real.cosh (2 * t)))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa using exp_super_bound α 0 hα t
  have hint_ind : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hint_r1 : Integrable (fun t : ℝ => Real.exp (-|t - R|)) :=
    integrable_exp_neg_abs.comp_sub_right R
  have hint_r2 : Integrable (fun t : ℝ => Real.exp (-|t + R|)) :=
    integrable_exp_neg_abs.comp_add_right R
  have hadd_eq : (∫ t : ℝ, ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) t +
      Real.exp (-|t - R|) + Real.exp (-|t + R|))) =
      (∫ t : ℝ, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t) +
        (∫ t : ℝ, Real.exp (-|t - R|)) + (∫ t : ℝ, Real.exp (-|t + R|)) := by
    have h1 : (∫ t : ℝ, (((Icc (-R) R).indicator (fun _ => (1 : ℝ)) t + Real.exp (-|t - R|)) +
        Real.exp (-|t + R|))) =
        (∫ t : ℝ, ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) t + Real.exp (-|t - R|))) +
        (∫ t : ℝ, Real.exp (-|t + R|)) :=
      integral_add (hint_ind.add hint_r1) hint_r2
    have h2 : (∫ t : ℝ, ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) t + Real.exp (-|t - R|))) =
        (∫ t : ℝ, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t) +
        (∫ t : ℝ, Real.exp (-|t - R|)) :=
      integral_add hint_ind hint_r1
    rw [h1, h2]
  calc (∫ t : ℝ, Real.exp (-α * Real.cosh (2 * t)))
      ≤ ∫ t : ℝ, ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) t +
          Real.exp (-|t - R|) + Real.exp (-|t + R|)) :=
        integral_mono hint_lhs ((hint_ind.add hint_r1).add hint_r2) hdom
    _ = (∫ t : ℝ, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t) +
          (∫ t : ℝ, Real.exp (-|t - R|)) + (∫ t : ℝ, Real.exp (-|t + R|)) := hadd_eq
    _ = 2 * R + 2 + 2 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
          smul_eq_mul, mul_one, max_eq_left (by linarith : (0 : ℝ) ≤ R - -R),
          integral_sub_right_eq_self (fun t => Real.exp (-|t|)) R,
          integral_add_right_eq_self (fun t => Real.exp (-|t|)) R, integral_exp_neg_abs]
        ring
    _ = Real.log (1 / α) + 4 := by unfold R; ring

lemma g_abs_le_B_exp {B : ℝ} (hB : 1 ≤ B) (y : ℝ) :
    |g B y| ≤ (B + Real.log (1 / c₀) + 4) / (2 * Real.pi) * Real.exp (-η₀ * |y|) := by
  set s : ℝ := if 0 ≤ y then -η₀ else η₀
  have hs : |s| ≤ η₀ := by by_cases h : 0 ≤ y <;> simp [s, h, abs_η₀]
  have hsy : s * y = -η₀ * |y| := by
    by_cases h : 0 ≤ y
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  have hnorm : |g B y| = ‖gC B (y : ℂ)‖ := by
    rw [gC_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, gC_shift B s hs (y : ℂ), norm_div, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set α : ℝ := c₀ * Real.exp (-B)
  have hα_pos : 0 < α := mul_pos c₀_pos (Real.exp_pos _)
  have hα_le1 : α ≤ 1 := by
    have hc1 : c₀ ≤ 1 := Real.cos_le_one _
    have he1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [c₀_pos, Real.exp_pos (-B)]
  have hint_α : Integrable (fun t : ℝ => Real.exp (-α * Real.cosh (2 * t))) := by
    obtain ⟨K, _, hK⟩ := exp_super_bound_exists α 0 hα_pos
    refine (integrable_exp_neg_abs.const_mul K).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-α * Real.cosh (2 * t)))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa using hK t
  have h1 : ‖∫ t : ℝ, hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
      Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * (y : ℂ)) * Complex.I)‖ ≤
      (∫ t : ℝ, Real.exp (-α * Real.cosh (2 * t))) * Real.exp (-η₀ * |y|) := by
    refine (norm_integral_le_of_norm_le (hint_α.mul_const _)
      (Eventually.of_forall fun t => ?_)).trans_eq (integral_mul_const _ _)
    rw [norm_mul, norm_exp_neg_mul_I]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, hsy]
    exact mul_le_mul_of_nonneg_right (norm_hC_le hs) (Real.exp_pos _).le
  have h2 := integral_exp_neg_alpha_cosh_le hα_pos hα_le1
  have hlog : Real.log (1 / α) = B + Real.log (1 / c₀) := by
    unfold α
    have hdiv : 1 / (c₀ * Real.exp (-B)) = (1 / c₀) * Real.exp B := by
      rw [Real.exp_neg]; field_simp [c₀_pos.ne', (Real.exp_pos B).ne']
    rw [hdiv, Real.log_mul (one_div_pos.mpr c₀_pos).ne' (Real.exp_pos B).ne', Real.log_exp]
    ring
  rw [hlog] at h2
  calc ‖∫ t : ℝ, hC B ((t : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * (y : ℂ)) * Complex.I)‖ / (2 * Real.pi)
      ≤ ((∫ t : ℝ, Real.exp (-α * Real.cosh (2 * t))) * Real.exp (-η₀ * |y|)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ ((B + Real.log (1 / c₀) + 4) * Real.exp (-η₀ * |y|)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
    _ = (B + Real.log (1 / c₀) + 4) / (2 * Real.pi) * Real.exp (-η₀ * |y|) := by ring

private lemma norm_sinh_le_cosh_re (a b : ℝ) :
    ‖Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ Real.cosh a := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : ‖(Real.sinh a : ℂ) * (Real.cos b : ℂ) + (Real.cosh a : ℂ) * ((Real.sin b : ℂ) * Complex.I)‖ ^ 2 =
      (Real.sinh a * Real.cos b) ^ 2 + (Real.cosh a * Real.sin b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hle : (Real.sinh a * Real.cos b) ^ 2 + (Real.cosh a * Real.sin b) ^ 2 ≤ (Real.cosh a) ^ 2 := by
    have h1 : (Real.sinh a) ^ 2 ≤ (Real.cosh a) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq a; linarith
    have h2 : (Real.cos b) ^ 2 + (Real.sin b) ^ 2 = 1 := Real.cos_sq_add_sin_sq b
    nlinarith [sq_nonneg (Real.cos b), sq_nonneg (Real.sin b)]
  have hnn : 0 ≤ Real.cosh a := (Real.cosh_pos a).le
  nlinarith [sq_nonneg (‖(Real.sinh a : ℂ) * (Real.cos b : ℂ) +
      (Real.cosh a : ℂ) * ((Real.sin b : ℂ) * Complex.I)‖ - Real.cosh a),
    norm_nonneg ((Real.sinh a : ℂ) * (Real.cos b : ℂ) +
      (Real.cosh a : ℂ) * ((Real.sin b : ℂ) * Complex.I))]

lemma mul_abs_g_le_exp {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    |y * g B y| ≤ (4 * Real.cosh 2 + 4 / c₀) / (2 * Real.pi) * Real.exp (-η₀ * |y|) := by
  have hc₀_pos := c₀_pos
  by_cases hy : y = 0
  · simp only [hy, zero_mul, abs_zero]; positivity
  set s : ℝ := if 0 ≤ y then -η₀ else η₀
  have hs : |s| ≤ η₀ := by by_cases h : 0 ≤ y <;> simp [s, h, abs_η₀]
  have hsy : s * y = -η₀ * |y| := by
    by_cases h : 0 ≤ y
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  -- Integrate by parts on [-R, R] for f(t) = hC B (t + i s) and e(t) = exp(-i (t + i s) y)
  let f : ℝ → ℂ := fun t => hC B ((t : ℂ) + (s : ℂ) * Complex.I)
  let f' : ℝ → ℂ := fun t =>
    (-2 * (Real.exp (-B) : ℂ) * Complex.sinh (2 * ((t : ℂ) + (s : ℂ) * Complex.I))) * f t
  let e : ℝ → ℂ := fun t => Complex.exp (-(((t : ℂ) + (s : ℂ) * Complex.I) * (y : ℂ)) * Complex.I)
  let e' : ℝ → ℂ := fun t => (-(y : ℂ) * Complex.I) * e t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hz : HasDerivAt (fun x : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((s : ℂ) * Complex.I)
    have h2z : HasDerivAt (fun x : ℝ => (2 : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I)) 2 t := by
      simpa using hz.const_mul (2 : ℂ)
    have hch : HasDerivAt (fun x : ℝ => Complex.cosh (2 * ((x : ℂ) + (s : ℂ) * Complex.I)))
        (Complex.sinh (2 * ((t : ℂ) + (s : ℂ) * Complex.I)) * 2) t :=
      (Complex.hasDerivAt_cosh _).comp t h2z
    have hmul := hch.const_mul (-(Real.exp (-B) : ℂ))
    have hexp := hmul.cexp
    refine hexp.congr_deriv ?_
    unfold f' f hC; ring
  have he_deriv : ∀ t : ℝ, HasDerivAt e (e' t) t := by
    intro t
    have hz : HasDerivAt (fun x : ℝ => -(((x : ℂ) + (s : ℂ) * Complex.I) * (y : ℂ)) * Complex.I)
        (-(y : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((s : ℂ) * Complex.I)
      simpa [mul_assoc, neg_mul] using ((h1.mul_const (y : ℂ)).neg.mul_const Complex.I)
    simpa [e', e, mul_comm] using hz.cexp
  -- Bound ‖f'(t) * e(t)‖ and prove its integrability and integral bound
  set α : ℝ := c₀ * Real.exp (-B)
  have hα : 0 < α := mul_pos c₀_pos (Real.exp_pos _)
  have hf'_bound : ∀ t : ℝ, ‖f' t‖ ≤
      2 * Real.exp (-B) * Real.cosh (2 * t) * Real.exp (-α * Real.cosh (2 * t)) := by
    intro t
    unfold f' f
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2z : (2 : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I) =
        ((2 * t : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2z]
    have hsh := norm_sinh_le_cosh_re (2 * t) (2 * s)
    have hh := norm_hC_le (B := B) (t := t) hs
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsh (by positivity)) hh (norm_nonneg _) (by positivity)
  let major : ℝ → ℝ := fun t =>
    2 * Real.exp (-B) * Real.cosh (2 * t) * Real.exp (-α * Real.cosh (2 * t))
  have hmajor_cont : Continuous major := by unfold major; fun_prop
  have hmajor_int : Integrable major := by
    obtain ⟨K₀, _, hK₀⟩ := exp_super_bound_exists α 2 hα
    refine (integrable_exp_neg_abs.const_mul (2 * Real.exp (-B) * K₀)).mono' hmajor_cont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hmaj_nn : 0 ≤ major t := by
      unfold major
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.cosh_pos _).le)
        (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hmaj_nn]
    have hch : Real.cosh (2 * t) ≤ Real.exp (2 * |t|) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
      have : Real.exp (-(2 * |t|)) ≤ Real.exp (2 * |t|) := Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
      linarith
    have hb : Real.exp (-α * Real.cosh (2 * t) + 2 * |t|) ≤ K₀ * Real.exp (-|t|) := by
      simpa [cosh_two_abs, abs_abs] using hK₀ |t|
    calc major t ≤ 2 * Real.exp (-B) * Real.exp (2 * |t|) * Real.exp (-α * Real.cosh (2 * t)) := by
          unfold major; gcongr
      _ = 2 * Real.exp (-B) * Real.exp (-α * Real.cosh (2 * t) + 2 * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-B) * (K₀ * Real.exp (-|t|)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * Real.exp (-B) * K₀ * Real.exp (-|t|) := by ring
  -- Bound ∫ major t ≤ 4 cosh 2 + 4 / c₀
  have hmajor_integral_le : (∫ t : ℝ, major t) ≤ 4 * Real.cosh 2 + 4 / c₀ := by
    have hsplit : (∫ t : ℝ, major t) =
        (∫ t in Icc (-1 : ℝ) 1, major t) + (∫ t in (Icc (-1 : ℝ) 1)ᶜ, major t) :=
      (integral_add_compl measurableSet_Icc hmajor_int).symm
    rw [hsplit]
    have hmid : (∫ t in Icc (-1 : ℝ) 1, major t) ≤ 4 * Real.cosh 2 := by
      have hle : ∀ t ∈ Icc (-1 : ℝ) 1, major t ≤ 2 * Real.cosh 2 := by
        intro t ht
        unfold major
        have heB : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hch : Real.cosh (2 * t) ≤ Real.cosh 2 := by
          have habs : |2 * t| ≤ |2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have ht' := abs_le.mpr ht
            linarith
          exact Real.cosh_le_cosh.mpr habs
        have hexp : Real.exp (-α * Real.cosh (2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos (2 * t)])
        have hch_pos : 0 ≤ Real.cosh (2 * t) := (Real.cosh_pos _).le
        have h1 : 2 * Real.exp (-B) * Real.cosh (2 * t) ≤ 2 * 1 * Real.cosh 2 := by nlinarith
        nlinarith [Real.exp_pos (-α * Real.cosh (2 * t))]
      calc (∫ t in Icc (-1 : ℝ) 1, major t)
          ≤ ∫ _ in Icc (-1 : ℝ) 1, (2 * Real.cosh 2 : ℝ) :=
            setIntegral_mono_on hmajor_int.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
              measurableSet_Icc hle
        _ = 4 * Real.cosh 2 := by
            rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]; norm_num; ring
    have htail : (∫ t in (Icc (-1 : ℝ) 1)ᶜ, major t) ≤ 4 / c₀ := by
      have heven : ∀ t : ℝ, major (-t) = major t := fun t => by
        unfold major; simp [Real.cosh_neg]
      have hcompl : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
        ext t; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
        constructor
        · intro h
          by_cases h1 : -1 ≤ t
          · right; exact lt_of_not_ge (fun h2 => h ⟨h1, h2⟩)
          · left; exact lt_of_not_ge h1
        · rintro (h | h) ⟨h1, h2⟩ <;> linarith
      rw [hcompl, setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; linarith [mem_Iio.mp h1, mem_Ioi.mp h2])
        measurableSet_Ioi hmajor_int.integrableOn hmajor_int.integrableOn]
      have hsym : (∫ t in Iio (-1 : ℝ), major t) = ∫ t in Ioi (1 : ℝ), major t := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_neg_eq_self]
        congr 1; funext t
        by_cases ht : 1 < t
        · have ht' : -t < -1 := by linarith
          simp [mem_Iio, mem_Ioi, ht, ht', heven]
        · have ht' : ¬ -t < -1 := by linarith
          simp [mem_Iio, mem_Ioi, ht, ht']
      rw [hsym]
      have hch_sh : ∀ t ∈ Ioi (1 : ℝ), major t ≤
          (2 / c₀) * (2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))) := by
        intro t ht
        have ht1 : 1 < t := mem_Ioi.mp ht
        have h3 : (3 : ℝ) ≤ Real.exp (4 * t) := by
          have : (4 : ℝ) ≤ 4 * t := by linarith
          have hadd := Real.add_one_le_exp (4 * t)
          linarith
        have hcs : Real.cosh (2 * t) ≤ 2 * Real.sinh (2 * t) := by
          rw [Real.cosh_eq, Real.sinh_eq]
          have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
          have hmul : 3 * Real.exp (-(2 * t)) ≤ Real.exp (2 * t) := by
            have h1 : Real.exp (4 * t) * Real.exp (-(2 * t)) = Real.exp (2 * t) := by
              rw [← Real.exp_add]; congr 1; ring
            nlinarith [Real.exp_pos (-(2 * t))]
          linarith
        unfold major
        have heq : (2 / c₀) * (2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))) =
            4 * Real.exp (-B) * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t)) := by
          unfold α; field_simp [c₀_pos.ne']; ring
        rw [heq]
        have : 0 ≤ Real.exp (-B) * Real.exp (-α * Real.cosh (2 * t)) := by positivity
        nlinarith
      let G : ℝ → ℝ := fun t => -Real.exp (-α * Real.cosh (2 * t))
      have hG_deriv : ∀ t ∈ Ici (1 : ℝ),
          HasDerivAt G (2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -α * Real.cosh (2 * x)) (-2 * α * Real.sinh (2 * t)) t := by
          have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
          have h3 := (Real.hasDerivAt_cosh (2 * t)).comp t h2
          simpa [mul_assoc, mul_left_comm, mul_comm] using h3.const_mul (-α)
        have h4 := h1.exp.fun_neg
        refine h4.congr_deriv ?_
        ring
      have hG_tend : Tendsto G atTop (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => Real.cosh (2 * t)) atTop atTop :=
          tendsto_atTop_mono (fun t => by
            simp only [Function.comp_apply, id_eq]
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * t))])
            ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_div_const
              (by norm_num : (0 : ℝ) < 2))
        have hneg : Tendsto (fun t : ℝ => -α * Real.cosh (2 * t)) atTop atBot := by
          have h1 := Filter.tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop hα)
          simpa [Function.comp_def, neg_mul] using h1
        simpa [G] using (Real.tendsto_exp_atBot.comp hneg).neg
      have hG_int : IntegrableOn
          (fun t : ℝ => 2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))) (Ioi 1) := by
        have hle : ∀ t ∈ Ioi (1 : ℝ),
            ‖2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))‖ ≤ c₀ * major t := by
          intro t ht
          have ht0 : 0 ≤ t := by linarith [mem_Ioi.mp ht]
          have hsh_nn : 0 ≤ Real.sinh (2 * t) := Real.sinh_nonneg_iff.mpr (by linarith)
          have hsh_le : Real.sinh (2 * t) ≤ Real.cosh (2 * t) := by
            rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(2 * t))]
          rw [Real.norm_of_nonneg (by positivity)]
          unfold major α
          have hfactor : 0 ≤ 2 * c₀ * Real.exp (-B) * Real.exp (-(c₀ * Real.exp (-B)) * Real.cosh (2 * t)) := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_left hsh_le hfactor]
        exact (hmajor_int.integrableOn.const_mul c₀).mono'
          (by fun_prop : Continuous (fun t : ℝ => 2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t)))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono hle)
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hG_int hG_tend
      have hIoi_le : (∫ t in Ioi (1 : ℝ), major t) ≤ 2 / c₀ := by
        calc (∫ t in Ioi (1 : ℝ), major t)
            ≤ ∫ t in Ioi (1 : ℝ), (2 / c₀) * (2 * α * Real.sinh (2 * t) * Real.exp (-α * Real.cosh (2 * t))) :=
              setIntegral_mono_on hmajor_int.integrableOn (hG_int.const_mul _) measurableSet_Ioi hch_sh
          _ = (2 / c₀) * (0 - G 1) := by rw [integral_const_mul, hval]
          _ = (2 / c₀) * Real.exp (-α * Real.cosh (2 * 1)) := by simp [G]
          _ ≤ (2 / c₀) * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Real.cosh_pos _).le)
          _ = 2 / c₀ := mul_one _
      linarith [show (2 : ℝ) / c₀ + 2 / c₀ = 4 / c₀ by ring]
    linarith
  have hline_cont : Continuous (fun t : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hf_cont : Continuous f := (continuous_hC B).comp hline_cont
  have hf'_cont : Continuous f' :=
    (continuous_const.mul (Complex.continuous_sinh.comp (continuous_const.mul hline_cont))).mul hf_cont
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (((hline_cont.mul continuous_const).neg).mul continuous_const)
  have he'_cont : Continuous e' := continuous_const.mul he_cont
  have hibp (R : ℝ) :
      (∫ t in (-R)..R, f' t * e t) + (∫ t in (-R)..R, f t * e' t) = f R * e R - f (-R) * e (-R) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => hf_deriv t) (fun t _ => he_deriv t)
      (hf'_cont.intervalIntegrable (-R) R) (he'_cont.intervalIntegrable (-R) R)
    linear_combination h
  have hf'e_int : Integrable (fun t => f' t * e t) := by
    refine (hmajor_int.mul_const (Real.exp (-η₀ * |y|))).mono'
      (hf'_cont.mul he_cont).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    have he_n : ‖e t‖ = Real.exp (-η₀ * |y|) := by
      unfold e; simpa [hsy] using norm_exp_neg_mul_I t s (y : ℂ)
    rw [he_n]
    exact mul_le_mul_of_nonneg_right (hf'_bound t) (Real.exp_pos _).le
  have hfe'_int : Integrable (fun t => f t * e' t) := by
    have h0 := integrable_hC_shift B s hs (y : ℂ)
    have h1 := h0.const_mul (-(y : ℂ) * Complex.I)
    refine h1.congr (Eventually.of_forall fun t => ?_)
    unfold f e' e; ring
  have hT1 := intervalIntegral_tendsto_integral hf'e_int tendsto_neg_atTop_atBot tendsto_id
  have hT2 := intervalIntegral_tendsto_integral hfe'_int tendsto_neg_atTop_atBot tendsto_id
  have hbd_vanish : Tendsto (fun R : ℝ => f R * e R - f (-R) * e (-R)) atTop (𝓝 0) := by
    have hfe_bd (x : ℝ) : ‖f x * e x‖ ≤
        Real.exp (-η₀ * |y|) * Real.exp (1 * (1 + max 0 (Real.log (2 * 1 / α)) / 2)) *
          Real.exp (-|x|) := by
      rw [norm_mul]
      have he_n : ‖e x‖ = Real.exp (-η₀ * |y|) := by
        unfold e; simpa [hsy] using norm_exp_neg_mul_I x s (y : ℂ)
      rw [he_n, mul_comm, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (norm_hC_le hs).trans (by simpa using exp_super_bound α 0 hα x)
    set K := Real.exp (-η₀ * |y|) * Real.exp (1 * (1 + max 0 (Real.log (2 * 1 / α)) / 2))
    have hdec : Tendsto (fun R : ℝ => K * Real.exp (-|R|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => K * Real.exp (-R)) atTop (𝓝 0) := by
        simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul K
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [abs_of_nonneg hR]
    have hpos : Tendsto (fun R : ℝ => f R * e R) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R => hfe_bd R) hdec
    have hneg : Tendsto (fun R : ℝ => f (-R) * e (-R)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R => by simpa [abs_neg] using hfe_bd (-R)) hdec
    simpa using hpos.sub hneg
  have hsum0 : (∫ t : ℝ, f' t * e t) + (∫ t : ℝ, f t * e' t) = 0 := by
    refine tendsto_nhds_unique (hT1.add hT2) ?_
    simpa only [id_eq, hibp] using hbd_vanish
  have hfe'_eq : (∫ t : ℝ, f t * e' t) = (-(y : ℂ) * Complex.I) * (∫ t : ℝ, f t * e t) := by
    rw [← integral_const_mul]
    congr 1; funext t; unfold e'; ring
  have hmul_eq : (-(y : ℂ) * Complex.I) * (∫ t : ℝ, f t * e t) = -(∫ t : ℝ, f' t * e t) := by
    rw [← hfe'_eq]; exact eq_neg_of_add_eq_zero_right hsum0
  have hnorm_eq : |y| * ‖∫ t : ℝ, f t * e t‖ = ‖∫ t : ℝ, f' t * e t‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) hmul_eq
    simpa [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] using this
  have hnorm_g : |y * g B y| = |y| * ‖∫ t : ℝ, f t * e t‖ / (2 * Real.pi) := by
    rw [abs_mul, show |g B y| = ‖gC B (y : ℂ)‖ by rw [gC_ofReal, Complex.norm_real, Real.norm_eq_abs],
      gC_shift B s hs (y : ℂ), norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_div_assoc]
  rw [hnorm_g, hnorm_eq]
  have hint_le : ‖∫ t : ℝ, f' t * e t‖ ≤ (∫ t : ℝ, major t) * Real.exp (-η₀ * |y|) := by
    refine (norm_integral_le_of_norm_le (hmajor_int.mul_const _)
      (Eventually.of_forall fun t => ?_)).trans_eq (integral_mul_const _ _)
    rw [norm_mul]
    have he_n : ‖e t‖ = Real.exp (-η₀ * |y|) := by
      unfold e; simpa [hsy] using norm_exp_neg_mul_I t s (y : ℂ)
    rw [he_n]
    exact mul_le_mul_of_nonneg_right (hf'_bound t) (Real.exp_pos _).le
  calc ‖∫ t : ℝ, f' t * e t‖ / (2 * Real.pi)
      ≤ ((∫ t : ℝ, major t) * Real.exp (-η₀ * |y|)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hint_le (by positivity)
    _ ≤ ((4 * Real.cosh 2 + 4 / c₀) * Real.exp (-η₀ * |y|)) / (2 * Real.pi) := by gcongr
    _ = (4 * Real.cosh 2 + 4 / c₀) / (2 * Real.pi) * Real.exp (-η₀ * |y|) := by ring

lemma g_master_bound :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ B : ℝ, 1 ≤ B → ∀ y : ℝ,
      |g B y| ≤ C_g * B * Real.exp (-η₀ * |y|) / (1 + B * |y|) := by
  have hc₀_pos := c₀_pos
  set C₁ : ℝ := (1 + |Real.log (1 / c₀)| + 4) / (2 * Real.pi)
  set C₂ : ℝ := (4 * Real.cosh 2 + 4 / c₀) / (2 * Real.pi)
  refine ⟨C₁ + C₂, by positivity, fun B hB y => ?_⟩
  have h1 := g_abs_le_B_exp hB y
  have h2 := mul_abs_g_le_exp (by linarith : 0 ≤ B) y
  have hC1 : (B + Real.log (1 / c₀) + 4) / (2 * Real.pi) ≤ C₁ * B := by
    unfold C₁
    have hlog_le : Real.log (1 / c₀) ≤ |Real.log (1 / c₀)| := le_abs_self _
    have hnum : B + Real.log (1 / c₀) + 4 ≤ (1 + |Real.log (1 / c₀)| + 4) * B := by
      nlinarith [abs_nonneg (Real.log (1 / c₀))]
    have := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    simpa [mul_div_right_comm] using this
  have h1' : |g B y| ≤ C₁ * B * Real.exp (-η₀ * |y|) :=
    h1.trans (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le)
  have h2' : B * |y| * |g B y| ≤ C₂ * B * Real.exp (-η₀ * |y|) := by
    rw [abs_mul] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ B)
    linarith
  have hden : 0 < 1 + B * |y| := by positivity
  rw [le_div_iff₀ hden]
  have hadd : (1 + B * |y|) * |g B y| = |g B y| + B * |y| * |g B y| := by ring
  linarith

/-!
### Rescaling limit of `g`, Fejér Fourier transform, and `M B (1/2) / B → 1/(2π)`
-/

private lemma approx_g_sinc {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    |2 * Real.pi * g B y - B * Real.sinc (B * y / 2)| ≤ 4 := by
  let χ : ℝ → ℝ := (Icc (-(B / 2)) (B / 2)).indicator (fun _ => (1 : ℝ))
  have hcmp (t : ℝ) : |hR B t - χ t| ≤ Real.exp (-|t - B / 2|) + Real.exp (-|t + B / 2|) := by
    have h0 : 0 < hR B t := Real.exp_pos _
    have h1 : hR B t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-B), Real.cosh_pos (2 * t)])
    have hc : Real.cosh (2 * t) = (Real.exp (2 * |t|) + Real.exp (-(2 * |t|))) / 2 := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
    have hbase : |hR B t - χ t| ≤ Real.exp (-|(|t| - B / 2)|) := by
      by_cases ht : |t| ≤ B / 2
      · rw [show χ t = 1 by exact indicator_of_mem (mem_Icc.mpr (abs_le.mp ht)) (fun _ => (1 : ℝ)),
          abs_of_nonpos (by linarith : hR B t - 1 ≤ 0), abs_of_nonpos (sub_nonpos.mpr ht)]
        have hc' : Real.cosh (2 * t) ≤ Real.exp (2 * |t|) := by
          rw [hc]
          linarith [Real.exp_le_exp.mpr (show -(2 * |t|) ≤ 2 * |t| by linarith [abs_nonneg t])]
        have hh := Real.add_one_le_exp (-Real.exp (-B) * Real.cosh (2 * t))
        have he : Real.exp (-B) * Real.exp (2 * |t|) ≤ Real.exp (- -(|t| - B / 2)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; linarith
        unfold hR
        linarith [mul_le_mul_of_nonneg_left hc' (Real.exp_pos (-B)).le]
      · rw [show χ t = 0 by exact indicator_of_notMem (fun hx => ht (abs_le.mpr (mem_Icc.mp hx))) (fun _ => (1 : ℝ)),
          sub_zero, abs_of_pos h0, abs_of_pos (sub_pos.mpr (not_le.mp ht))]
        have hh := Real.add_one_le_exp (-B + 2 * |t|)
        rw [Real.exp_add] at hh
        have hh' := mul_pos (Real.exp_pos (-B)) (Real.exp_pos (-(2 * |t|)))
        unfold hR
        rw [Real.exp_le_exp, hc]
        linarith
    refine hbase.trans ?_
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      exact le_add_of_le_of_nonneg le_rfl (Real.exp_pos _).le
    · rw [abs_of_neg (not_le.mp ht), show -t - B / 2 = -(t + B / 2) by ring, abs_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hicc : (∫ t : ℝ, χ t * Real.cos (t * y)) = B * Real.sinc (B * y / 2) := by
    have h1 : (fun t => χ t * Real.cos (t * y)) =
        (Icc (-(B / 2)) (B / 2)).indicator (fun t => Real.cos (t * y)) := by
      funext t; simp [χ, Set.indicator]
    rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(B / 2) ≤ B / 2)]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hb : B = 0
    · simp [hb]
    have hBy_ne : B * y / 2 ≠ 0 := div_ne_zero (mul_ne_zero hb hy) two_ne_zero
    rw [intervalIntegral.integral_comp_mul_right Real.cos hy, integral_cos, smul_eq_mul,
      neg_mul, Real.sin_neg, Real.sinc_of_ne_zero hBy_ne,
      show B / 2 * y = B * y / 2 by ring]
    field_simp
    ring
  let e : ℝ → ℝ := fun t => Real.exp (-|t - B / 2|) + Real.exp (-|t + B / 2|)
  have he : Integrable e :=
    (integrable_exp_neg_abs.comp_sub_right (B / 2)).add
      (integrable_exp_neg_abs.comp_add_right (B / 2))
  have hs : Integrable (fun t => χ t * Real.cos (t * y)) := by
    have hi : Integrable χ :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    exact hi.norm.mono' (hi.aestronglyMeasurable.mul (by fun_prop : Continuous (fun t => Real.cos (t * y))).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  have hbd (t : ℝ) : ‖hR B t * Real.cos (t * y) - χ t * Real.cos (t * y)‖ ≤ e t := by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hcmp t)
  have hr : Integrable (fun t => hR B t * Real.cos (t * y)) :=
    (he.mono' ((by unfold hR; fun_prop : Continuous (fun t => hR B t * Real.cos (t * y))).aestronglyMeasurable.sub
      hs.aestronglyMeasurable) (Eventually.of_forall hbd)).add hs |>.congr
      (Eventually.of_forall fun t => sub_add_cancel _ _)
  rw [g_eq_cos_integral, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), ← hicc,
    ← integral_sub hr hs, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hr.sub hs).norm he hbd).trans_eq ?_)
  unfold e
  rw [integral_add (integrable_exp_neg_abs.comp_sub_right _) (integrable_exp_neg_abs.comp_add_right _),
    integral_sub_right_eq_self (fun t => Real.exp (-|t|)),
    integral_add_right_eq_self (fun t => Real.exp (-|t|)), integral_exp_neg_abs]
  norm_num

lemma tendsto_g_div_B (a : ℝ) :
    Tendsto (fun B : ℝ => g B (a / B) / B) atTop (𝓝 (Real.sinc (a / 2) / (2 * Real.pi))) := by
  have h0 : Tendsto (fun B : ℝ => (2 * Real.pi * g B (a / B) - B * Real.sinc (B * (a / B) / 2)) / B)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := (4 : ℝ)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (approx_g_sinc hB.le _) hB.le
  have h1 := (h0.add_const (Real.sinc (a / 2))).div_const (2 * Real.pi)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [mul_div_cancel₀ _ hB.ne']
  field_simp [hB.ne', Real.pi_pos.ne']
  ring

/-!
### Fejér kernel Fourier transform: `∫ v, exp(i (α/2) v) * sinc(v/2)^2 / (2π) = max (1 - |α|/2) 0`
-/

lemma fejer_fourier (α : ℝ) :
    (∫ v : ℝ, Complex.exp (((α / 2 * v : ℝ) : ℂ) * Complex.I) *
      (((Real.sinc (v / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) =
      ((max (1 - |α| / 2) 0 : ℝ) : ℂ) := by
  set a₀ : ℝ := 1 / (4 * Real.pi)
  have ha₀ : 0 < a₀ := by positivity
  let box : ℝ → ℂ := (Icc (-a₀) a₀).indicator (fun _ => (1 : ℂ))
  let tri : ℝ → ℝ := fun x => max (2 * a₀ - |x|) 0 / (2 * a₀)
  let T : ℝ → ℂ := fun x => (tri x : ℂ)
  let P : ℝ → ℂ := fun x => (((Real.sinc (x / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ)
  have hbox_int : Integrable box :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hosc (c : ℝ) :
      (∫ v in (-a₀)..a₀, Complex.exp (((c * v : ℝ) : ℂ) * Complex.I)) =
        ((2 * a₀ * Real.sinc (c * a₀) : ℝ) : ℂ) := by
    by_cases hz : c = 0
    · simp [hz, intervalIntegral.integral_const]; ring
    rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hz,
      mul_neg, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    push_cast
    field_simp [show (c : ℂ) ≠ 0 by exact_mod_cast hz]
  have hbox_hat (x : ℝ) : 𝓕 box x = ((2 * a₀ * Real.sinc (x / 2) : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    set c : ℝ := -2 * Real.pi * x
    have h (v : ℝ) : Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) • box v =
        (Icc (-a₀) a₀).indicator (fun t => Complex.exp (((c * t : ℝ) : ℂ) * Complex.I)) v := by
      rw [show -2 * Real.pi * v * x = c * v by unfold c; ring]
      by_cases hv : v ∈ Icc (-a₀) a₀ <;> simp [box, hv]
    simp_rw [h]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -a₀ ≤ a₀ by linarith), hosc]
    rw [show c * a₀ = -(x / 2) by unfold c a₀; field_simp; ring, Real.sinc_neg]
  have htri (x : ℝ) :
      (box ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] box) x = ((max (2 * a₀ - |x|) 0 : ℝ) : ℂ) := by
    let b := max (-a₀) (x - a₀)
    let d := min a₀ (x + a₀)
    have he (t : ℝ) : box t * box (x - t) = (Icc b d).indicator (fun _ => (1 : ℂ)) t := by
      have hm : t ∈ Icc b d ↔ t ∈ Icc (-a₀) a₀ ∧ x - t ∈ Icc (-a₀) a₀ := by
        simp only [mem_Icc, b, d, max_le_iff, le_min_iff]
        constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> constructor <;> constructor <;> linarith
      unfold box
      by_cases h : t ∈ Icc (-a₀) a₀ <;> by_cases h' : x - t ∈ Icc (-a₀) a₀ <;> simp [hm, h, h']
    have hlen : d - b = 2 * a₀ - |x| := by
      unfold d b
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp only [convolution_def, ContinuousLinearMap.mul_apply', he]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, hlen,
      Complex.real_smul, mul_one]
  have hT_eq : T = (((2 * a₀ : ℝ) : ℂ)⁻¹) • (box ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] box) := by
    funext x
    simp only [T, tri, Pi.smul_apply, htri, smul_eq_mul, div_eq_mul_inv, mul_comm]
    push_cast; ring
  have hT_int : Integrable T := by
    rw [hT_eq]
    exact (hbox_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hbox_int).smul _
  have hT_hat : 𝓕 T = P := by
    have scale (z : ℂ) (f : ℝ → ℂ) : 𝓕 (z • f) = z • 𝓕 f := by
      funext t
      simp only [Real.fourier_real_eq_integral_exp_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ z, integral_const_mul]
    rw [hT_eq, scale]
    funext x
    rw [Pi.smul_apply, Real.fourier_mul_convolution_eq hbox_int hbox_int, hbox_hat, smul_eq_mul]
    simp only [P, a₀]
    push_cast
    field_simp
    ring
  have hP_int : Integrable P := by
    have hcont : Continuous P := by
      unfold P; fun_prop
    refine (integrable_inv_one_add_sq.const_mul (5 / (2 * Real.pi))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [P, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sinc (x / 2)) ^ 2 / (2 * Real.pi))]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hx := Real.abs_sinc_le_one (x / 2)
    have hy := Real.abs_sin_le_one (x / 2)
    have h : Real.sinc (x / 2) * x = 2 * Real.sin (x / 2) := by
      by_cases hz : x = 0
      · simp [hz]
      rw [Real.sinc_of_ne_zero (by positivity)]; field_simp
    have ha := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at ha hb
    rw [mul_add, ← mul_pow, h]; nlinarith
  have hT_cont : Continuous T := by unfold T tri; fun_prop
  have hT_even (x : ℝ) : T (-x) = T x := by simp [T, tri]
  have hP_hat : 𝓕 P = T := by
    have h := hT_cont.fourierInv_fourier_eq hT_int (by rw [hT_hat]; exact hP_int)
    rw [hT_hat] at h
    funext x
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg, hT_even] using congrFun h (-x)
  -- Evaluate 𝓕 P at x = -α / (4π)
  have heval := congrFun hP_hat (-α / (4 * Real.pi))
  rw [Real.fourier_real_eq_integral_exp_smul] at heval
  have hlhs : (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (-α / (4 * Real.pi)) : ℝ) : ℂ) * Complex.I) • P v) =
      ∫ v : ℝ, Complex.exp (((α / 2 * v : ℝ) : ℂ) * Complex.I) *
        (((Real.sinc (v / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := by
    congr 1; funext v
    rw [smul_eq_mul]
    congr 2
    have : -2 * Real.pi * v * (-α / (4 * Real.pi)) = α / 2 * v := by
      field_simp [Real.pi_pos.ne']; ring
    rw [this]
  have hrhs : T (-α / (4 * Real.pi)) = ((max (1 - |α| / 2) 0 : ℝ) : ℂ) := by
    unfold T tri a₀
    congr 1
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    have h2a : 2 * (1 / (4 * Real.pi)) = 1 / (2 * Real.pi) := by ring
    rw [h2a, div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi))⁻¹),
      zero_mul, ← div_eq_mul_inv]
    congr 1
    field_simp [Real.pi_pos.ne']
    ring
  rw [← hlhs, heval, hrhs]

lemma integral_sinc_sq_div_two_pi :
    (∫ v : ℝ, (Real.sinc (v / 2)) ^ 2 / (2 * Real.pi)) = 1 := by
  have h := fejer_fourier 0
  simp only [zero_div, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, abs_zero,
    sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at h
  have h' : (∫ v : ℝ, (((Real.sinc (v / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) =
      ((∫ v : ℝ, (Real.sinc (v / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := integral_ofReal
  rw [h'] at h
  exact Complex.ofReal_injective h

lemma tendsto_M_div_B :
    Tendsto (fun B : ℝ => M B (1 / 2) / B) atTop (𝓝 (1 / (2 * Real.pi))) := by
  obtain ⟨C_g, hCg_pos, hCg⟩ := g_master_bound
  have hrewrite : ∀ᶠ B : ℝ in atTop,
      M B (1 / 2) / B = ∫ a : ℝ, Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    unfold M
    have hsub := Measure.integral_comp_inv_mul_left (fun y : ℝ => Real.exp (1 / 2 * y) * (g B y) ^ 2) B
    rw [smul_eq_mul, abs_of_pos hB] at hsub
    have h1 : (∫ a : ℝ, Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2) =
        (∫ a : ℝ, Real.exp (1 / 2 * (B⁻¹ * a)) * (g B (B⁻¹ * a)) ^ 2) / B ^ 2 := by
      rw [← integral_div]
      congr 1; funext a
      rw [inv_mul_eq_div, div_pow, show (1 : ℝ) / 2 * (a / B) = a / (2 * B) by ring, mul_div_assoc]
    rw [h1, hsub]
    field_simp [hB.ne']
  have hdom_int : Integrable (fun a : ℝ => C_g ^ 2 * (1 + |a|)⁻¹ ^ 2) := by
    have hcont : Continuous (fun a : ℝ => (1 + |a|)⁻¹ ^ 2) :=
      ((continuous_const.add continuous_abs).inv₀
        (fun a => (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg a)).ne')).pow 2
    refine ((integrable_inv_one_add_sq.const_mul 2).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)).const_mul (C_g ^ 2)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : 1 + a ^ 2 ≤ 2 * (1 + |a|) ^ 2 := by
      have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      nlinarith [sq_nonneg (|a| - 1), abs_nonneg a]
    rw [inv_pow, inv_eq_one_div, show 2 * (1 + a ^ 2)⁻¹ = 2 / (1 + a ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htend : Tendsto (fun B : ℝ => ∫ a : ℝ, Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2)
      atTop (𝓝 (∫ a : ℝ, (Real.sinc (a / 2) / (2 * Real.pi)) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a : ℝ => C_g ^ 2 * (1 + |a|)⁻¹ ^ 2) ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun B => ?_
      have hcg : Continuous (g B) := by
        have := (gC_differentiable B).continuous.comp Complex.continuous_ofReal
        have hre : (fun y : ℝ => (gC B (y : ℂ)).re) = g B := by
          funext y; rw [gC_ofReal, Complex.ofReal_re]
        rw [← hre]; exact Complex.continuous_re.comp this
      exact (by fun_prop : Continuous (fun a : ℝ => Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
      have hB_pos : 0 < B := by linarith
      refine Eventually.of_forall fun a => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hg := hCg B hB (a / B)
      rw [abs_div, abs_of_pos hB_pos, mul_div_cancel₀ _ hB_pos.ne'] at hg
      have hg' : |g B (a / B) / B| ≤ C_g * Real.exp (-η₀ * (|a| / B)) / (1 + |a|) := by
        rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
        have : C_g * Real.exp (-η₀ * (|a| / B)) / (1 + |a|) * B =
            C_g * B * Real.exp (-η₀ * (|a| / B)) / (1 + |a|) := by ring
        linarith
      have hsq : (g B (a / B) / B) ^ 2 ≤
          C_g ^ 2 * Real.exp (2 * (-η₀ * (|a| / B))) / (1 + |a|) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hg' 2
        rw [sq_abs] at h1
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
      have hexp_le : Real.exp (a / (2 * B)) * Real.exp (2 * (-η₀ * (|a| / B))) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have h1 : a / (2 * B) ≤ |a| / (2 * B) :=
          div_le_div_of_nonneg_right (le_abs_self a) (by positivity)
        have h2 : |a| / (2 * B) + 2 * (-η₀ * (|a| / B)) = (1 / 2 - 2 * η₀) * (|a| / B) := by ring
        have h3 : 1 / 2 - 2 * η₀ ≤ 0 := by unfold η₀; norm_num
        nlinarith [div_nonneg (abs_nonneg a) hB_pos.le]
      calc Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2
          ≤ Real.exp (a / (2 * B)) * (C_g ^ 2 * Real.exp (2 * (-η₀ * (|a| / B))) / (1 + |a|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = C_g ^ 2 * (Real.exp (a / (2 * B)) * Real.exp (2 * (-η₀ * (|a| / B)))) / (1 + |a|) ^ 2 := by ring
        _ ≤ C_g ^ 2 * 1 / (1 + |a|) ^ 2 := by gcongr
        _ = C_g ^ 2 * (1 + |a|)⁻¹ ^ 2 := by rw [inv_pow]; ring
    · refine Eventually.of_forall fun a => ?_
      have he : Tendsto (fun B : ℝ => Real.exp (a / (2 * B))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun B : ℝ => a / (2 * B)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
      simpa using he.mul ((tendsto_g_div_B a).pow 2)
  have hval : (∫ a : ℝ, (Real.sinc (a / 2) / (2 * Real.pi)) ^ 2) = 1 / (2 * Real.pi) := by
    have hfun : (fun a : ℝ => (Real.sinc (a / 2) / (2 * Real.pi)) ^ 2) =
        fun a : ℝ => (1 / (2 * Real.pi)) * ((Real.sinc (a / 2)) ^ 2 / (2 * Real.pi)) := by
      funext a; ring
    rw [hfun, integral_const_mul, integral_sinc_sq_div_two_pi, mul_one]
  rw [hval] at htend
  exact htend.congr' (hrewrite.mono fun _ h => h.symm)

lemma exists_B1_M_bounds :
    ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
      B / (4 * Real.pi) ≤ M B (1 / 2) ∧ M B (1 / 2) ≤ B / Real.pi := by
  have hlt1 : 1 / (4 * Real.pi) < 1 / (2 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_pos])
  have hlt2 : 1 / (2 * Real.pi) < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos (by linarith [Real.pi_pos])
  have hev := (tendsto_M_div_B.eventually (Ioo_mem_nhds hlt1 hlt2)).and (eventually_ge_atTop (2 : ℝ))
  rcases eventually_atTop.mp hev with ⟨B₁, hB₁⟩
  refine ⟨max 2 B₁, le_max_left _ _, fun B hB => ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hB2⟩ := hB₁ B (le_trans (le_max_right _ _) hB)
  have hB_pos : 0 < B := by linarith
  constructor
  · have := (le_div_iff₀ hB_pos).mp hlo.le
    linarith [show 1 / (4 * Real.pi) * B = B / (4 * Real.pi) by ring]
  · have := (div_le_iff₀ hB_pos).mp hhi.le
    linarith [show 1 / Real.pi * B = B / Real.pi by ring]

lemma continuous_g (B : ℝ) : Continuous (g B) := by
  have h := (gC_differentiable B).continuous.comp Complex.continuous_ofReal
  have hre : (fun y : ℝ => (gC B (y : ℂ)).re) = g B := by
    funext y; rw [gC_ofReal, Complex.ofReal_re]
  rw [← hre]; exact Complex.continuous_re.comp h

lemma W_nonneg {B : ℝ} (hM : 0 ≤ M B (1 / 2)) (x : ℝ) :
    0 ≤ W B (1 / 2) x := by
  unfold W
  split_ifs with hx
  · positivity
  · exact le_rfl

lemma W_pointwise_bound :
    ∃ (B₁ C_W : ℝ), 2 ≤ B₁ ∧ 0 < C_W ∧ ∀ B : ℝ, B₁ ≤ B →
      0 < M B (1 / 2) ∧
      (∀ x : ℝ, 0 < x →
        W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2) := by
  obtain ⟨B₁, hB₁, hM⟩ := exists_B1_M_bounds
  obtain ⟨C_g, hCg_pos, hCg⟩ := g_master_bound
  refine ⟨B₁, 8 * Real.pi * C_g ^ 2, hB₁, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hM_lo := (hM B hB).1
  have hM_pos : 0 < M B (1 / 2) := lt_of_lt_of_le (by positivity) hM_lo
  refine ⟨hM_pos, fun x hx => ?_⟩
  unfold W
  rw [ite_eq_left hx]
  have hx2 : x / (1 / 2 : ℝ) = 2 * x := by ring
  rw [hx2]
  have hg := hCg B hB1 (Real.log (2 * x))
  have hgsq := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs, div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul] at hgsq
  have h2η : (2 : ℕ) * (-η₀ * |Real.log (2 * x)|) = -2 * η₀ * |Real.log (2 * x)| := by push_cast; ring
  rw [h2η] at hgsq
  have hden_ge : B / (8 * Real.pi) ≤ (1 / 2 : ℝ) * M B (1 / 2) := by
    linarith [show (1 / 2 : ℝ) * (B / (4 * Real.pi)) = B / (8 * Real.pi) by ring]
  have hnum_nn : 0 ≤ (2 * x) ^ (-(1 / 2 : ℝ)) * (g B (Real.log (2 * x))) ^ 2 := by positivity
  calc (2 * x) ^ (-(1 / 2 : ℝ)) * (g B (Real.log (2 * x))) ^ 2 / ((1 / 2) * M B (1 / 2))
      ≤ (2 * x) ^ (-(1 / 2 : ℝ)) * (C_g ^ 2 * B ^ 2 * Real.exp (-2 * η₀ * |Real.log (2 * x)|) /
          (1 + B * |Real.log (2 * x)|) ^ 2) / (B / (8 * Real.pi)) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hgsq (by positivity))
          (by positivity) hden_ge
    _ = 8 * Real.pi * C_g ^ 2 * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2 := by
        field_simp [(by linarith : B ≠ 0), Real.pi_pos.ne']

lemma W_decay_large {B C_W : ℝ} (hB : 0 < B) (hCW : 0 < C_W)
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (x : ℝ) (hx : 0 < x) :
    W B (1 / 2) x ≤ C_W * B * min ((2 * x) ^ (104 / 100 : ℝ)) ((2 * x) ^ (-(204 / 100 : ℝ))) := by
  have h1 := hW x hx
  have hden : (1 : ℝ) ≤ (1 + B * |Real.log (2 * x)|) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + B * |Real.log (2 * x)| := by linarith [mul_nonneg hB.le (abs_nonneg (Real.log (2 * x)))]
    nlinarith
  have h2 : W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-2 * η₀ * |Real.log (2 * x)|) :=
    h1.trans (div_le_self (by positivity) hden)
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_min_iff]
  have h2x : 0 < 2 * x := by positivity
  constructor
  · -- (2x)^(-1/2) * exp(-1.54 |log(2x)|) ≤ (2x)^(1.04)
    rw [Real.rpow_def_of_pos h2x, Real.rpow_def_of_pos h2x, ← Real.exp_add, Real.exp_le_exp]
    have : -2 * η₀ * |Real.log (2 * x)| ≤ 154 / 100 * Real.log (2 * x) := by
      unfold η₀; linarith [neg_le_abs (Real.log (2 * x))]
    linarith
  · -- (2x)^(-1/2) * exp(-1.54 |log(2x)|) ≤ (2x)^(-2.04)
    rw [Real.rpow_def_of_pos h2x, Real.rpow_def_of_pos h2x, ← Real.exp_add, Real.exp_le_exp]
    have : -2 * η₀ * |Real.log (2 * x)| ≤ -(154 / 100) * Real.log (2 * x) := by
      unfold η₀; linarith [le_abs_self (Real.log (2 * x))]
    linarith

end FixedEvenDirectSpectrumBudgetCentralCount.Window
