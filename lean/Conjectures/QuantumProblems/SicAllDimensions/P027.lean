import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P022
import Conjectures.QuantumProblems.SicAllDimensions.P025
import Conjectures.QuantumProblems.SicAllDimensions.P026

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex
namespace SIC
private theorem hyperbolicGammaLog_comparison_error_eq {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2) :
    hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
        Real.pi / 24 * (a₁ / a₂ + a₂ / a₁) =
      ((hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 *
          (hyperbolicGammaLog (hyperbolicComparisonPeriod a₁ a₂)
                (hyperbolicComparisonPeriod a₁ a₂) z +
            Real.pi * z ^ 2 / (2 * (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2) +
            Real.pi / 12) + hyperbolicComparisonIntegral a₁ a₂ z) / (a₁ * a₂) := by
  let a := hyperbolicComparisonPeriod a₁ a₂
  have ha : 0 < a := hyperbolicComparisonPeriod_pos h₁ h₂
  have hs : (a : ℂ) ^ 2 = ((a₁ ^ 2 + a₂ ^ 2) / 2 : ℝ) := by
    exact_mod_cast sq_hyperbolicComparisonPeriod a₁ a₂
  have hcmp := hyperbolicGammaLog_comparison h₁ h₂ hz
  have h₁c : (a₁ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h₁)
  have h₂c : (a₂ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h₂)
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  change (a₁ : ℂ) * a₂ * hyperbolicGammaLog a₁ a₂ z =
    (a : ℂ) ^ 2 * hyperbolicGammaLog a a z +
      hyperbolicComparisonIntegral a₁ a₂ z at hcmp
  rw [hs] at hcmp
  change hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
      Real.pi / 24 * (a₁ / a₂ + a₂ / a₁) =
    ((a : ℂ) ^ 2 * (hyperbolicGammaLog a a z +
        Real.pi * z ^ 2 / (2 * (a : ℂ) ^ 2) + Real.pi / 12) +
      hyperbolicComparisonIntegral a₁ a₂ z) / (a₁ * a₂)
  field_simp
  rw [hs]
  push_cast at hcmp ⊢
  linear_combination 576 * hcmp
private theorem norm_hyperbolicGammaLog_add_le_of_errors {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2)
    {K C₁ C₂ : ℝ}
    (hself : ‖hyperbolicGammaLog (hyperbolicComparisonPeriod a₁ a₂)
        (hyperbolicComparisonPeriod a₁ a₂) z +
        Real.pi * z ^ 2 / (2 * (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2) +
        Real.pi / 12‖ ≤ C₁ * K)
    (hcomparison : ‖hyperbolicComparisonIntegral a₁ a₂ z‖ ≤ C₂ * K) :
    ‖hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
        Real.pi / 24 * (a₁ / a₂ + a₂ / a₁)‖ ≤
      ((hyperbolicComparisonPeriod a₁ a₂ ^ 2 * C₁ + C₂) / (a₁ * a₂)) * K := by
  let a := hyperbolicComparisonPeriod a₁ a₂
  let E : ℂ := hyperbolicGammaLog a a z + Real.pi * z ^ 2 / (2 * (a : ℂ) ^ 2) +
    Real.pi / 12
  let D : ℂ := hyperbolicComparisonIntegral a₁ a₂ z
  have ha : 0 < a := hyperbolicComparisonPeriod_pos h₁ h₂
  have hden : 0 < a₁ * a₂ := mul_pos h₁ h₂
  have hnorma : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by
    simp [norm_pow, abs_of_pos ha]
  have hnum : ‖(a : ℂ) ^ 2 * E + D‖ ≤ (a ^ 2 * C₁ + C₂) * K := by
    calc
      _ ≤ ‖(a : ℂ) ^ 2 * E‖ + ‖D‖ := norm_add_le _ _
      _ = a ^ 2 * ‖E‖ + ‖D‖ := by rw [norm_mul, hnorma]
      _ ≤ a ^ 2 * (C₁ * K) + C₂ * K := by
        have hmul := mul_le_mul_of_nonneg_left hself (sq_nonneg a)
        dsimp [E, D] at hmul ⊢
        linarith [hcomparison]
      _ = (a ^ 2 * C₁ + C₂) * K := by ring
  calc
    ‖hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
        Real.pi / 24 * (a₁ / a₂ + a₂ / a₁)‖ =
      ‖(a : ℂ) ^ 2 * E + D‖ / (a₁ * a₂) := by
        rw [hyperbolicGammaLog_comparison_error_eq h₁ h₂ hz]
        simp [E, D, a, abs_of_pos h₁, abs_of_pos h₂]
    _ ≤ ((a ^ 2 * C₁ + C₂) / (a₁ * a₂)) * K := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
private theorem exp_hyperbolicComparisonPeriod_le {a₁ a₂ : ℝ} (h₁ : 0 < a₁)
    (h₂ : 0 < a₂) {ε t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((ε - 2 * Real.pi / hyperbolicComparisonPeriod a₁ a₂) * t) ≤
      Real.exp ((ε - 2 * Real.pi / max a₁ a₂) * t) := by
  have ha := hyperbolicComparisonPeriod_pos h₁ h₂
  have hle := hyperbolicComparisonPeriod_le_max h₁ h₂
  have hdiv : Real.pi / max a₁ a₂ ≤
      Real.pi / hyperbolicComparisonPeriod a₁ a₂ :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) ha hle
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ ht
  calc
    ε - 2 * Real.pi / hyperbolicComparisonPeriod a₁ a₂ =
        ε - 2 * (Real.pi / hyperbolicComparisonPeriod a₁ a₂) := by ring
    _ ≤ ε - 2 * (Real.pi / max a₁ a₂) := by linarith
    _ = ε - 2 * Real.pi / max a₁ a₂ := by ring
private theorem hyperbolicComparison_shift_rate {a₁ a₂ : ℝ} (h₁ : 0 < a₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < Real.pi / max a₁ a₂ ∧
      ∀ t : ℝ, 0 ≤ t →
        Real.exp (-2 * r * t) ≤ Real.exp ((ε - 2 * Real.pi / max a₁ a₂) * t) := by
  have hm : 0 < max a₁ a₂ := lt_of_lt_of_le h₁ (le_max_left a₁ a₂)
  let δ := min ε (Real.pi / max a₁ a₂)
  let r := Real.pi / max a₁ a₂ - δ / 2
  have hπ : 0 < Real.pi / max a₁ a₂ := div_pos Real.pi_pos hm
  have hδ : 0 < δ := lt_min hε hπ
  have hr : 0 < r := by
    have := min_le_right ε (Real.pi / max a₁ a₂)
    dsimp [r, δ]
    linarith
  have hrπ : r < Real.pi / max a₁ a₂ := by dsimp [r]; linarith
  refine ⟨r, hr, hrπ, ?_⟩
  intro t ht
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ ht
  dsimp [r, δ]
  have := min_le_left ε (Real.pi / max a₁ a₂)
  calc
    -2 * (Real.pi / max a₁ a₂ - min ε (Real.pi / max a₁ a₂) / 2) =
        min ε (Real.pi / max a₁ a₂) - 2 * (Real.pi / max a₁ a₂) := by ring
    _ ≤ ε - 2 * (Real.pi / max a₁ a₂) := by linarith
    _ = ε - 2 * Real.pi / max a₁ a₂ := by ring
private theorem le_max_mul_exp_of_le {x C s t : ℝ}
    (hbound : x ≤ C * Real.exp s) (hrate : Real.exp s ≤ Real.exp t) :
    x ≤ max C 0 * Real.exp t := by
  calc
    x ≤ C * Real.exp s := hbound
    _ ≤ max C 0 * Real.exp s :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt (Real.exp_pos _))
    _ ≤ max C 0 * Real.exp t :=
      mul_le_mul_of_nonneg_left hrate (le_max_right C 0)
theorem norm_hyperbolicGammaLog_add_le {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) {ε c : ℝ}
    (hε : 0 < ε) (hc : c < (a₁ + a₂) / 2) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ c →
      ‖hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
          Real.pi / 24 * (a₁ / a₂ + a₂ / a₁)‖ ≤
        C * Real.exp ((ε - 2 * Real.pi / max a₁ a₂) * z.re) := by
  let a := hyperbolicComparisonPeriod a₁ a₂
  have ha : 0 < a := hyperbolicComparisonPeriod_pos h₁ h₂
  have hc' : c < a := lt_of_lt_of_le hc (add_div_two_le_hyperbolicComparisonPeriod a₁ a₂)
  obtain ⟨C₁, hC₁⟩ := norm_hyperbolicGammaLog_self_add_le ha hε hc'
  obtain ⟨r, hr, hrπ, hrate₂⟩ := hyperbolicComparison_shift_rate h₁ hε
  obtain ⟨C₂, hC₂⟩ := norm_hyperbolicComparisonIntegral_le h₁ h₂ hc hr hrπ
  refine ⟨(a ^ 2 * max C₁ 0 + max C₂ 0) / (a₁ * a₂), ?_⟩
  intro z hzre hzim
  have hzstrip : |z.im| < (a₁ + a₂) / 2 := lt_of_le_of_lt hzim hc
  have hself : ‖hyperbolicGammaLog a a z + Real.pi * z ^ 2 / (2 * (a : ℂ) ^ 2) +
      Real.pi / 12‖ ≤ max C₁ 0 * Real.exp ((ε - 2 * Real.pi / max a₁ a₂) * z.re) :=
    le_max_mul_exp_of_le (hC₁ z hzre hzim)
      (exp_hyperbolicComparisonPeriod_le h₁ h₂ hzre)
  have hcomparison : ‖hyperbolicComparisonIntegral a₁ a₂ z‖ ≤
      max C₂ 0 * Real.exp ((ε - 2 * Real.pi / max a₁ a₂) * z.re) :=
    le_max_mul_exp_of_le (hC₂ z hzim) (hrate₂ z.re hzre)
  exact norm_hyperbolicGammaLog_add_le_of_errors h₁ h₂ hzstrip hself hcomparison
end SIC
end
end

section
open Complex Filter Topology
namespace SIC
theorem norm_exp_two_pi_I_mul (v : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * v)‖ = Real.exp (-2 * Real.pi * v.im) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]
lemma norm_mul_sub_one_le {R : Type*} [SeminormedRing R] (z w : R) :
    ‖z * w - 1‖ ≤ (1 + ‖z - 1‖) * ‖w - 1‖ + ‖z - 1‖ := by
  calc
    ‖z * w - 1‖ = ‖(z - 1) * (w - 1) + (z - 1) + (w - 1)‖ := by
      congr 1
      noncomm_ring
    _ ≤ ‖(z - 1) * (w - 1)‖ + ‖z - 1‖ + ‖w - 1‖ := norm_add₃_le
    _ ≤ ‖z - 1‖ * ‖w - 1‖ + ‖z - 1‖ + ‖w - 1‖ := by
      gcongr
      exact norm_mul_le _ _
    _ = (1 + ‖z - 1‖) * ‖w - 1‖ + ‖z - 1‖ := by ring
lemma norm_mul_sub_one_le_of_exponential_bounds {R : Type*} [SeminormedRing R]
    (u v : R) {A B p q y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hu : ‖u - 1‖ ≤ A * Real.exp (-p * y))
    (hv : ‖v - 1‖ ≤ B * Real.exp (-q * y)) :
    ‖u * v - 1‖ ≤ ((1 + A) * B + A) * Real.exp (-(min p q) * y) := by
  have hA : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (u - 1)).trans hu) (Real.exp_pos _)
  have hB : 0 ≤ B :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (v - 1)).trans hv) (Real.exp_pos _)
  have hep : Real.exp (-p * y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have huA : ‖u - 1‖ ≤ A := hu.trans (by simpa using mul_le_mul_of_nonneg_left hep hA)
  have hpmin : Real.exp (-p * y) ≤ Real.exp (-(min p q) * y) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left p q])
  have hqmin : Real.exp (-q * y) ≤ Real.exp (-(min p q) * y) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right p q])
  calc
    ‖u * v - 1‖ ≤ (1 + ‖u - 1‖) * ‖v - 1‖ + ‖u - 1‖ := norm_mul_sub_one_le u v
    _ ≤ (1 + A) * (B * Real.exp (-q * y)) + A * Real.exp (-p * y) := by gcongr
    _ ≤ (1 + A) * (B * Real.exp (-(min p q) * y)) +
        A * Real.exp (-(min p q) * y) := by gcongr
    _ = ((1 + A) * B + A) * Real.exp (-(min p q) * y) := by ring
lemma norm_inv_sub_one_le_two_mul_norm_sub_one {R : Type*} [NormedDivisionRing R] (w : R)
    (hw : ‖w - 1‖ ≤ 1 / 2) :
    w ≠ 0 ∧ ‖w⁻¹ - 1‖ ≤ 2 * ‖w - 1‖ := by
  have hrev := norm_sub_norm_le (1 : R) w
  rw [norm_one, norm_sub_rev] at hrev
  have hnorm : 1 / 2 ≤ ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hnorm)
  have hinv : w⁻¹ - 1 = (1 - w) / w := by
    rw [div_eq_mul_inv, sub_mul, one_mul, mul_inv_cancel₀ hwne]
  refine ⟨hwne, ?_⟩
  rw [hinv, norm_div, norm_sub_rev]
  calc
    ‖w - 1‖ / ‖w‖ ≤ ‖w - 1‖ / (1 / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hnorm
    _ = 2 * ‖w - 1‖ := by ring
lemma norm_div_le_three_of_norm_sub_one_le_half
    {R : Type*} [NormedDivisionRing R] (u v : R)
    (hu : ‖u - 1‖ ≤ 1 / 2) (hv : ‖v - 1‖ ≤ 1 / 2) :
    ‖u / v‖ ≤ 3 := by
  obtain ⟨_, hinv⟩ := norm_inv_sub_one_le_two_mul_norm_sub_one v hv
  have huNorm : ‖u‖ ≤ 3 / 2 := by
    have h := norm_sub_norm_le u 1
    rw [norm_one] at h
    linarith
  have hinvNorm : ‖v⁻¹‖ ≤ 2 := by
    have h := norm_sub_norm_le v⁻¹ 1
    rw [norm_one] at h
    nlinarith
  rw [div_eq_mul_inv]
  calc
    ‖u * v⁻¹‖ ≤ ‖u‖ * ‖v⁻¹‖ := norm_mul_le _ _
    _ ≤ (3 / 2) * 2 := mul_le_mul huNorm hinvNorm (norm_nonneg _) (by norm_num)
    _ = 3 := by norm_num
theorem exists_norm_exp_affine_ray_le
    {q₀ : ℂ} {A B : ℂ → ℂ} (hA : ContinuousAt A q₀) (hB : ContinuousAt B q₀)
    (hRe : (A q₀).re < 0) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ q : ℂ, ‖q - q₀‖ ≤ ε → ∀ t : ℝ, 0 ≤ t →
        ‖Complex.exp (A q * (t : ℂ) + B q)‖ ≤ C * Real.exp (-κ * t) := by
  let κ := -(A q₀).re / 2
  let M := (B q₀).re + 1
  let C := Real.exp M
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hAre : ContinuousAt (fun q => (A q).re) q₀ :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.comp hA
  have hBre : ContinuousAt (fun q => (B q).re) q₀ :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.comp hB
  have hAnear : {q : ℂ | (A q).re < -κ} ∈ 𝓝 q₀ :=
    hAre (Iio_mem_nhds (show (A q₀).re < -κ by dsimp only [κ]; linarith))
  have hBnear : {q : ℂ | (B q).re < M} ∈ 𝓝 q₀ :=
    hBre (Iio_mem_nhds (show (B q₀).re < M from lt_add_one _))
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hAnear hBnear)
  refine ⟨ε, C, κ, hε, Real.exp_pos M, hκ, fun q hq t ht => ?_⟩
  have hq' := hsub (show q ∈ Metric.closedBall q₀ ε by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hq)
  have hAq : (A q).re < -κ := hq'.1
  have hBq : (B q).re < M := hq'.2
  rw [Complex.norm_exp]
  calc
    Real.exp (A q * (t : ℂ) + B q).re ≤ Real.exp (M - κ * t) := by
      apply Real.exp_le_exp.mpr
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [hAq.le, hBq.le]
    _ = C * Real.exp (-κ * t) := by
      rw [show M - κ * t = M + -κ * t by ring, Real.exp_add]
theorem exists_norm_exp_affine_vertical_le
    {q₀ : ℂ} {A B : ℂ → ℂ} (hA : ContinuousAt A q₀) (hB : ContinuousAt B q₀)
    (hIm : 0 < (A q₀).im) (x : ℝ) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ q : ℂ, ‖q - q₀‖ ≤ ε → ∀ t : ℝ, 0 ≤ t →
        ‖Complex.exp (A q * ((x : ℂ) + t * I) + B q)‖ ≤ C * Real.exp (-κ * t) := by
  obtain ⟨ε, C, κ, hε, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_ray_le
      (A := fun q => A q * I) (B := fun q => A q * (x : ℂ) + B q)
      (hA.mul continuousAt_const) ((hA.mul continuousAt_const).add hB)
      (by simpa [Complex.mul_I_re] using neg_lt_zero.mpr hIm)
  refine ⟨ε, C, κ, hε, hC, hκ, fun q hq t ht => ?_⟩
  have heq : (A q * I) * (t : ℂ) + (A q * (x : ℂ) + B q) =
      A q * ((x : ℂ) + t * I) + B q := by
    ring
  simpa only [heq] using hbound q hq t ht
theorem exists_norm_exp_affine_vertical_le_of_im_neg
    {q₀ : ℂ} {A B : ℂ → ℂ} (hA : ContinuousAt A q₀) (hB : ContinuousAt B q₀)
    (hIm : (A q₀).im < 0) (x : ℝ) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ q : ℂ, ‖q - q₀‖ ≤ ε → ∀ t : ℝ, t ≤ 0 →
        ‖Complex.exp (A q * ((x : ℂ) + t * I) + B q)‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨ε, C, κ, hε, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_ray_le
      (A := fun q => -(A q * I)) (B := fun q => A q * (x : ℂ) + B q)
      (hA.mul continuousAt_const).neg ((hA.mul continuousAt_const).add hB)
      (by simpa [Complex.mul_I_re] using hIm)
  refine ⟨ε, C, κ, hε, hC, hκ, fun q hq t ht => ?_⟩
  have hb := hbound q hq (-t) (neg_nonneg.mpr ht)
  have harg : -(A q * I) * ((-t : ℝ) : ℂ) + (A q * (x : ℂ) + B q) =
      A q * ((x : ℂ) + t * I) + B q := by
    push_cast
    ring
  have hexp : -κ * -t = κ * t := by ring
  rw [harg, hexp] at hb
  exact hb
lemma two_mul_mul_exp_neg_le_one (κ K y : ℝ) (hy : 2 * K ≤ κ * y) :
    2 * K * Real.exp (-κ * y) ≤ 1 := by
  calc
    2 * K * Real.exp (-κ * y) ≤ (κ * y) * Real.exp (-(κ * y)) := by
      rw [show -κ * y = -(κ * y) by ring]
      gcongr
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one (κ * y)
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
lemma norm_div_le_three_of_exponential_bounds
    {R : Type*} [NormedDivisionRing R] (u v : R) {C₁ κ₁ C₂ κ₂ s : ℝ}
    (hC₁ : 2 * C₁ ≤ κ₁ * s) (hC₂ : 2 * C₂ ≤ κ₂ * s)
    (hu : ‖u - 1‖ ≤ C₁ * Real.exp (-κ₁ * s))
    (hv : ‖v - 1‖ ≤ C₂ * Real.exp (-κ₂ * s)) :
    ‖u / v‖ ≤ 3 := by
  apply norm_div_le_three_of_norm_sub_one_le_half u v
  · exact hu.trans (by nlinarith [two_mul_mul_exp_neg_le_one κ₁ C₁ s hC₁])
  · exact hv.trans (by nlinarith [two_mul_mul_exp_neg_le_one κ₂ C₂ s hC₂])
theorem tendsto_one_sub_exp_mul_div (a b : ℂ) (hb : b ≠ 0) :
    Tendsto (fun w : ℂ => (1 - Complex.exp (a * w)) / (1 - Complex.exp (b * w)))
      (𝓝[≠] 0) (𝓝 (a / b)) := by
  have hder (c : ℂ) : HasDerivAt (fun w : ℂ => 1 - Complex.exp (c * w)) (-c) 0 := by
    convert ((Complex.hasDerivAt_exp (c * 0)).comp 0
      ((hasDerivAt_id (0 : ℂ)).const_mul c)).const_sub 1 using 1 <;> simp
  have hslope (c : ℂ) : Tendsto (fun w : ℂ => (1 - Complex.exp (c * w)) / w)
      (𝓝[≠] 0) (𝓝 (-c)) := by
    simpa [div_eq_mul_inv, mul_comm] using (hder c).tendsto_slope_zero
  have hlim := (hslope a).div (hslope b) (neg_ne_zero.mpr hb)
  have heq : (fun w : ℂ => (1 - Complex.exp (a * w)) / w /
      ((1 - Complex.exp (b * w)) / w)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun w : ℂ => (1 - Complex.exp (a * w)) / (1 - Complex.exp (b * w))) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwn : w ≠ 0 := by simpa using hw
    simp [div_eq_mul_inv, mul_inv_rev, hwn, mul_assoc, mul_left_comm, mul_comm]
  convert hlim.congr' heq using 1
  · ring_nf
lemma exp_neg_two_pi_le_half_exp_div (r t : ℝ) (hr : 1 < r)
    (ht : Real.log 2 / (2 * Real.pi * (r - 1) / r) ≤ t) :
    Real.exp (-2 * Real.pi * t) ≤ Real.exp (-2 * Real.pi * t / r) / 2 := by
  let δ := 2 * Real.pi * (r - 1) / r
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hδ : 0 < δ := div_pos (mul_pos (by positivity) (sub_pos.mpr hr)) hr0
  have hlog : Real.log 2 ≤ δ * t := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp ht
  have heq : -2 * Real.pi * t = -2 * Real.pi * t / r - δ * t := by
    dsimp [δ]
    field_simp
    ring_nf
  calc
    Real.exp (-2 * Real.pi * t) = Real.exp (-2 * Real.pi * t / r - δ * t) :=
      congrArg Real.exp heq
    _ ≤ Real.exp (-2 * Real.pi * t / r - Real.log 2) :=
      (Real.exp_le_exp).mpr (by linarith)
    _ = Real.exp (-2 * Real.pi * t / r) / 2 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
lemma exp_div_le_half_exp_neg_two_pi (r t : ℝ) (hr : 1 < r)
    (ht : t ≤ -(Real.log 2 / (2 * Real.pi * (r - 1) / r))) :
    Real.exp (-2 * Real.pi * t / r) ≤ Real.exp (-2 * Real.pi * t) / 2 := by
  let δ := 2 * Real.pi * (r - 1) / r
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hδ : 0 < δ := div_pos (mul_pos (by positivity) (sub_pos.mpr hr)) hr0
  have hbound : Real.log 2 / δ ≤ -t := by
    dsimp [δ] at ht ⊢
    linarith
  have hlog : Real.log 2 ≤ δ * (-t) := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hbound
  have heq : -2 * Real.pi * t / r = -2 * Real.pi * t - δ * (-t) := by
    dsimp [δ]
    field_simp
    ring_nf
  calc
    Real.exp (-2 * Real.pi * t / r) = Real.exp (-2 * Real.pi * t - δ * (-t)) :=
      congrArg Real.exp heq
    _ ≤ Real.exp (-2 * Real.pi * t - Real.log 2) :=
      (Real.exp_le_exp).mpr (by linarith)
    _ = Real.exp (-2 * Real.pi * t) / 2 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
lemma norm_one_sub_div_le_four_div_of_first_dominates (a b : ℂ) (ha : 0 < ‖a‖)
    (hb : ‖b‖ ≤ 1) (hba : ‖b‖ ≤ ‖a‖ / 2) :
    ‖(1 - b) / (a - b)‖ ≤ 4 / ‖a‖ := by
  have hden : ‖a‖ / 2 ≤ ‖a - b‖ := by
    have h := norm_sub_norm_le a b
    linarith
  have hden0 : 0 < ‖a - b‖ := lt_of_lt_of_le (by positivity) hden
  have hnum : ‖1 - b‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) b
    norm_num at h
    linarith
  rw [norm_div]
  apply (div_le_iff₀ hden0).mpr
  calc
    ‖1 - b‖ ≤ 2 := hnum
    _ = (4 / ‖a‖) * (‖a‖ / 2) := by field_simp; ring_nf
    _ ≤ (4 / ‖a‖) * ‖a - b‖ := by gcongr
lemma norm_one_sub_div_le_four_of_second_dominates (a b : ℂ) (hb : 1 ≤ ‖b‖)
    (hab : ‖a‖ ≤ ‖b‖ / 2) :
    ‖(1 - b) / (a - b)‖ ≤ 4 := by
  have hden : ‖b‖ / 2 ≤ ‖a - b‖ := by
    have h := norm_sub_norm_le b a
    rw [norm_sub_rev] at h
    linarith
  have hden0 : 0 < ‖a - b‖ := lt_of_lt_of_le (by positivity) hden
  have hnum : ‖1 - b‖ ≤ 2 * ‖b‖ := by
    have h := norm_sub_le (1 : ℂ) b
    simp only [norm_one] at h
    linarith
  rw [norm_div]
  apply (div_le_iff₀ hden0).mpr
  calc
    ‖1 - b‖ ≤ 2 * ‖b‖ := hnum
    _ = 4 * (‖b‖ / 2) := by ring_nf
    _ ≤ 4 * ‖a - b‖ := by gcongr
end SIC
end

section
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
private lemma qPochhammer_norm_exp_factor (z τ : ℂ) (j : ℕ) :
    ‖Complex.exp (2 * π * I * (z + j * τ))‖ =
      Real.exp (-2 * π * z.im) * Real.exp (-2 * π * τ.im) ^ j := by
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * I * (z + j * τ)).re =
      -2 * π * z.im + (j : ℝ) * (-2 * π * τ.im) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_im]
    ring
  rw [hre, Real.exp_add, Real.exp_nat_mul]
private lemma qPochhammer_tsum_norm_eq_bound (z τ : ℂ) (hτ : 0 < τ.im) :
    (∑' j : ℕ, ‖Complex.exp (2 * π * I * (z + j * τ))‖) =
      Real.exp (-2 * π * z.im) / (1 - Real.exp (-2 * π * τ.im)) := by
  have hr : Real.exp (-2 * π * τ.im) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  simp_rw [qPochhammer_norm_exp_factor]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hr]
  ring
theorem norm_qPochhammer_sub_one_le (z τ : ℂ) (hτ : 0 < τ.im) :
    ‖qPochhammer z τ - 1‖ ≤
      Real.exp (Real.exp (-2 * π * z.im) / (1 - Real.exp (-2 * π * τ.im))) - 1 := by
  have hprod := (qPochhammer_multipliable z τ hτ).tendsto_prod_tprod_nat
  have hsum := (qPochhammer_summable_norm z τ hτ).tendsto_sum_tsum_nat
  have hfinite (n : ℕ) :
      ‖(∏ j ∈ Finset.range n, (1 - Complex.exp (2 * π * I * (z + j * τ)))) - 1‖ ≤
        Real.exp (∑ j ∈ Finset.range n,
          ‖Complex.exp (2 * π * I * (z + j * τ))‖) - 1 := by
    simpa only [sub_eq_add_neg, norm_neg] using
      (Finset.range n).norm_prod_one_add_sub_one_le
        (fun j : ℕ => -Complex.exp (2 * π * I * (z + j * τ)))
  have hle := le_of_tendsto_of_tendsto (hprod.sub tendsto_const_nhds).norm
    ((Real.continuous_exp.tendsto _).comp hsum |>.sub tendsto_const_nhds)
    (Filter.Eventually.of_forall hfinite)
  simpa only [qPochhammer, qPochhammer_tsum_norm_eq_bound z τ hτ] using hle
theorem norm_qPochhammer_sub_one_le_of_le_im (z τ : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hτ : δ ≤ τ.im) :
    ‖qPochhammer z τ - 1‖ ≤
      Real.exp (Real.exp (-2 * π * z.im) / (1 - Real.exp (-2 * π * δ))) - 1 := by
  have hden : 0 < 1 - Real.exp (-2 * π * δ) := by
    have := Real.exp_lt_one_iff.mpr (show -2 * π * δ < 0 by
      nlinarith [Real.pi_pos])
    linarith
  have hden_le : 1 - Real.exp (-2 * π * δ) ≤
      1 - Real.exp (-2 * π * τ.im) := by
    have := Real.exp_le_exp.mpr (show -2 * π * τ.im ≤ -2 * π * δ by
      nlinarith [Real.pi_pos])
    linarith
  calc
    ‖qPochhammer z τ - 1‖ ≤
        Real.exp (Real.exp (-2 * π * z.im) /
          (1 - Real.exp (-2 * π * τ.im))) - 1 :=
      norm_qPochhammer_sub_one_le z τ (lt_of_lt_of_le hδ hτ)
    _ ≤ Real.exp (Real.exp (-2 * π * z.im) /
          (1 - Real.exp (-2 * π * δ))) - 1 := by
      gcongr
theorem tendsto_qPochhammer_of_im_tendsto_atTop {α : Type*} {l : Filter α}
    (z τ : α → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hτ : ∀ᶠ a in l, δ ≤ (τ a).im)
    (hz : Tendsto (fun a => (z a).im) l atTop) :
    Tendsto (fun a => qPochhammer (z a) (τ a)) l (𝓝 1) := by
  have hbot : Tendsto (fun a => -2 * π * (z a).im) l atBot :=
    hz.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
  have hexp : Tendsto (fun a => Real.exp (-2 * π * (z a).im)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  have hmajor : Tendsto
      (fun a => Real.exp (Real.exp (-2 * π * (z a).im) /
        (1 - Real.exp (-2 * π * δ))) - 1) l (𝓝 0) := by
    have hdiv : Tendsto
        (fun a => Real.exp (-2 * π * (z a).im) /
          (1 - Real.exp (-2 * π * δ))) l (𝓝 0) := by
      simpa using hexp.div_const (1 - Real.exp (-2 * π * δ))
    simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hnorm : Tendsto (fun a => ‖qPochhammer (z a) (τ a) - 1‖) l (𝓝 0) :=
    Filter.Tendsto.squeeze' tendsto_const_nhds hmajor
      (Filter.Eventually.of_forall fun a => norm_nonneg _)
      (hτ.mono fun a ha => norm_qPochhammer_sub_one_le_of_le_im (z a) (τ a) δ hδ ha)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
theorem exists_norm_qPochhammer_sub_one_le (τ : ℂ) (hτ : 0 < τ.im) (η : ℝ) (hη : 0 < η) :
    ∃ X : ℝ, ∀ x : ℂ, X ≤ x.im → ‖qPochhammer x τ - 1‖ ≤ η := by
  have hlim : Tendsto (fun x : ℂ => qPochhammer x τ)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) :=
    tendsto_qPochhammer_of_im_tendsto_atTop id (fun _ => τ) τ.im hτ
      (Filter.Eventually.of_forall fun _ => le_rfl) Filter.tendsto_comap
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hnear := hnorm.eventually (eventually_lt_nhds hη)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hnear)
  exact ⟨X, fun x hx => (hX x.im hx x rfl).le⟩
theorem exists_intCast_sub_re_mem_Icc (v : ℂ) :
    ∃ k : ℤ, 0 ≤ (v - k).re ∧ (v - k).re ≤ 1 ∧ (v - k).im = v.im := by
  refine ⟨⌊v.re⌋, ?_, ?_, ?_⟩
  · simp [Complex.sub_re]
  · rw [Complex.sub_re, Complex.intCast_re]
    have h := Int.lt_floor_add_one v.re
    linarith
  · simp
private lemma exists_pos_le_norm_qPochhammer_on_strip (τ : ℂ) (hτ : 0 < τ.im)
    (η B : ℝ) (hη : 0 < η) (hB : η ≤ B) :
    ∃ c > 0, ∀ v : ℂ, η ≤ v.im → v.im ≤ B → c ≤ ‖qPochhammer v τ‖ := by
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc η B
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKne : K.Nonempty := by
    refine ⟨⟨0, η⟩, ?_⟩
    change (0 : ℝ) ∈ Set.Icc 0 1 ∧ η ∈ Set.Icc η B
    exact ⟨by simp, ⟨le_rfl, hB⟩⟩
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne
    (qPochhammer_continuous τ hτ).norm.continuousOn
  have hwne : qPochhammer w τ ≠ 0 := by
    intro hz
    have him := im_nonpos_of_qPochhammer_eq_zero hτ hz
    have hηw : η ≤ w.im := hw.2.1
    linarith
  refine ⟨‖qPochhammer w τ‖, norm_pos_iff.mpr hwne, ?_⟩
  intro v hηv hBv
  obtain ⟨k, hre0, hre1, him⟩ := exists_intCast_sub_re_mem_Icc v
  have hϖ : qPochhammer (v - k) τ = qPochhammer v τ := by
    simpa [sub_eq_add_neg] using qPochhammer_add_intCast v τ (-k)
  have hmem : v - (k : ℂ) ∈ K := by
    change (v - (k : ℂ)).re ∈ Set.Icc (0 : ℝ) 1 ∧
      (v - (k : ℂ)).im ∈ Set.Icc η B
    exact ⟨⟨hre0, hre1⟩, by rw [him]; exact ⟨hηv, hBv⟩⟩
  rw [← hϖ]
  exact hmin hmem
theorem exists_pos_le_norm_qPochhammer_of_le_im (τ : ℂ) (hτ : 0 < τ.im) (η : ℝ) (hη : 0 < η) :
    ∃ c > 0, ∀ v : ℂ, η ≤ v.im → c ≤ ‖qPochhammer v τ‖ := by
  obtain ⟨X, hX⟩ := exists_norm_qPochhammer_sub_one_le τ hτ (1 / 2) (by norm_num)
  obtain ⟨c, hc, hstrip⟩ :=
    exists_pos_le_norm_qPochhammer_on_strip τ hτ η (max η X) hη (le_max_left _ _)
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), ?_⟩
  intro v hηv
  by_cases hv : X ≤ v.im
  · have herror := hX v hv
    have hone : (1 : ℝ) ≤ ‖qPochhammer v τ‖ + ‖qPochhammer v τ - 1‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖qPochhammer v τ - (qPochhammer v τ - 1)‖ := by
          congr 1
          abel
        _ ≤ _ := norm_sub_le _ _
    exact le_trans (min_le_right _ _) (by linarith)
  · have hvB : v.im ≤ max η X := le_max_of_le_right (le_of_lt (lt_of_not_ge hv))
    exact le_trans (min_le_left _ _) (hstrip v hηv hvB)
private lemma qPochhammer_norm_exp_le_of_le_im (w : ℂ) (η : ℝ) (hw : η ≤ w.im) :
    ‖Complex.exp (2 * π * I * w)‖ ≤ Real.exp (-2 * π * η) := by
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * I * w).re = -2 * π * w.im := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
private lemma qPochhammer_norm_inv_one_sub_sub_one_le (e : ℂ) (δ : ℝ)
    (hδ : ‖e‖ ≤ δ) (hδlt : δ < 1) :
    ‖(1 - e)⁻¹ - 1‖ ≤ δ / (1 - δ) := by
  have hden : 1 - δ ≤ ‖(1 : ℂ) - e‖ := by
    have h := norm_sub_norm_le (1 : ℂ) e
    simp only [norm_one] at h
    linarith
  have hpos : 0 < 1 - δ := by linarith
  have hne : (1 : ℂ) - e ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : (1 - e)⁻¹ - 1 = e / (1 - e) := by
    field_simp
    ring
  rw [hid, norm_div]
  calc
    ‖e‖ / ‖(1 : ℂ) - e‖ ≤ δ / ‖(1 : ℂ) - e‖ := by gcongr
    _ ≤ δ / (1 - δ) :=
      div_le_div_of_nonneg_left (le_trans (norm_nonneg _) hδ) hpos hden
private lemma qPochhammer_norm_prod_one_add_sub_one_le_of_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ B) :
    ‖∏ j ∈ s, (1 + f j) - 1‖ ≤ Real.exp (s.card * B) - 1 := by
  calc
    _ ≤ Real.exp (∑ j ∈ s, ‖f j‖) - 1 := s.norm_prod_one_add_sub_one_le f
    _ ≤ Real.exp (∑ _j ∈ s, B) - 1 := by
      gcongr with j hj
      exact hf j hj
    _ = Real.exp (s.card * B) - 1 := by simp
private lemma norm_qPochhammerFin_sub_one_le_of_nonneg (n : ℤ) (z τ : ℂ) (η : ℝ)
    (hη : 0 < η) (hn : 0 ≤ n)
    (hphase : ∀ j ∈ Set.Ico (min n 0) (max n 0), η ≤ (z + (j : ℂ) * τ).im) :
    ‖qPochhammerFin n z τ - 1‖ ≤
      Real.exp (|(n : ℝ)| * (Real.exp (-2 * π * η) /
        (1 - Real.exp (-2 * π * η)))) - 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  let δ := Real.exp (-2 * π * η)
  have hδlt : δ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hδle : δ ≤ δ / (1 - δ) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - δ)).2
    nlinarith [Real.exp_pos (-2 * π * η), sq_nonneg δ]
  have hfactor (j : ℕ) (hj : j ∈ Finset.range k) :
      ‖-Complex.exp (2 * π * I * (z + j * τ))‖ ≤ δ / (1 - δ) := by
    have hidx : (j : ℤ) ∈ Set.Ico (min (k : ℤ) 0) (max (k : ℤ) 0) := by
      refine Set.mem_Ico.mpr ⟨(min_le_right _ _).trans (Int.natCast_nonneg _), ?_⟩
      exact lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.mp hj) (le_max_left _ _)
    have hjphase : η ≤ (z + (j : ℂ) * τ).im := by
      simpa only [Int.cast_natCast] using hphase (j : ℤ) hidx
    simpa only [norm_neg] using
      (qPochhammer_norm_exp_le_of_le_im _ η hjphase).trans hδle
  rw [qPochhammerFin_natCast]
  have hfin := qPochhammer_norm_prod_one_add_sub_one_le_of_bound
    (Finset.range k) (fun j : ℕ => -Complex.exp (2 * π * I * (z + j * τ)))
    (δ / (1 - δ)) hfactor
  simpa [δ, sub_eq_add_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k)] using hfin
private lemma qPochhammerFin_inverse_factor_bound (n : ℤ) (k : ℕ) (z τ : ℂ) (η : ℝ)
    (hk : (k : ℤ) = -n) (hη : 0 < η)
    (hphase : ∀ j ∈ Set.Ico (min n 0) (max n 0), η ≤ (z + (j : ℂ) * τ).im)
    (j : ℕ) (hj : j ∈ Finset.range k) :
    ‖(1 - Complex.exp (2 * π * I *
      (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ - 1‖ ≤
      Real.exp (-2 * π * η) / (1 - Real.exp (-2 * π * η)) := by
  have hjk : (j : ℤ) < -n := by
    rw [← hk]
    exact_mod_cast Finset.mem_range.mp hj
  have hidx : n + (j : ℤ) ∈ Set.Ico (min n 0) (max n 0) := by
    refine Set.mem_Ico.mpr ⟨(min_le_left _ _).trans (by omega), ?_⟩
    exact lt_of_lt_of_le (by omega : n + (j : ℤ) < 0) (le_max_right _ _)
  have hjphase : η ≤ (z + (n + (j : ℤ) : ℂ) * τ).im := by
    simpa only [Int.cast_add, Int.cast_natCast] using hphase (n + (j : ℤ)) hidx
  exact qPochhammer_norm_inv_one_sub_sub_one_le _ _
    (qPochhammer_norm_exp_le_of_le_im _ η hjphase)
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
private lemma norm_qPochhammerFin_sub_one_le_of_neg (n : ℤ) (z τ : ℂ) (η : ℝ)
    (hη : 0 < η) (hn : n < 0)
    (hphase : ∀ j ∈ Set.Ico (min n 0) (max n 0), η ≤ (z + (j : ℂ) * τ).im) :
    ‖qPochhammerFin n z τ - 1‖ ≤
      Real.exp (|(n : ℝ)| * (Real.exp (-2 * π * η) /
        (1 - Real.exp (-2 * π * η)))) - 1 := by
  let δ := Real.exp (-2 * π * η)
  let k := (-n).toNat
  have hk : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega : 0 ≤ -n)
  have hfactor (j : ℕ) (hj : j ∈ Finset.range k) :
      ‖(1 - Complex.exp (2 * π * I *
        (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ - 1‖ ≤ δ / (1 - δ) := by
    exact qPochhammerFin_inverse_factor_bound n k z τ η hk hη hphase j hj
  have hfin := qPochhammer_norm_prod_one_add_sub_one_le_of_bound
    (Finset.range k)
    (fun j : ℕ => (1 - Complex.exp (2 * π * I *
      (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ - 1) (δ / (1 - δ)) hfactor
  have hcancel (j : ℕ) : (1 : ℂ) +
      ((1 - Complex.exp (2 * π * I * (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ - 1) =
      (1 - Complex.exp (2 * π * I * (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ := by ring
  simp_rw [hcancel] at hfin
  have hprod : qPochhammerFin n z τ =
      ∏ j ∈ Finset.range k, (1 - Complex.exp (2 * π * I *
        (z + (n + (j : ℤ) : ℂ) * τ)))⁻¹ := by
    rw [qPochhammerFin, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
    exact (Finset.prod_inv_distrib _).symm
  have hkre : (k : ℝ) = |(n : ℝ)| := by
    exact_mod_cast (show (k : ℤ) = |n| by simpa only [abs_of_neg hn] using hk)
  rw [hprod]
  simpa only [Finset.card_range, hkre] using hfin
theorem norm_qPochhammerFin_sub_one_le_of_le_im (n : ℤ) (z τ : ℂ) (η : ℝ)
    (hη : 0 < η)
    (hphase : ∀ j ∈ Set.Ico (min n 0) (max n 0), η ≤ (z + (j : ℂ) * τ).im) :
    ‖qPochhammerFin n z τ - 1‖ ≤
      Real.exp (|(n : ℝ)| * (Real.exp (-2 * π * η) /
        (1 - Real.exp (-2 * π * η)))) - 1 := by
  by_cases hn : 0 ≤ n
  · exact norm_qPochhammerFin_sub_one_le_of_nonneg n z τ η hη hn hphase
  · exact norm_qPochhammerFin_sub_one_le_of_neg n z τ η hη (lt_of_not_ge hn) hphase
private lemma linear_mul_exp_neg_le (A B κ y : ℝ) (hκ : 0 < κ) (hy : 0 ≤ y) :
    (|A| * y + |B|) * Real.exp (-κ * y) ≤ |A| / κ + |B| := by
  have hexp_le_one : Real.exp (-κ * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hκ.le hy])
  have hyexp : y * Real.exp (-κ * y) ≤ 1 / κ := by
    calc
      y * Real.exp (-κ * y) = κ⁻¹ * ((κ * y) * Real.exp (-(κ * y))) := by
        field_simp
      _ ≤ κ⁻¹ * 1 := by
        gcongr
        exact (Real.mul_exp_neg_le_exp_neg_one (κ * y)).trans
          (Real.exp_le_one_iff.mpr (by norm_num))
      _ = 1 / κ := by simp [div_eq_mul_inv]
  calc
    (|A| * y + |B|) * Real.exp (-κ * y) =
        |A| * (y * Real.exp (-κ * y)) + |B| * Real.exp (-κ * y) := by ring
    _ ≤ |A| * (1 / κ) + |B| * 1 := by gcongr
    _ = |A| / κ + |B| := by ring
private lemma intCast_abs_mul_exp_neg_le_of_linear (A B κ y : ℝ) (n : ℤ)
    (hκ : 0 < κ) (hy : 0 ≤ y) (hn : |(n : ℝ)| ≤ A * y + B) :
    |(n : ℝ)| * Real.exp (-κ * y) ≤ 1 + |A| / κ + |B| := by
  have hn' : |(n : ℝ)| ≤ |A| * y + |B| :=
    hn.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self A) hy) (le_abs_self B))
  calc
    _ ≤ (|A| * y + |B|) * Real.exp (-κ * y) := by gcongr
    _ ≤ |A| / κ + |B| := linear_mul_exp_neg_le A B κ y hκ hy
    _ ≤ 1 + |A| / κ + |B| := by linarith
private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have habs := Real.abs_exp_sub_one_le (show |u| ≤ 1 by simpa [abs_of_nonneg hu0])
  simpa [abs_of_nonneg hu0,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0))] using habs
private lemma qPochhammerFin_exponent_bounds (m κ K y : ℝ)
    (hm : 0 ≤ m) (hK : 1 ≤ K) (hy : 2 * K ≤ κ * y)
    (hmK : m * Real.exp (-κ * y) ≤ K) :
    let u := m * (Real.exp (-2 * κ * y) / (1 - Real.exp (-2 * κ * y)))
    0 ≤ u ∧ u ≤ 1 ∧ u ≤ 2 * K * Real.exp (-κ * y) := by
  let e := Real.exp (-κ * y)
  let δ := Real.exp (-2 * κ * y)
  have hKe : 2 * K * e ≤ 1 := by simpa [e] using two_mul_mul_exp_neg_le_one κ K y hy
  have hehalf : e ≤ 1 / 2 := by nlinarith [Real.exp_pos (-κ * y)]
  have hδeq : δ = e ^ 2 := by
    dsimp [δ, e]
    rw [show -2 * κ * y = (-κ * y) + (-κ * y) by ring, Real.exp_add]
    ring
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδeq]
    nlinarith [Real.exp_pos (-κ * y), sq_nonneg (e - 1 / 2)]
  have hden : 1 / 2 ≤ 1 - δ := by linarith
  have hratio : δ / (1 - δ) ≤ 2 * δ := by
    calc
      δ / (1 - δ) ≤ δ / (1 / 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden
      _ = 2 * δ := by ring
  have hu : m * (δ / (1 - δ)) ≤ 2 * K * e := by
    calc
      m * (δ / (1 - δ)) ≤ m * (2 * δ) := by gcongr
      _ = 2 * (m * e) * e := by rw [hδeq]; ring
      _ ≤ 2 * K * e := by gcongr
  refine ⟨by positivity, hu.trans hKe, ?_⟩
  simpa [δ, e] using hu
theorem exists_norm_qPochhammerFin_sub_one_le
    (A B c : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∃ R > 0, ∀ (y : ℝ) (n : ℤ) (z τ : ℂ),
      R ≤ y → |(n : ℝ)| ≤ A * y + B →
      (∀ j ∈ Set.Ico (min n 0) (max n 0), c * y ≤ (z + (j : ℂ) * τ).im) →
      ‖qPochhammerFin n z τ - 1‖ ≤ C * Real.exp (-(Real.pi * c) * y) := by
  let κ := Real.pi * c
  have hκ : 0 < κ := mul_pos Real.pi_pos hc
  let K := 1 + |A| / κ + |B|
  have hK : 1 ≤ K := by
    dsimp [K]
    have hA : 0 ≤ |A| / κ := div_nonneg (abs_nonneg A) hκ.le
    linarith [abs_nonneg B]
  refine ⟨4 * K, by positivity, 2 * K / κ, by positivity, ?_⟩
  intro y n z τ hy hn hphase
  have hypos : 0 < y := lt_of_lt_of_le (by positivity : 0 < 2 * K / κ) hy
  have hκy : 2 * K ≤ κ * y := by
    have := (div_le_iff₀ hκ).mp hy
    nlinarith
  have hmK : |(n : ℝ)| * Real.exp (-κ * y) ≤ K := by
    simpa [K] using intCast_abs_mul_exp_neg_le_of_linear A B κ y n hκ hypos.le hn
  obtain ⟨hu0, hu1, hu⟩ := qPochhammerFin_exponent_bounds
    |(n : ℝ)| κ K y (abs_nonneg _) hK hκy hmK
  have hbase := norm_qPochhammerFin_sub_one_le_of_le_im n z τ (c * y)
    (mul_pos hc hypos) hphase
  calc
    ‖qPochhammerFin n z τ - 1‖ ≤ Real.exp
        (|(n : ℝ)| * (Real.exp (-2 * κ * y) / (1 - Real.exp (-2 * κ * y)))) - 1 := by
      simpa [κ, mul_assoc] using hbase
    _ ≤ 2 * (|(n : ℝ)| * (Real.exp (-2 * κ * y) /
        (1 - Real.exp (-2 * κ * y)))) := exp_sub_one_le_two_mul hu0 hu1
    _ ≤ 4 * K * Real.exp (-κ * y) := by linarith
    _ = (4 * K) * Real.exp (-(Real.pi * c) * y) := by rfl
theorem exists_norm_qPochhammerFin_inv_sub_one_le
    (A B c : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∃ R > 0, ∀ (y : ℝ) (n : ℤ) (z τ : ℂ),
      R ≤ y → |(n : ℝ)| ≤ A * y + B →
      (∀ j ∈ Set.Ico (min n 0) (max n 0), c * y ≤ (z + (j : ℂ) * τ).im) →
      qPochhammerFin n z τ ≠ 0 ∧
        ‖(qPochhammerFin n z τ)⁻¹ - 1‖ ≤
          2 * C * Real.exp (-(Real.pi * c) * y) := by
  obtain ⟨C, hC, R, hR, hbound⟩ :=
    exists_norm_qPochhammerFin_sub_one_le A B c hc
  let κ := Real.pi * c
  have hκ : 0 < κ := mul_pos Real.pi_pos hc
  let R' := max R (2 * C / κ)
  refine ⟨C, hC, R', lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro y n z τ hy hn hphase
  have hRy : R ≤ y := (le_max_left R (2 * C / κ)).trans hy
  have hκy : 2 * C ≤ κ * y := by
    have hCy : 2 * C / κ ≤ y := (le_max_right R (2 * C / κ)).trans hy
    have := (div_le_iff₀ hκ).mp hCy
    nlinarith
  have hCe : C * Real.exp (-κ * y) ≤ 1 / 2 := by
    nlinarith [two_mul_mul_exp_neg_le_one κ C y hκy]
  have hnear := hbound y n z τ hRy hn hphase
  obtain ⟨hne, hinv⟩ := norm_inv_sub_one_le_two_mul_norm_sub_one
    (qPochhammerFin n z τ) (hnear.trans (by simpa [κ] using hCe))
  refine ⟨hne, hinv.trans ?_⟩
  calc
    2 * ‖qPochhammerFin n z τ - 1‖ ≤
        2 * (C * Real.exp (-(Real.pi * c) * y)) := by gcongr
    _ = 2 * C * Real.exp (-(Real.pi * c) * y) := by ring
theorem tendsto_qPochhammerFin_of_im_tendsto_atTop {α : Type*} {l : Filter α}
    (n : α → ℤ) (z τ : α → ℂ) (η : α → ℝ)
    (hη : Tendsto η l atTop)
    (hphase : ∀ᶠ a in l, ∀ j ∈ Set.Ico (min (n a) 0) (max (n a) 0),
      η a ≤ (z a + (j : ℂ) * τ a).im)
    (hcount : Tendsto (fun a => |(n a : ℝ)| * Real.exp (-2 * π * η a)) l (𝓝 0)) :
    Tendsto (fun a => qPochhammerFin (n a) (z a) (τ a)) l (𝓝 1) := by
  have hbot : Tendsto (fun a => -2 * π * η a) l atBot :=
    hη.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
  have hexp : Tendsto (fun a => Real.exp (-2 * π * η a)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  have hden : Tendsto (fun a => 1 - Real.exp (-2 * π * η a)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hratio : Tendsto (fun a => |(n a : ℝ)| * Real.exp (-2 * π * η a) /
      (1 - Real.exp (-2 * π * η a))) l (𝓝 0) := by
    convert hcount.div hden (by norm_num : (1 : ℝ) ≠ 0) using 1; simp
  have hmajor : Tendsto (fun a =>
      Real.exp (|(n a : ℝ)| * (Real.exp (-2 * π * η a) /
        (1 - Real.exp (-2 * π * η a)))) - 1) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.exp_zero, sub_self, mul_div_assoc] using
      ((Real.continuous_exp.tendsto 0).comp hratio).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  have hnorm : Tendsto (fun a => ‖qPochhammerFin (n a) (z a) (τ a) - 1‖) l (𝓝 0) :=
    Filter.Tendsto.squeeze' tendsto_const_nhds hmajor
      (Filter.Eventually.of_forall fun a => norm_nonneg _)
      ((hη.eventually_gt_atTop 0).and hphase |>.mono fun a ha =>
        norm_qPochhammerFin_sub_one_le_of_le_im (n a) (z a) (τ a) (η a) ha.1 ha.2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
end SIC
end
end

section
noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace SIC
theorem faddeevS_eq_exp_hyperbolicGammaLog (z : ℂ) (τ : ℝ) (hτ : 0 < τ) (hz : -1 < z.re)
    (hzτ : z.re < τ) :
    faddeevS z τ = Complex.exp (I * (hyperbolicGammaLog τ 1 (-I * (z + (1 - τ) / 2)) +
      Real.pi * (-I * (z + (1 - τ) / 2)) ^ 2 / (2 * τ) +
        Real.pi / 24 * ((τ : ℂ) + (τ : ℂ)⁻¹))) := by
  have hlow : 0 < (z + 1).re := by simp; linarith
  have hupper : (z + 1).re < τ + 1 := by simp; linarith
  have hw : -I * (z + 1 - ((τ : ℂ) + 1) / 2) =
      -I * (z + (1 - τ) / 2) := by ring
  rw [faddeevS, shintaniDoubleSineGamma_eq_exp_hyperbolicGammaLog
    (z + 1) τ hτ hlow hupper, hw, ← Complex.exp_add]
  congr 1
  unfold faddeevSExpArg
  have hτne : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  field_simp
  rw [hI]
  ring
private lemma faddeevS_closed_substrip (τ b₁ b₂ : ℝ)
    (hb₁ : -1 < b₁) (hb₂ : b₂ < τ) (horder : b₁ ≤ b₂) :
    let d := (1 - τ) / 2
    let c := max |b₁ + d| |b₂ + d|
    c < (τ + 1) / 2 ∧
      ∀ z : ℂ, z.re ∈ Icc b₁ b₂ → |(-I * (z + d)).im| ≤ c := by
  dsimp
  let d : ℝ := (1 - τ) / 2
  let c : ℝ := max |b₁ + d| |b₂ + d|
  have hclt : c < (τ + 1) / 2 := by
    dsimp [c, d]
    rw [max_lt_iff]
    constructor <;> apply abs_lt.mpr <;> constructor <;> nlinarith
  refine ⟨hclt, ?_⟩
  intro z hz
  have him : (-I * (z + d)).im = -(z.re + d) := by simp [Complex.mul_im]
  rw [him, abs_neg]
  apply abs_le.mpr
  constructor
  · have hc₁ : -c ≤ b₁ + d :=
      (abs_le.mp (le_max_left |b₁ + d| |b₂ + d|)).1
    linarith [hz.1]
  · have hc₂ : b₂ + d ≤ c :=
      (abs_le.mp (le_max_right |b₁ + d| |b₂ + d|)).2
    linarith [hz.2]
private lemma tendsto_hyperbolicGamma_remainder_of_strip {α : Type*} {l : Filter α}
    (w : α → ℂ) (τ c : ℝ) (hτ : 0 < τ) (hc : c < (τ + 1) / 2)
    (hre : Tendsto (fun a => (w a).re) l atTop)
    (him : ∀ᶠ a in l, |(w a).im| ≤ c) :
    Tendsto (fun a => hyperbolicGammaLog τ 1 (w a) +
      Real.pi * (w a) ^ 2 / (2 * τ) +
        Real.pi / 24 * ((τ : ℂ) + (τ : ℂ)⁻¹)) l (𝓝 0) := by
  have hmax : 0 < max τ 1 := lt_of_lt_of_le hτ (le_max_left _ _)
  let ε : ℝ := Real.pi / max τ 1
  have hε : 0 < ε := div_pos Real.pi_pos hmax
  obtain ⟨C, hC⟩ := norm_hyperbolicGammaLog_add_le hτ (by norm_num : (0 : ℝ) < 1)
    hε hc
  have hrate : ε - 2 * Real.pi / max τ 1 < 0 := by
    have heq : ε - 2 * Real.pi / max τ 1 = -ε := by dsimp [ε]; ring
    rw [heq]
    linarith
  have hmajor : Tendsto (fun a => C * Real.exp
      ((ε - 2 * Real.pi / max τ 1) * (w a).re)) l (𝓝 0) := by
    have hbot : Tendsto (fun a => (ε - 2 * Real.pi / max τ 1) * (w a).re)
        l atBot := hre.const_mul_atTop_of_neg hrate
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Filter.Tendsto.squeeze' tendsto_const_nhds hmajor
  · exact Filter.Eventually.of_forall fun a => norm_nonneg _
  · filter_upwards [hre.eventually (eventually_ge_atTop 0), him] with a ha hb
    simpa [ε, div_eq_mul_inv, mul_assoc] using hC (w a) ha hb
set_option maxHeartbeats 650000 in
theorem tendsto_faddeevS_of_re_mem_Icc {α : Type*} {l : Filter α} (z : α → ℂ) (τ : ℝ)
    (hτ : 0 < τ) {b₁ b₂ : ℝ} (hb₁ : -1 < b₁) (hb₂ : b₂ < τ)
    (hz : Tendsto (fun a => (z a).im) l atTop)
    (hre : ∀ᶠ a in l, (z a).re ∈ Icc b₁ b₂) :
    Tendsto (fun a => faddeevS (z a) τ) l (𝓝 1) := by
  by_cases horder : b₁ ≤ b₂
  swap
  · have hfalse : ∀ᶠ a in l, False := hre.mono fun _ ha =>
      horder (ha.1.trans ha.2)
    rw [(Filter.eventually_false_iff_eq_bot.mp hfalse)]
    exact Filter.tendsto_bot
  let d : ℝ := (1 - τ) / 2
  let c : ℝ := max |b₁ + d| |b₂ + d|
  obtain ⟨hclt, hgeom⟩ := faddeevS_closed_substrip τ b₁ b₂ hb₁ hb₂ horder
  let w : α → ℂ := fun a => -I * (z a + d)
  let R : α → ℂ := fun a => hyperbolicGammaLog τ 1 (w a) +
    Real.pi * (w a) ^ 2 / (2 * τ) + Real.pi / 24 * ((τ : ℂ) + (τ : ℂ)⁻¹)
  have hwre (a : α) : (w a).re = (z a).im := by simp [w, Complex.mul_re]
  have hR : Tendsto R l (𝓝 0) :=
    tendsto_hyperbolicGamma_remainder_of_strip w τ c hτ hclt
      (by simpa only [hwre] using hz) (hre.mono fun a ha => hgeom (z a) ha)
  have hPhi : ∀ᶠ a in l, faddeevS (z a) τ = Complex.exp (I * R a) :=
    hre.mono fun a ha => by
      rw [faddeevS_eq_exp_hyperbolicGammaLog (z a) τ hτ
        (lt_of_lt_of_le hb₁ ha.1) (lt_of_le_of_lt ha.2 hb₂)]
      simp only [R, w, d, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_ofNat]
  have hlimit : Tendsto (fun a => Complex.exp (I * R a)) l (𝓝 1) := by
    have hmul : Tendsto (fun a => I * R a) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hR
    simpa [Function.comp_def] using
      (Complex.continuous_exp.tendsto 0).comp hmul
  exact hlimit.congr' (Filter.EventuallyEq.symm hPhi)
private lemma tendsto_linear_mul_exp_neg {α : Type*} {l : Filter α} (y : α → ℝ)
    (hy : Tendsto y l atTop) (κ : ℝ) (hκ : 0 < κ) (A B : ℝ) :
    Tendsto (fun a => (A * y a + B) * Real.exp (-κ * y a)) l (𝓝 0) := by
  have hyκ : Tendsto (fun a => κ * y a) l atTop := hy.const_mul_atTop hκ
  have hlinear : Tendsto (fun a => (κ * y a) * Real.exp (-(κ * y a))) l (𝓝 0) := by
    simpa only [pow_one, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hyκ
  have hconst : Tendsto (fun a => Real.exp (-(κ * y a))) l (𝓝 0) := by
    simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hyκ
  have hsum := (hlinear.const_mul (A / κ)).add (hconst.const_mul B)
  convert hsum using 1
  · funext a
    field_simp
  · simp
private lemma tendsto_qPochhammerFin_shift {α : Type*} {l : Filter α}
    (n : α → ℤ) (x : α → ℂ) (y : α → ℝ) (τ K C : ℝ) (hτ : 0 < τ)
    (hy : Tendsto y l atTop) (hxim : ∀ a, (x a).im = y a / τ)
    (hn : ∀ᶠ a in l, |(n a : ℝ)| ≤ K * y a + C) :
    Tendsto (fun a => qPochhammerFin (n a) (x a) (τ⁻¹ : ℝ)) l (𝓝 1) := by
  let η : α → ℝ := fun a => y a / τ
  have hη : Tendsto η l atTop := by
    simpa [η, div_eq_mul_inv, mul_comm] using hy.const_mul_atTop (inv_pos.mpr hτ)
  have hphase : ∀ᶠ a in l, ∀ j ∈ Set.Ico (min (n a) 0) (max (n a) 0),
      η a ≤ (x a + (j : ℂ) * ((τ⁻¹ : ℝ) : ℂ)).im := by
    exact Filter.Eventually.of_forall fun a j _ => by
      simp [η, Complex.mul_im, hxim a]
  have hκ : 0 < 2 * Real.pi / τ :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  have hlinear := tendsto_linear_mul_exp_neg y hy (2 * Real.pi / τ) hκ K C
  have hmajor : Tendsto (fun a => (K * y a + C) * Real.exp (-2 * Real.pi * η a))
      l (𝓝 0) := by
    convert hlinear using 1
    funext a
    simp only [η]
    congr 1
    ring_nf
  have hcount : Tendsto (fun a => |(n a : ℝ)| * Real.exp (-2 * Real.pi * η a))
      l (𝓝 0) := by
    apply Filter.Tendsto.squeeze' tendsto_const_nhds hmajor
    · exact Filter.Eventually.of_forall fun a => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
    · exact hn.mono fun a ha => mul_le_mul_of_nonneg_right ha (Real.exp_nonneg _)
  exact tendsto_qPochhammerFin_of_im_tendsto_atTop n x
    (fun _ => ((τ⁻¹ : ℝ) : ℂ)) η hη hphase hcount
private lemma tendsto_faddeevS_floor_window {α : Type*} {l : Filter α}
    (z : α → ℂ) (τ : ℝ) (hτ : 0 < τ) (K : ℝ)
    (hz : Tendsto (fun a => (z a).im) l atTop)
    (hre : ∀ᶠ a in l, |(z a).re| ≤ K * (z a).im) :
    Tendsto (fun a => faddeevS (z a -
      (⌊(z a).re - (τ / 2 - 1)⌋ : ℤ)) τ) l (𝓝 1) := by
  let c₀ : ℝ := τ / 2 - 1
  let n : α → ℤ := fun a => ⌊(z a).re - c₀⌋
  let z₀ : α → ℂ := fun a => z a - n a
  have hwindow : ∀ᶠ a in l, (z₀ a).re ∈ Icc c₀ (c₀ + 1) := hre.mono fun a ha => by
    simpa only [z₀, n] using (floor_window_of_abs_re_le (z a) c₀ K ha).1
  have him₀ (a : α) : (z₀ a).im = (z a).im := by simp [z₀]
  change Tendsto (fun a => faddeevS (z₀ a) τ) l (𝓝 1)
  apply tendsto_faddeevS_of_re_mem_Icc z₀ τ hτ (b₁ := c₀) (b₂ := c₀ + 1)
  · dsimp [c₀]; linarith
  · dsimp [c₀]; linarith
  · simpa only [him₀] using hz
  · exact hwindow
private lemma faddeevS_eq_shift_div (z : ℂ) (τ : ℝ) (hτ : 0 < τ)
    (hz : z.im ≠ 0) (n : ℤ)
    (hP : qPochhammerFin n ((z - n + 1) / τ) (τ⁻¹ : ℝ) ≠ 0) :
    faddeevS z τ = faddeevS (z - n) τ /
      qPochhammerFin n ((z - n + 1) / τ) (τ⁻¹ : ℝ) := by
  have hshift := faddeevS_add_intCast_mul_qPochhammerFin (z - n) τ hτ
    (by simpa using hz) n
  have hzsum : z - (n : ℂ) + n = z := by ring
  apply (eq_div_iff hP).2
  simpa only [hzsum, Complex.ofReal_inv] using hshift
theorem tendsto_faddeevS_of_abs_re_le {α : Type*} {l : Filter α} (z : α → ℂ) (τ : ℝ)
    (hτ : 0 < τ) (K : ℝ) (hz : Tendsto (fun a => (z a).im) l atTop)
    (hre : ∀ᶠ a in l, |(z a).re| ≤ K * (z a).im) :
    Tendsto (fun a => faddeevS (z a) τ) l (𝓝 1) := by
  let c₀ : ℝ := τ / 2 - 1
  let n : α → ℤ := fun a => ⌊(z a).re - c₀⌋
  let z₀ : α → ℂ := fun a => z a - n a
  let x : α → ℂ := fun a => (z₀ a + 1) / τ
  let P : α → ℂ := fun a => qPochhammerFin (n a) (x a) (τ⁻¹ : ℝ)
  have hnabs : ∀ᶠ a in l, |(n a : ℝ)| ≤ K * (z a).im + (|c₀| + 1) :=
    hre.mono fun a ha => by
    simpa only [n, c₀, add_assoc] using (floor_window_of_abs_re_le (z a) c₀ K ha).2
  have him₀ (a : α) : (z₀ a).im = (z a).im := by simp [z₀]
  have hstrip : Tendsto (fun a => faddeevS (z₀ a) τ) l (𝓝 1) :=
    tendsto_faddeevS_floor_window z τ hτ K hz hre
  have hxim (a : α) : (x a).im = (z a).im / τ := by
    simp only [x, Complex.div_ofReal_im, Complex.add_im, Complex.one_im, add_zero, him₀]
  have hP : Tendsto P l (𝓝 1) :=
    tendsto_qPochhammerFin_shift n x (fun a => (z a).im) τ K (|c₀| + 1)
      hτ hz hxim hnabs
  have hdiv : ∀ᶠ a in l, faddeevS (z a) τ = faddeevS (z₀ a) τ / P a := by
    filter_upwards [hz.eventually (eventually_gt_atTop 0),
      hP.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with a ha hp
    exact faddeevS_eq_shift_div (z a) τ hτ (by linarith) (n a)
      (by simpa only [P, x, z₀] using hp)
  have hquot : Tendsto (fun a => faddeevS (z₀ a) τ / P a) l (𝓝 1) := by
    simpa [Pi.div_def] using hstrip.div hP (by norm_num : (1 : ℂ) ≠ 0)
  exact hquot.congr' (Filter.EventuallyEq.symm hdiv)
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
def faddeevModularUHP (γ : SL(2, ℤ)) (m n : ℤ) (z τ : ℂ) : ℂ :=
  qPochhammer (z + m * τ) τ /
    qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + n * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
theorem qPochhammer_div_fltDenominator_add_int_mul_ne_zero
    (γ : SL(2, ℤ)) (n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : ¬ IsPeriodLatticePoint τ z) :
    qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      n * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  intro hzero
  apply hz
  have hσ := flt_im_pos γ hτ
  obtain ⟨k, j, hkj⟩ :=
    isPeriodLatticePoint_of_qPochhammer_add_zero
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) hσ n hzero
  refine ⟨k * γ 1 1 + j * γ 0 1, k * γ 1 0 + j * γ 0 0, ?_⟩
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  calc
    z = fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by field_simp [hε]
    _ = fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        ((k : ℂ) + (j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by rw [hkj]
    _ = _ := fltDenominator_mul_intCast_add_intCast_mul γ τ hε k j
theorem analyticAt_faddeevModularUHP_of_not_mem_lattice
    (γ : SL(2, ℤ)) (m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : ¬ IsPeriodLatticePoint τ z) :
    AnalyticAt ℂ (fun w => faddeevModularUHP γ m n w τ) z := by
  have hnum : Differentiable ℂ (fun w => qPochhammer (w + m * τ) τ) :=
    (qPochhammer_differentiable τ hτ).comp (by fun_prop)
  have hden : Differentiable ℂ (fun w => qPochhammer
      (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + n * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) :=
    (qPochhammer_differentiable _ (flt_im_pos γ hτ)).comp (by fun_prop)
  change AnalyticAt ℂ (fun w => qPochhammer (w + m * τ) τ / qPochhammer
    (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + n * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z
  exact (hnum.analyticAt z).div (hden.analyticAt z)
    (qPochhammer_div_fltDenominator_add_int_mul_ne_zero γ n z τ hτ hz)
theorem faddeevModularUHP_ne_zero_of_not_mem_lattice
    (γ : SL(2, ℤ)) (m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : ¬ IsPeriodLatticePoint τ z) : faddeevModularUHP γ m n z τ ≠ 0 := by
  apply div_ne_zero
  · intro hzero
    exact hz (isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ m hzero)
  · exact qPochhammer_div_fltDenominator_add_int_mul_ne_zero γ n z τ hτ hz
theorem meromorphic_faddeevModularUHP (γ : SL(2, ℤ)) (m n : ℤ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    Meromorphic (fun z => faddeevModularUHP γ m n z τ) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hqτ : Differentiable ℂ (fun z => qPochhammer (z + m * τ) τ) :=
    (qPochhammer_differentiable τ hτ).comp (by fun_prop)
  have hqσ : Differentiable ℂ (fun z =>
      qPochhammer (z / ε + n * σ) σ) :=
    (qPochhammer_differentiable σ (flt_im_pos γ hτ)).comp (by fun_prop)
  have hn : Meromorphic (fun z => qPochhammer (z + m * τ) τ) :=
    fun z => (hqτ.analyticAt z).meromorphicAt
  have hd : Meromorphic (fun z => qPochhammer (z / ε + n * σ) σ) :=
    fun z => (hqσ.analyticAt z).meromorphicAt
  change Meromorphic ((fun z : ℂ => qPochhammer (z + m * τ) τ) /
    (fun z : ℂ => qPochhammer (z / ε + n * σ) σ))
  exact hn.div hd
theorem measurable_faddeevModularUHP (γ : SL(2, ℤ)) (n k : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) : Measurable (fun z => faddeevModularUHP γ n k z τ) := by
  exact (meromorphic_faddeevModularUHP γ n k τ hτ).measurable
def faddeevModularUHPPole (γ : SL(2, ℤ)) (τ : ℂ) (k : ℤ) (j : ℕ) : ℂ :=
  fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * ((k : ℂ) - j * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
def faddeevModularUHPIndex (γ : SL(2, ℤ)) (m k : ℤ) (j : ℕ) : ℤ :=
  k * γ 1 0 - (j : ℤ) * γ 0 0 + m
theorem faddeevModularUHPPole_eq (γ : SL(2, ℤ)) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (k : ℤ) (j : ℕ) :
    faddeevModularUHPPole γ τ k j =
      ((k * γ 1 0 - (j : ℤ) * γ 0 0 : ℤ) : ℂ) * τ + ((k * γ 1 1 - (j : ℤ) * γ 0 1 : ℤ) : ℂ) := by
  unfold fltDenominator at hε
  unfold faddeevModularUHPPole fltDenominator flt
  push_cast
  field_simp [hε]
  ring
theorem qPochhammer_div_fltDenominator_eq_zero_iff (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im)
    (z : ℂ) :
    qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0 ↔
      ∃ (k : ℤ) (j : ℕ), z = faddeevModularUHPPole γ τ k j := by
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  rw [qPochhammer_eq_zero_iff _ _ (flt_im_pos γ hτ)]
  constructor
  · rintro ⟨j, k, h⟩
    refine ⟨k, j, ?_⟩
    unfold faddeevModularUHPPole
    apply (div_eq_iff hε).mp at h
    simpa [mul_comm] using h
  · rintro ⟨k, j, rfl⟩
    exact ⟨j, k, by simp [faddeevModularUHPPole, hε]⟩
theorem faddeevModularUHPPole_add_index (γ : SL(2, ℤ)) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (m k : ℤ) (j : ℕ) :
    faddeevModularUHPPole γ τ k j + (m : ℂ) * τ =
      (faddeevModularUHPIndex γ m k j : ℂ) * τ +
        ((k * γ 1 1 - (j : ℤ) * γ 0 1 : ℤ) : ℂ) := by
  rw [faddeevModularUHPPole_eq γ τ hε]
  unfold faddeevModularUHPIndex
  push_cast
  ring
theorem faddeevModularUHPPole_linear (γ : SL(2, ℤ)) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (m k : ℤ) (j : ℕ) :
    ((γ 1 0 : ℤ) : ℂ) * faddeevModularUHPPole γ τ k j +
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m =
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * (faddeevModularUHPIndex γ m k j : ℂ) + j := by
  have hdet : ((γ 0 0 : ℤ) : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    det_fin_two_cast_eq_one γ
  rw [faddeevModularUHPPole_eq γ τ hε]
  unfold faddeevModularUHPIndex fltDenominator
  push_cast
  linear_combination (j : ℂ) * hdet
theorem re_faddeevModularUHPPole (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (m k : ℤ) (j : ℕ) :
    (faddeevModularUHPPole γ τ k j).re =
      (((faddeevModularUHPIndex γ m k j : ℝ) - m) *
          (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re + j) / (γ 1 0 : ℝ) := by
  have hlin := congrArg Complex.re (faddeevModularUHPPole_linear γ τ hε m k j)
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_re, zero_mul, sub_zero, Complex.add_re] at hlin
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  apply (eq_div_iff hc'.ne').mpr
  nlinarith
theorem faddeevModularUHPPole_injective (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    Function.Injective (fun kj : ℤ × ℕ => faddeevModularUHPPole γ τ kj.1 kj.2) := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hσ := flt_im_pos γ hτ
  unfold faddeevModularUHPPole at h
  apply (mul_left_cancel₀ hε) at h
  have hcoord : (k : ℂ) + ((-(j : ℤ)) : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (k' : ℂ) + ((-(j' : ℤ)) : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using h
  obtain ⟨hk, hj⟩ :=
    (intCast_add_intCast_mul_eq_iff _ hσ.ne' k (-(j : ℤ)) k' (-(j' : ℤ))).mp
      (by simpa only [Int.cast_neg, Int.cast_natCast] using hcoord)
  have hj' : j = j' := by omega
  exact Prod.ext hk hj'
def faddeevModularUHPPoles (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ) : Set ℂ :=
  {u | qPochhammer (u / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0 ∧
    qPochhammer (u + n * τ) τ ≠ 0}
def faddeevModularUHPZeros (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ) : Set ℂ :=
  {u | qPochhammer (u + n * τ) τ = 0 ∧
    qPochhammer (u / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0}
theorem isPeriodLatticePoint_of_qPochhammer_div_eq_zero (γ : SL(2, ℤ))
    (τ : ℂ) (hτ : 0 < τ.im) {z : ℂ}
    (hz : qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0) : IsPeriodLatticePoint τ z := by
  obtain ⟨k, j, rfl⟩ := (qPochhammer_div_fltDenominator_eq_zero_iff γ τ hτ z).mp hz
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  rw [faddeevModularUHPPole_eq γ τ hε]
  exact ⟨k * γ 1 1 - (j : ℤ) * γ 0 1,
    k * γ 1 0 - (j : ℤ) * γ 0 0, by ring⟩
theorem isClosed_faddeevModularUHPPoles (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) : IsClosed (faddeevModularUHPPoles γ n τ) := by
  apply (periodPair τ hτ.ne').isClosed_of_subset_lattice
  intro u hu
  exact (isPeriodLatticePoint_iff_mem_lattice τ hτ.ne' _).mp
    (isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hu.1)
theorem isClosed_faddeevModularUHPZeros (γ : SL(2, ℤ)) (n : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) : IsClosed (faddeevModularUHPZeros γ n τ) := by
  apply (periodPair τ hτ.ne').isClosed_of_subset_lattice
  intro u hu
  exact (isPeriodLatticePoint_iff_mem_lattice τ hτ.ne' _).mp
    (isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ n hu.1)
private lemma pos_coeff_of_qPochhammer_ne_zero (τ : ℂ) (K N : ℤ)
    (h : qPochhammer ((K : ℂ) + (N : ℂ) * τ) τ ≠ 0) : 0 < N := by
  by_contra hn
  have hN : N ≤ 0 := le_of_not_gt hn
  have hNj : N = -((Int.toNat (-N) : ℕ) : ℤ) := by omega
  have hNcast : (N : ℂ) = -((Int.toNat (-N) : ℕ) : ℂ) := by
    exact_mod_cast hNj
  have heq : (K : ℂ) + (N : ℂ) * τ =
      (K : ℂ) - (Int.toNat (-N) : ℕ) * τ := by rw [hNcast]; ring
  exact h (heq ▸ qPochhammer_intCast_sub_natCast_mul_eq_zero K
    (Int.toNat (-N)) τ)
private lemma numerator_zero_lattice_coordinates (γ : SL(2, ℤ)) (n : ℤ)
    {τ u : ℂ} (hτ : 0 < τ.im) (hnum : qPochhammer (u + n * τ) τ = 0) :
    ∃ (k : ℤ) (j : ℕ),
      u = (k : ℂ) - (n + (j : ℤ) : ℤ) * τ ∧
      u / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        ((k * γ 0 0 + (n + (j : ℤ)) * γ 0 1 : ℤ) : ℂ) +
        ((-(k * γ 1 0 + (n + (j : ℤ)) * γ 1 1) : ℤ) : ℂ) *
          flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  obtain ⟨j, k, hrow⟩ := (qPochhammer_eq_zero_iff _ τ hτ).mp hnum
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let K : ℤ := k * γ 0 0 + (n + j) * γ 0 1
  let N : ℤ := -(k * γ 1 0 + (n + j) * γ 1 1)
  have hu' : u = (k : ℂ) - (n + (j : ℤ) : ℤ) * τ := by
    calc
      u = (k : ℂ) - j * τ - n * τ := by linear_combination hrow
      _ = (k : ℂ) - (n + (j : ℤ) : ℤ) * τ := by push_cast; ring
  refine ⟨k, j, hu', ?_⟩
  rw [hu']
  calc
    ((k : ℂ) - (n + (j : ℤ) : ℤ) * τ) / ε =
        ((k : ℂ) + (-(n + (j : ℤ)) : ℤ) * τ) / ε := by push_cast; ring
    _ = (K : ℂ) + (N : ℂ) * σ := by
      convert intCast_add_intCast_mul_div_fltDenominator γ τ hε k
        (-(n + (j : ℤ))) using 1
      all_goals dsimp [K, N, σ]
      all_goals ring_nf
theorem faddeevModularUHPZero_coordinates (γ : SL(2, ℤ)) (n : ℤ)
    {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∈ faddeevModularUHPZeros γ n τ) :
    ∃ (k : ℤ) (j : ℕ) (N : ℤ), 0 < N ∧
      u = (k : ℂ) - (n + (j : ℤ) : ℤ) * τ ∧
      N = -(k * γ 1 0 + (n + (j : ℤ)) * γ 1 1) ∧
      u / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        ((k * γ 0 0 + (n + (j : ℤ)) * γ 0 1 : ℤ) : ℂ) +
        (N : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  obtain ⟨k, j, hrow, hcoord⟩ :=
    numerator_zero_lattice_coordinates γ n hτ hu.1
  let K : ℤ := k * γ 0 0 + (n + (j : ℤ)) * γ 0 1
  let N : ℤ := -(k * γ 1 0 + (n + (j : ℤ)) * γ 1 1)
  have hN : 0 < N := by
    apply pos_coeff_of_qPochhammer_ne_zero (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) K N
    rw [← hcoord]
    exact hu.2
  exact ⟨k, j, N, hN, hrow, rfl, hcoord⟩
theorem faddeevModularUHPIndex_pos_of_mem_poles (γ : SL(2, ℤ)) (n k : ℤ)
    (j : ℕ) (τ : ℂ) (hτ : 0 < τ.im)
    (hu : faddeevModularUHPPole γ τ k j ∈ faddeevModularUHPPoles γ n τ) :
    0 < faddeevModularUHPIndex γ n k j := by
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  let K : ℤ := k * γ 1 1 - (j : ℤ) * γ 0 1
  have hrow : faddeevModularUHPPole γ τ k j + n * τ =
      (faddeevModularUHPIndex γ n k j : ℂ) * τ + K := by
    simpa [K] using faddeevModularUHPPole_add_index γ τ hε n k j
  apply pos_coeff_of_qPochhammer_ne_zero τ K (faddeevModularUHPIndex γ n k j)
  have hnum := hu.2
  rw [hrow] at hnum
  simpa [add_comm] using hnum
theorem im_le_im_add_of_mem_faddeevModularUHPPoles (γ : SL(2, ℤ)) (n : ℤ) {τ u : ℂ}
    (hτ : 0 < τ.im) (hu : u ∈ faddeevModularUHPPoles γ n τ) :
    τ.im ≤ (u + n * τ).im := by
  obtain ⟨k, j, rfl⟩ :=
    (qPochhammer_div_fltDenominator_eq_zero_iff γ τ hτ u).mp hu.1
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hN := faddeevModularUHPIndex_pos_of_mem_poles γ n k j τ hτ hu
  have hrow := faddeevModularUHPPole_add_index γ τ hε n k j
  have him : (faddeevModularUHPPole γ τ k j + n * τ).im =
      (faddeevModularUHPIndex γ n k j : ℝ) * τ.im := by rw [hrow]; simp
  have hNreal : (1 : ℝ) ≤ (faddeevModularUHPIndex γ n k j : ℝ) := by exact_mod_cast hN
  nlinarith
theorem im_le_im_div_of_mem_faddeevModularUHPZeros (γ : SL(2, ℤ)) (n : ℤ) {τ u : ℂ}
    (hτ : 0 < τ.im) (hu : u ∈ faddeevModularUHPZeros γ n τ) :
    (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im ≤ (u / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
  obtain ⟨k, j, N, hN, _, _, hrow'⟩ :=
    faddeevModularUHPZero_coordinates γ n hτ hu
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hσ : 0 < σ.im := flt_im_pos γ hτ
  have him : (u / ε).im = (N : ℝ) * σ.im := by
    rw [hrow']
    simp [σ]
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith
theorem re_upperBound_of_mem_faddeevModularUHPZeros
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (n : ℤ) {τ u : ℂ}
    (hτ : 0 < τ.im) (he : 0 ≤ (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hu : u ∈ faddeevModularUHPZeros γ n τ) :
    u.re ≤ (-(n : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) / (γ 1 0 : ℝ) := by
  obtain ⟨k, j, N, hN, rfl, hNeq, _⟩ := faddeevModularUHPZero_coordinates γ n hτ hu
  have hlin : ((γ 1 0 : ℤ) : ℂ) * ((k : ℂ) - (n + (j : ℤ) : ℤ) * τ) =
      -((n + (j : ℤ) : ℤ) : ℂ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - N := by
    rw [hNeq]
    unfold fltDenominator
    push_cast
    ring
  have hre := congrArg Complex.re hlin
  simp only [Int.cast_add, Int.cast_natCast, Complex.sub_re, Complex.intCast_re,
    Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.add_im,
    Complex.intCast_im, Complex.natCast_im, add_zero, zero_mul, sub_zero,
    neg_mul, Complex.neg_re] at hre
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hcoeff : 0 ≤ (j : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re :=
    mul_nonneg hj he
  apply (le_div_iff₀ hc').mpr
  have hreal : ((k : ℂ) - (n + (j : ℤ) : ℤ) * τ).re =
      (k : ℝ) - ((n : ℝ) + j) * τ.re := by simp [Complex.sub_re, Complex.mul_re]
  rw [hreal]
  nlinarith
theorem mem_faddeevModularUHPPoles_iff (γ : SL(2, ℤ)) (m : ℤ)
    {τ z : ℂ} (hτ : 0 < τ.im) :
    z ∈ faddeevModularUHPPoles γ (m + 1) τ ↔
      ∃ k : ℤ, ∃ j : ℕ, z = faddeevModularUHPPole γ τ k j ∧
        0 ≤ faddeevModularUHPIndex γ m k j := by
  constructor
  · intro hz
    obtain ⟨k, j, rfl⟩ :=
      (qPochhammer_div_fltDenominator_eq_zero_iff γ τ hτ z).mp hz.1
    refine ⟨k, j, rfl, ?_⟩
    have hN := faddeevModularUHPIndex_pos_of_mem_poles γ (m + 1) k j τ hτ hz
    dsimp [faddeevModularUHPIndex] at *
    omega
  · rintro ⟨k, j, rfl, hN⟩
    have hε := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
    have hindex : faddeevModularUHPIndex γ (m + 1) k j =
        faddeevModularUHPIndex γ m k j + 1 := by
      simp only [faddeevModularUHPIndex]
      ring
    have hrow : faddeevModularUHPPole γ τ k j + ((m + 1 : ℤ) : ℂ) * τ =
        ((faddeevModularUHPIndex γ m k j + 1 : ℤ) : ℂ) * τ +
          ((k * γ 1 1 - (j : ℤ) * γ 0 1 : ℤ) : ℂ) := by
      simpa only [hindex] using faddeevModularUHPPole_add_index γ τ hε (m + 1) k j
    refine ⟨(qPochhammer_div_fltDenominator_eq_zero_iff γ τ hτ _).mpr ⟨k, j, rfl⟩, ?_⟩
    intro hzero
    have hnonpos := im_nonpos_of_qPochhammer_eq_zero hτ hzero
    rw [hrow] at hnonpos
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at hnonpos
    have hN' : (0 : ℝ) ≤ faddeevModularUHPIndex γ m k j := by exact_mod_cast hN
    push_cast at hnonpos
    have hpos : 0 < ((faddeevModularUHPIndex γ m k j : ℝ) + 1) * τ.im :=
      mul_pos (by linarith) hτ
    linarith
theorem finite_qPochhammer_div_zeros_inter_compact (γ : SL(2, ℤ))
    (τ : ℂ) (hτ : 0 < τ.im) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z | qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0}).Finite := by
  apply (finite_periodLattice_inter_compact τ hτ.ne' hK).subset
  rintro z ⟨hzK, hz⟩
  exact ⟨hzK, isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hz⟩
theorem eventually_qPochhammer_div_fltDenominator_ne_zero (γ : SL(2, ℤ))
    (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z,
      qPochhammer (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  filter_upwards [eventually_not_isPeriodLatticePoint τ hτ.ne' z] with w hw hz
  exact hw (isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hz)
set_option maxHeartbeats 650000 in
private lemma hasDerivAt_faddeevModularUHP_denominator_zero (γ : SL(2, ℤ))
    (τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun z : ℂ => qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
      ((-2 * π * I * qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) 0 := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hσder : HasDerivAt (fun z : ℂ => qPochhammer z σ)
      (-2 * π * I * qPochhammer σ σ) (0 / ε) := by
    rw [zero_div]
    exact qPochhammer_hasDerivAt_zero σ (flt_im_pos γ hτ)
  have hdiv : HasDerivAt (fun z : ℂ => z / ε) (1 / ε) 0 :=
    (hasDerivAt_id' (0 : ℂ)).div_const ε
  have hcomp := hσder.comp (0 : ℂ) hdiv
  rw [mul_one_div] at hcomp
  exact hcomp
noncomputable def faddeevModularUHPOriginValue (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
    (qPochhammer τ τ /
      qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
theorem tendsto_faddeevModularUHP_zero (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun z : ℂ => faddeevModularUHP γ 0 0 z τ) (𝓝[≠] 0)
      (𝓝 (faddeevModularUHPOriginValue γ τ)) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let σ := flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero γ hτ.ne'
  have hσ : 0 < σ.im := flt_im_pos γ hτ
  have hfactor : (-2 * π * I : ℂ) ≠ 0 := by simp
  have htail : qPochhammer σ σ ≠ 0 := qPochhammer_tau_ne_zero σ hσ
  have hden : HasDerivAt (fun z : ℂ => qPochhammer (z / ε) σ)
      ((-2 * π * I * qPochhammer σ σ) / ε) 0 := by
    simpa [ε, σ] using hasDerivAt_faddeevModularUHP_denominator_zero γ τ hτ
  have hden_ne := div_ne_zero (mul_ne_zero hfactor htail) hε
  have hlim := (qPochhammer_hasDerivAt_zero τ hτ).tendsto_slope.div
    hden.tendsto_slope hden_ne
  have hlim' : Tendsto (fun z : ℂ => qPochhammer z τ / qPochhammer (z / ε) σ)
      (𝓝[≠] 0) (𝓝 ((-2 * π * I * qPochhammer τ τ) /
        ((-2 * π * I * qPochhammer σ σ) / ε))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z ≠ 0 := by simpa using hz
    change slope (fun w => qPochhammer w τ) 0 z /
      slope (fun w => qPochhammer (w / ε) σ) 0 z = _
    simp only [slope_def_field, zero_div, qPochhammer_zero, sub_zero,
      div_div_div_cancel_right₀ hz]
  convert hlim' using 1
  · ext z
    simp [faddeevModularUHP, ε, σ]
  · dsimp [faddeevModularUHPOriginValue, ε, σ]
    field_simp [hfactor, hε, htail]
end SIC
end
end
