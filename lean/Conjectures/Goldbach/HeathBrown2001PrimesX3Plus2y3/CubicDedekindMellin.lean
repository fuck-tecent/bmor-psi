import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HeckeTheta3D
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassLFunction

/-!
# Mellin Continuation of Dedekind Zeta and Even Ray-Class L-Functions on `Q(2^(1/3))`

Using the 3D Hecke theta transformation (`HeckeTheta3D.heckeThetaCubic_transform`) and
logarithmic-coordinate Mellin transforms, this module proves:
1. Entireness of 1D exponential-Mellin tails `∫_{x > 0} g(x) exp(s x) dx` for doubly-exponentially
   decaying `g` (`differentiable_mellinExpTail`).
2. Exact 1D Gamma-exponential integral (`integral_exp_neg_mul_exp_mul_cexp`) and 2D unit-folded
   Gamma integral (`integral_unitFold_cubic`) handling both even (`α = 0`) and odd (`α = 1/2`)
   real quadratic ray-class characters.
3. Meromorphic continuation of `heckeL 0 0` (`ζ_K`) to `{Re(s) > 0}` with at most a simple pole
   at `s = 1` (`exists_meromorphic_ext_dedekindZetaCubic`).
4. Holomorphic continuation of `rayHeckeL χ 0 0` to `{Re(s) > 0}` for every nontrivial
   unit-invariant even ray-class character `χ` (`exists_holomorphic_ext_rayHeckeL_even`).
-/

namespace HeathBrown2001

open Complex MeasureTheory Filter Topology BigOperators
open scoped Classical

/-! ## Section 1: Entireness of Doubly-Exponentially Decaying Mellin Tails -/

/-- Logarithmic-coordinate Mellin tail `∫_{x > 0} g(x) exp(s * x) dx`. -/
noncomputable def mellinExpTail (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * Complex.exp (s * (x : ℂ))

/-- Elementary bound: for any `c > 0` and `A : ℝ`, there exists `K > 0` such that
    for all `x > 0`, `x * exp(A * x - c * exp x) ≤ K * exp(-x)` and `exp(A * x - c * exp x) ≤ K * exp(-x)`. -/
lemma exists_exp_neg_exp_dom {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x →
      Real.exp (A * x - c * Real.exp x) ≤ K * Real.exp (-x) ∧
      x * Real.exp (A * x - c * Real.exp x) ≤ K * Real.exp (-x) := by
  -- Use `exp x ≥ 1 + x + x^2 / 2` for `x ≥ 0`:
  -- `c * exp x ≥ (c / 2) * x^2`, and `(c / 2) * x^2 - (|A| + 2) * x` is bounded below!
  set M : ℝ := |A| + 2
  set K : ℝ := Real.exp (M ^ 2 / (2 * c))
  refine ⟨K, Real.exp_pos _, fun x hx => ?_⟩
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hquad : (A + 2) * x - c * Real.exp x ≤ M ^ 2 / (2 * c) := by
    have h1 : A * x ≤ |A| * x := mul_le_mul_of_nonneg_right (le_abs_self A) hx.le
    have h2 : c * (x ^ 2 / 2) ≤ c * Real.exp x := by
      have : x ^ 2 / 2 ≤ Real.exp x := by linarith
      exact mul_le_mul_of_nonneg_left this hc.le
    have hsq : 0 ≤ (Real.sqrt (c / 2) * x - M / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
    have hsqrt_pos : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_sq : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
    have hexpand : (Real.sqrt (c / 2) * x - M / (2 * Real.sqrt (c / 2))) ^ 2 =
        (c / 2) * x ^ 2 - M * x + M ^ 2 / (2 * c) := by
      have hne : Real.sqrt (c / 2) ≠ 0 := hsqrt_pos.ne'
      field_simp [hne]
      rw [hsqrt_sq]; ring
    rw [hexpand] at hsq
    dsimp only [M] at hsq ⊢
    nlinarith
  have h1 : Real.exp (A * x - c * Real.exp x) ≤ K * Real.exp (-x) := by
    dsimp only [K]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hx_le : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x * Real.exp (A * x - c * Real.exp x) ≤ K * Real.exp (-x) := by
    calc x * Real.exp (A * x - c * Real.exp x)
        ≤ Real.exp x * Real.exp (A * x - c * Real.exp x) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      _ = Real.exp ((A + 1) * x - c * Real.exp x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (M ^ 2 / (2 * c) + (-x)) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = K * Real.exp (-x) := Real.exp_add _ _
  exact ⟨h1, h2⟩

/-- `mellinExpTail g` is entire on `ℂ` whenever `g` is measurable on `(0, ∞)` and decays like
    `O(exp(-c * exp x))` for some `c > 0`. -/
theorem differentiable_mellinExpTail {g : ℝ → ℂ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bnd : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ C * Real.exp (-c * Real.exp x)) :
    Differentiable ℂ (mellinExpTail g) := by
  intro s0
  obtain ⟨K, hKpos, hK⟩ := exists_exp_neg_exp_dom hc (s0.re + 1)
  let bound : ℝ → ℝ := fun x => C * K * Real.exp (-x)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume := by
      convert h1 using 1; ext x; ring_nf
    exact h2.const_mul (C * K)
  have hmeas_F : ∀ᶠ s in 𝓝 s0, AEStronglyMeasurable
      (fun x : ℝ => g x * Complex.exp (s * (x : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall fun s => hg_meas.mul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hint_F : Integrable (fun x : ℝ => g x * Complex.exp (s0 * (x : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    refine hbound_int.mono' (hg_meas.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    rw [norm_mul, Complex.norm_exp, show (s0 * (x : ℂ)).re = s0.re * x by simp]
    calc ‖g x‖ * Real.exp (s0.re * x)
        ≤ (C * Real.exp (-c * Real.exp x)) * Real.exp ((s0.re + 1) * x) :=
          mul_le_mul (hg_bnd x hx) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = C * Real.exp ((s0.re + 1) * x - c * Real.exp x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C * (K * Real.exp (-x)) := mul_le_mul_of_nonneg_left (hK x hx).1 hC
      _ = bound x := by dsimp only [bound]; ring
  have hmeas_F' : AEStronglyMeasurable
      (fun x : ℝ => g x * ((x : ℂ) * Complex.exp (s0 * (x : ℂ)))) (volume.restrict (Set.Ioi 0)) :=
    hg_meas.mul (Complex.continuous_ofReal.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  have hball : Metric.ball s0 1 ∈ 𝓝 s0 := Metric.ball_mem_nhds s0 zero_lt_one
  have hdom : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s0 1,
      ‖g x * ((x : ℂ) * Complex.exp (s * (x : ℂ)))‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    rw [Set.mem_Ioi] at hx
    have hre : s.re ≤ s0.re + 1 := by
      have hdist : ‖s - s0‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
      linarith [(abs_le.mp (h1.trans hdist.le)).2]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
    calc ‖g x‖ * (x * Real.exp (s.re * x))
        ≤ (C * Real.exp (-c * Real.exp x)) * (x * Real.exp ((s0.re + 1) * x)) :=
          mul_le_mul (hg_bnd x hx)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre hx.le)) hx.le)
            (by positivity) (by positivity)
      _ = C * (x * Real.exp ((s0.re + 1) * x - c * Real.exp x)) := by
          rw [show C * Real.exp (-c * Real.exp x) * (x * Real.exp ((s0.re + 1) * x)) =
              C * (x * (Real.exp (-c * Real.exp x) * Real.exp ((s0.re + 1) * x))) by ring, ← Real.exp_add]
          congr 3; ring
      _ ≤ C * (K * Real.exp (-x)) := mul_le_mul_of_nonneg_left (hK x hx).2 hC
      _ = bound x := by dsimp only [bound]; ring
  have hderiv : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s0 1,
      HasDerivAt (fun w : ℂ => g x * Complex.exp (w * (x : ℂ)))
        (g x * ((x : ℂ) * Complex.exp (s * (x : ℂ)))) s := by
    filter_upwards with x s _
    have h1 : HasDerivAt (fun w : ℂ => w * (x : ℂ)) (x : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (x : ℂ)
    have h2 := h1.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (g x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas_F hint_F hmeas_F' hdom hbound_int hderiv).2.differentiableAt

/-! ## Section 2: 1D Gamma-Exponential Integral and 2D Unit-Folded Gamma Integral -/

/-- 1D Gamma-exponential integral for `c = 1`:
    `∫ x : ℝ, exp(-exp x) * exp(s * x) dx = Γ(s)` for `Re(s) > 0`. -/
lemma integral_exp_neg_exp_mul_cexp {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, (Real.exp (-Real.exp x) : ℂ) * Complex.exp (s * (x : ℂ)) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs]
  unfold Complex.GammaIntegral
  -- Change of variables `t = exp x` from `Set.univ` to `Set.Ioi 0`!
  have hbij : Set.BijOn Real.exp Set.univ (Set.Ioi (0 : ℝ)) := by
    refine ⟨fun x _ => Real.exp_pos x, Real.exp_injective.injOn, fun t ht => ?_⟩
    exact ⟨Real.log t, Set.mem_univ _, Real.exp_log ht⟩
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) Set.univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ hderiv Real.exp_injective.injOn
    (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1))
  rw [hbij.image_eq] at hchg
  rw [hchg, Measure.restrict_univ]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]
  have hcpow : ((Real.exp x : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    congr 1; ring
  have hx_exp : ((Real.exp x : ℝ) : ℂ) = Complex.exp (x : ℂ) := Complex.ofReal_exp x
  rw [hcpow, hx_exp]
  have hexp : Complex.exp (x : ℂ) * Complex.exp ((s - 1) * (x : ℂ)) = Complex.exp (s * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  symm
  calc Complex.exp (x : ℂ) * ((Real.exp (-Real.exp x) : ℂ) * Complex.exp ((s - 1) * (x : ℂ)))
      = (Real.exp (-Real.exp x) : ℂ) * (Complex.exp (x : ℂ) * Complex.exp ((s - 1) * (x : ℂ))) := by ring
    _ = (Real.exp (-Real.exp x) : ℂ) * Complex.exp (s * (x : ℂ)) := by rw [hexp]

/-- General 1D Gamma-exponential integral:
    `∫ x : ℝ, exp(-c * exp x) * exp(s * x) dx = c^(-s) * Γ(s)` for `c > 0`, `Re(s) > 0`. -/
lemma integral_exp_neg_mul_exp_mul_cexp {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, (Real.exp (-c * Real.exp x) : ℂ) * Complex.exp (s * (x : ℂ)) =
      (c : ℂ) ^ (-s) * Complex.Gamma s := by
  have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => (Real.exp (-c * Real.exp x) : ℂ) * Complex.exp (s * (x : ℂ))) (-Real.log c)
  rw [← htrans]
  have hrew : ∀ x : ℝ, (Real.exp (-c * Real.exp (x + -Real.log c)) : ℂ) * Complex.exp (s * ((x + -Real.log c : ℝ) : ℂ)) =
      (c : ℂ) ^ (-s) * ((Real.exp (-Real.exp x) : ℂ) * Complex.exp (s * (x : ℂ))) := by
    intro x
    have hc_exp : c * Real.exp (x + -Real.log c) = Real.exp x := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log hc]; field_simp [hc.ne']
    rw [show -c * Real.exp (x + -Real.log c) = -(c * Real.exp (x + -Real.log c)) by ring, hc_exp]
    have hcpow : (c : ℂ) ^ (-s) = Complex.exp (s * (-(Real.log c : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
        ← Complex.ofReal_log hc.le]
      congr 1; ring
    rw [hcpow]
    have hexp : Complex.exp (s * ((x + -Real.log c : ℝ) : ℂ)) =
        Complex.exp (s * (-(Real.log c : ℂ))) * Complex.exp (s * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_exp_mul_cexp hs]

/-- Integrability of the 1D Gamma-exponential integrand `x ↦ exp(-c * exp x) * exp(σ * x)` on `ℝ`. -/
lemma integrable_exp_neg_mul_exp_mul_exp {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    Integrable (fun x : ℝ => Real.exp (-c * Real.exp x) * Real.exp (σ * x)) volume := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-c * Real.exp x) * Real.exp (σ * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  -- Split into `Iic 0` (bounded by `exp(σ * x)`) and `Ioi 0` (bounded by `K * exp(-x)`).
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-c * Real.exp x) * Real.exp (σ * x)) (Set.Iic 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (σ * x)) (Set.Iic 0) volume :=
      integrableOn_exp_mul_Iic hσ 0
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-c * Real.exp x) * Real.exp (σ * x)
        ≤ 1 * Real.exp (σ * x) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos x])) (Real.exp_pos _).le
      _ = Real.exp (σ * x) := one_mul _
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-c * Real.exp x) * Real.exp (σ * x)) (Set.Ioi 0) volume := by
    obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom hc σ
    have hdom : IntegrableOn (fun x : ℝ => K * Real.exp (-x)) (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      exact (by convert h1 using 1; ext x; ring_nf : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume).const_mul K
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, show -c * Real.exp x + σ * x = σ * x - c * Real.exp x by ring]
    exact (hK x hx).1
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from (Set.Iic_union_Ioi).symm]
  exact hIic.union hIoi

/-- **2D Unit-Folded Gamma Integral** (unified for `α = 0` even and `α = 1/2` odd):
    `∫ x : ℝ, (∫ w : ℝ, exp(-(a * exp(x - 2w) + b * exp(x + w))) * exp(α * (x - 2w))) * exp((3*s/2) * x) =`
    `(1/3) * a^(-(s/2 + α)) * b^(-s) * Γ(s/2 + α) * Γ(s)` for `a, b > 0`, `α ≥ 0`, `Re(s) > 0`. -/
theorem integral_unitFold_cubic {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, (∫ w : ℝ,
        (Real.exp (-(a * Real.exp (x - 2 * w) + b * Real.exp (x + w))) : ℂ) *
          Complex.exp ((α : ℂ) * ((x - 2 * w : ℝ) : ℂ))) *
        Complex.exp ((3 * s / 2) * (x : ℂ)) =
      ((1 / 3 : ℝ) : ℂ) * (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * (b : ℂ) ^ (-s) *
        Complex.Gamma (s / 2 + (α : ℂ)) * Complex.Gamma s := by
  let f : ℝ × ℝ → ℂ := fun p =>
    (Real.exp (-(a * Real.exp (p.1 - 2 * p.2) + b * Real.exp (p.1 + p.2))) : ℂ) *
      Complex.exp ((α : ℂ) * ((p.1 - 2 * p.2 : ℝ) : ℂ)) *
      Complex.exp ((3 * s / 2) * (p.1 : ℂ))
  -- Change of variables via linear equiv `T(x', w) = (x' - w, w)` (unit determinant)!
  let g : ℝ × ℝ → ℂ := fun p =>
    (Real.exp (-(a * Real.exp (p.1 - 3 * p.2) + b * Real.exp p.1)) : ℂ) *
      Complex.exp ((α : ℂ) * ((p.1 - 3 * p.2 : ℝ) : ℂ)) *
      Complex.exp ((3 * s / 2) * ((p.1 - p.2 : ℝ) : ℂ))
  -- Factor `g(x', w) = g1(x') * g2(x', w)` where `g2` depends on `x' - 3*w`.
  have hg_eq : ∀ x' w : ℝ, g (x', w) =
      ((Real.exp (-b * Real.exp x') : ℂ) * Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ))) *
      ((Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) * Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ))) := by
    intro x' w
    dsimp only [g]
    rw [show -(a * Real.exp (x' - 3 * w) + b * Real.exp x') = -b * Real.exp x' + -a * Real.exp (x' - 3 * w) by ring,
      Real.exp_add, Complex.ofReal_mul]
    have hexp : Complex.exp ((α : ℂ) * ((x' - 3 * w : ℝ) : ℂ)) * Complex.exp ((3 * s / 2) * ((x' - w : ℝ) : ℂ)) =
        Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)) * Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc (Real.exp (-b * Real.exp x') : ℂ) * (Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) *
          Complex.exp ((α : ℂ) * ((x' - 3 * w : ℝ) : ℂ)) * Complex.exp ((3 * s / 2) * ((x' - w : ℝ) : ℂ))
        = (Real.exp (-b * Real.exp x') : ℂ) * (Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) *
          (Complex.exp ((α : ℂ) * ((x' - 3 * w : ℝ) : ℂ)) * Complex.exp ((3 * s / 2) * ((x' - w : ℝ) : ℂ))) := by ring
      _ = (Real.exp (-b * Real.exp x') : ℂ) * (Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) *
          (Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)) * Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ))) := by
          rw [hexp]
      _ = _ := by ring
  -- Evaluate the inner `w`-integral for any fixed `x' : ℝ`:
  have hinner : ∀ x' : ℝ,
      ∫ w : ℝ, (Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) * Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)) =
        ((1 / 3 : ℝ) : ℂ) * Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) *
          (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ)) := by
    intro x'
    -- Substitute `u = -3 * w + x'`.
    have hcomp : (∫ w : ℝ, (Real.exp (-a * Real.exp (-3 * w + x')) : ℂ) *
          Complex.exp ((s / 2 + (α : ℂ)) * ((-3 * w + x' : ℝ) : ℂ))) =
        ((1 / 3 : ℝ) : ℂ) * ((a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ))) := by
      let F : ℝ → ℂ := fun u => (Real.exp (-a * Real.exp u) : ℂ) * Complex.exp ((s / 2 + (α : ℂ)) * (u : ℂ))
      have h1 := Measure.integral_comp_mul_left (g := fun u => F (u + x')) (-3 : ℝ)
      have h2 := MeasureTheory.integral_add_right_eq_self (μ := volume) F x'
      have hre_pos : 0 < (s / 2 + (α : ℂ)).re := by simp; linarith
      have h3 : ∫ u : ℝ, F u = (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ)) :=
        integral_exp_neg_mul_exp_mul_cexp ha hre_pos
      have habs : |(-3 : ℝ)⁻¹| = (1 / 3 : ℝ) := by norm_num
      rw [h2, h3, habs, Complex.real_smul] at h1
      exact h1
    have hrew : ∀ w : ℝ, (Real.exp (-a * Real.exp (x' - 3 * w)) : ℂ) *
          Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)) =
        Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) *
          ((Real.exp (-a * Real.exp (-3 * w + x')) : ℂ) *
            Complex.exp ((s / 2 + (α : ℂ)) * ((-3 * w + x' : ℝ) : ℂ))) := by
      intro w
      rw [show x' - 3 * w = -3 * w + x' by ring]
      have hexp : Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) *
            Complex.exp ((s / 2 + (α : ℂ)) * ((-3 * w + x' : ℝ) : ℂ)) =
          Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Real.exp (-a * Real.exp (-3 * w + x')) : ℂ) * Complex.exp (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ))
          = (Real.exp (-a * Real.exp (-3 * w + x')) : ℂ) *
              (Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) *
                Complex.exp ((s / 2 + (α : ℂ)) * ((-3 * w + x' : ℝ) : ℂ))) := by rw [hexp]
        _ = _ := by ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, hcomp]
    ring
  -- Check joint integrability of `g` on `ℝ × ℝ` via Tonelli (`integrable_prod_iff`)!
  have hg_int : Integrable g (volume.prod volume) := by
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop
    rw [MeasureTheory.integrable_prod_iff hg_cont.aestronglyMeasurable]
    have hre1 : 0 < s.re / 2 + α := by linarith
    constructor
    · refine Eventually.of_forall fun x' => ?_
      rw [← integrable_norm_iff]
      · have hnorm_eq : ∀ w : ℝ, ‖g (x', w)‖ =
            (Real.exp (-b * Real.exp x') * Real.exp ((3 * s.re / 2 + α) * x') *
              Real.exp (-(s.re / 2 + α) * x')) *
            (Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp ((s.re / 2 + α) * (-3 * w + x'))) := by
          intro w
          rw [hg_eq x' w, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_exp, Complex.norm_exp]
          have h1 : ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)).re = (3 * s.re / 2 + α) * x' := by simp
          have h2 : (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)).re = -(3 * (s.re / 2 + α)) * w := by simp
          rw [h1, h2, show x' - 3 * w = -3 * w + x' by ring]
          have h3 : Real.exp (-(s.re / 2 + α) * x') * Real.exp ((s.re / 2 + α) * (-3 * w + x')) =
              Real.exp (-(3 * (s.re / 2 + α)) * w) := by rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-b * Real.exp x') * Real.exp ((3 * s.re / 2 + α) * x') *
                (Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp (-(3 * (s.re / 2 + α)) * w))
              = Real.exp (-b * Real.exp x') * Real.exp ((3 * s.re / 2 + α) * x') *
                (Real.exp (-a * Real.exp (-3 * w + x')) *
                  (Real.exp (-(s.re / 2 + α) * x') * Real.exp ((s.re / 2 + α) * (-3 * w + x')))) := by rw [h3]
            _ = _ := by ring
        simp_rw [hnorm_eq]
        have hint_u := integrable_exp_neg_mul_exp_mul_exp ha hre1
        have hint_w : Integrable (fun w : ℝ =>
            Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp ((s.re / 2 + α) * (-3 * w + x'))) volume :=
          (hint_u.comp_add_right x').comp_mul_left' (by norm_num : (-3 : ℝ) ≠ 0)
        exact hint_w.const_mul _
      · exact (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · have hnorm_int : ∀ x' : ℝ, ∫ w : ℝ, ‖g (x', w)‖ =
          ((1 / 3 : ℝ) * ∫ u : ℝ, Real.exp (-a * Real.exp u) * Real.exp ((s.re / 2 + α) * u)) *
            (Real.exp (-b * Real.exp x') * Real.exp (s.re * x')) := by
        intro x'
        have hnorm_eq : ∀ w : ℝ, ‖g (x', w)‖ =
            (Real.exp (-b * Real.exp x') * Real.exp (s.re * x')) *
            (Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp ((s.re / 2 + α) * (-3 * w + x'))) := by
          intro w
          rw [hg_eq x' w, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_exp, Complex.norm_exp]
          have h1 : ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)).re = (3 * s.re / 2 + α) * x' := by simp
          have h2 : (-(3 * (s / 2 + (α : ℂ))) * (w : ℂ)).re = -(3 * (s.re / 2 + α)) * w := by simp
          rw [h1, h2, show x' - 3 * w = -3 * w + x' by ring]
          have h3 : Real.exp ((3 * s.re / 2 + α) * x') * Real.exp (-(3 * (s.re / 2 + α)) * w) =
              Real.exp (s.re * x') * Real.exp ((s.re / 2 + α) * (-3 * w + x')) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-b * Real.exp x') * Real.exp ((3 * s.re / 2 + α) * x') *
                (Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp (-(3 * (s.re / 2 + α)) * w))
              = Real.exp (-b * Real.exp x') * Real.exp (-a * Real.exp (-3 * w + x')) *
                (Real.exp ((3 * s.re / 2 + α) * x') * Real.exp (-(3 * (s.re / 2 + α)) * w)) := by ring
            _ = Real.exp (-b * Real.exp x') * Real.exp (-a * Real.exp (-3 * w + x')) *
                (Real.exp (s.re * x') * Real.exp ((s.re / 2 + α) * (-3 * w + x'))) := by rw [h3]
            _ = _ := by ring
        simp_rw [hnorm_eq]
        rw [MeasureTheory.integral_const_mul]
        have hcomp : (∫ w : ℝ, Real.exp (-a * Real.exp (-3 * w + x')) * Real.exp ((s.re / 2 + α) * (-3 * w + x'))) =
            (1 / 3 : ℝ) * ∫ u : ℝ, Real.exp (-a * Real.exp u) * Real.exp ((s.re / 2 + α) * u) := by
          let F : ℝ → ℝ := fun u => Real.exp (-a * Real.exp u) * Real.exp ((s.re / 2 + α) * u)
          have h1 := Measure.integral_comp_mul_left (g := fun u => F (u + x')) (-3 : ℝ)
          have h2 := MeasureTheory.integral_add_right_eq_self (μ := volume) F x'
          have habs : |(-3 : ℝ)⁻¹| = (1 / 3 : ℝ) := by norm_num
          rw [h2, habs, smul_eq_mul] at h1
          exact h1
        rw [hcomp]; ring
      simp_rw [hnorm_int]
      exact (integrable_exp_neg_mul_exp_mul_exp hb hs).const_mul _
  -- Check joint integrability of `f` from `g` via shear `(x, w) ↦ (x + w, w)`!
  -- Actually, compute `∫ x, ∫ w, f(x, w)` directly by swapping `f` using `hg_int` + translation!
  have hf_int : Integrable f (volume.prod volume) := by
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hg_sw : Integrable (g ∘ Prod.swap) (volume.prod volume) := hg_int.swap
    have hg_swap := (MeasureTheory.integrable_prod_iff hg_sw.aestronglyMeasurable).mp hg_sw
    have hf_sw : Integrable (f ∘ Prod.swap) (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff (hf_cont.comp continuous_swap).aestronglyMeasurable]
      have hfg : ∀ x w : ℝ, f (x, w) = g (x + w, w) := fun x w => by
        dsimp only [f, g]
        rw [show x + w - 3 * w = x - 2 * w by ring, show x + w - w = x by ring]
      constructor
      · filter_upwards [hg_swap.1] with w hw
        have : (fun x : ℝ => f (x, w)) = (fun x : ℝ => g (x + w, w)) := funext fun x => hfg x w
        change Integrable (fun x : ℝ => f (x, w)) volume
        rw [this]
        exact hw.comp_add_right w
      · refine hg_swap.2.congr (Eventually.of_forall fun w => ?_)
        change ∫ x : ℝ, ‖g (x, w)‖ = ∫ x : ℝ, ‖f (x, w)‖
        have : (fun x : ℝ => ‖f (x, w)‖) = (fun x : ℝ => ‖g (x + w, w)‖) :=
          funext fun x => congrArg norm (hfg x w)
        rw [this, MeasureTheory.integral_add_right_eq_self (μ := volume) (fun x' : ℝ => ‖g (x', w)‖) w]
    exact hf_sw.swap
  -- Now swap `x` and `w` on `f`, translate `x' = x + w`, swap back to `g`, and evaluate!
  have h1 : (∫ x : ℝ, (∫ w : ℝ,
      (Real.exp (-(a * Real.exp (x - 2 * w) + b * Real.exp (x + w))) : ℂ) *
        Complex.exp ((α : ℂ) * ((x - 2 * w : ℝ) : ℂ))) *
      Complex.exp ((3 * s / 2) * (x : ℂ))) =
      ∫ x : ℝ, ∫ w : ℝ, f (x, w) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [← MeasureTheory.integral_mul_const]
  rw [h1, MeasureTheory.integral_integral_swap hf_int]
  have h2 : (∫ w : ℝ, ∫ x : ℝ, f (x, w)) = ∫ w : ℝ, ∫ x' : ℝ, g (x', w) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have ht := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun x : ℝ => f (x, w)) (-w)
    rw [← ht]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only [f, g]
    rw [show x' + -w - 2 * w = x' - 3 * w by ring,
        show x' + -w + w = x' by ring,
        show x' + -w = x' - w by ring]
  rw [h2, ← MeasureTheory.integral_integral_swap hg_int]
  have h3 : ∀ x' : ℝ, (∫ w : ℝ, g (x', w)) =
      ((1 / 3 : ℝ) : ℂ) * (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ)) *
        ((Real.exp (-b * Real.exp x') : ℂ) * Complex.exp (s * (x' : ℂ))) := by
    intro x'
    simp_rw [hg_eq x']
    rw [MeasureTheory.integral_const_mul, hinner x']
    have hexp : Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)) *
          Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) = Complex.exp (s * (x' : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (Real.exp (-b * Real.exp x') : ℂ) * Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)) *
          (((1 / 3 : ℝ) : ℂ) * Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)) *
            (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ)))
        = ((1 / 3 : ℝ) : ℂ) * (a : ℂ) ^ (-(s / 2 + (α : ℂ))) * Complex.Gamma (s / 2 + (α : ℂ)) *
            ((Real.exp (-b * Real.exp x') : ℂ) *
              (Complex.exp ((3 * s / 2 + (α : ℂ)) * (x' : ℂ)) * Complex.exp (-(s / 2 + (α : ℂ)) * (x' : ℂ)))) := by
            ring
      _ = _ := by rw [hexp]
  simp_rw [h3]
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_exp_mul_cexp hb hs]
  ring


/-! ## Section 3: Lattice Quadratic Form Lower Bounds and Unit-Group Folding -/

/-- Elementary 3-term AM-GM: `a > 0, b > 0, 1 ≤ a * b^2 ⟹ 3 ≤ a + 2 * b`. -/
lemma three_le_add_two_mul_of_one_le_mul_sq {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) (h : 1 ≤ a * b ^ 2) :
    3 ≤ a + 2 * b := by
  have h1 : 0 ≤ (b - 1) ^ 2 * (2 * b + 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (a + 2 * b - 3) * b ^ 2 := by nlinarith
  have h3 : 0 ≤ a + 2 * b - 3 := nonneg_of_mul_nonneg_left h2 (sq_pos_of_pos hb)
  linarith

/-- For any nonzero `z : CubicInt` and any `x w : ℝ`,
    `cubicHeckeQuad (exp(x - 2w)) (exp(x + w)) z.a z.b z.c ≥ 3 * exp x`. -/
lemma cubicHeckeQuad_ge_three_mul_exp {z : CubicInt} (hz : z ≠ 0) (x w : ℝ) :
    3 * Real.exp x ≤ cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
  unfold cubicHeckeQuad
  rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
  have ha_pos : 0 < Real.exp (-2 * w) * sigmaReal z ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sigma0_ne_zero_of_ne_zero hz))
  have hb_pos : 0 < Real.exp w * sigma1NormSq z := by
    have hs1 : 0 < sigma1NormSq z := by
      unfold sigma1NormSq; exact Complex.normSq_pos.mpr (sigma1_ne_zero_of_ne_zero hz)
    exact mul_pos (Real.exp_pos _) hs1
  have hnorm_ge1 : (1 : ℝ) ≤ (z.norm : ℝ) ^ 2 := by
    have hne : z.norm ≠ 0 := by
      intro h0
      have hprod : sigmaReal z * sigma1NormSq z = 0 := by
        rw [← norm_eq_sigma0_mul_sigma1NormSq]; exact_mod_cast h0
      have hs1 : sigma1NormSq z ≠ 0 := (Complex.normSq_pos.mpr (sigma1_ne_zero_of_ne_zero hz)).ne'
      exact sigma0_ne_zero_of_ne_zero hz ((mul_eq_zero.mp hprod).resolve_right hs1)
    have hge1 : (1 : ℤ) ≤ z.norm ^ 2 := by
      have hpos : 0 < z.norm ^ 2 := sq_pos_of_ne_zero hne
      omega
    exact_mod_cast hge1
  have hprod_ge1 : 1 ≤ (Real.exp (-2 * w) * sigmaReal z ^ 2) * (Real.exp w * sigma1NormSq z) ^ 2 := by
    have hexp : Real.exp (-2 * w) * (Real.exp w) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      have h0 : -2 * w + (w + w) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hnsq : sigmaReal z ^ 2 * sigma1NormSq z ^ 2 = (z.norm : ℝ) ^ 2 := by
      rw [← mul_pow, ← norm_eq_sigma0_mul_sigma1NormSq]
    calc (Real.exp (-2 * w) * sigmaReal z ^ 2) * (Real.exp w * sigma1NormSq z) ^ 2
        = (Real.exp (-2 * w) * Real.exp w ^ 2) * (sigmaReal z ^ 2 * sigma1NormSq z ^ 2) := by ring
      _ = (z.norm : ℝ) ^ 2 := by rw [hexp, one_mul, hnsq]
      _ ≥ 1 := hnorm_ge1
  have hamgm := three_le_add_two_mul_of_one_le_mul_sq ha_pos hb_pos hprod_ge1
  have hfac : Real.exp (x - 2 * w) * sigmaReal z ^ 2 + 2 * Real.exp (x + w) * sigma1NormSq z =
      Real.exp x * (Real.exp (-2 * w) * sigmaReal z ^ 2 + 2 * (Real.exp w * sigma1NormSq z)) := by
    rw [show x - 2 * w = x + (-2 * w) by ring, Real.exp_add, Real.exp_add]; ring
  rw [hfac, mul_comm 3 (Real.exp x)]
  exact mul_le_mul_of_nonneg_left hamgm (Real.exp_pos x).le

/-- For any nonzero `(m1, m2, m3) ∈ ℤ^3`, `M ≥ 1`, and `x w : ℝ`,
    `cubicDualQuad (M^2 * exp(-x - 2w)) (M^2 * exp(-x + w)) m1 m2 m3 ≥ (1 / (12 * M^2)) * exp x`. -/
lemma cubicDualQuad_ge_inv_mul_exp {M : ℕ} (hM : 1 ≤ M) {m1 m2 m3 : ℤ}
    (hm : m1 ≠ 0 ∨ m2 ≠ 0 ∨ m3 ≠ 0) (x w : ℝ) :
    (1 / (12 * (M : ℝ) ^ 2)) * Real.exp x ≤
      cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-x - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-x + w))
        (m1 : ℝ) (m2 : ℝ) (m3 : ℝ) := by
  let z : CubicInt := ⟨2 * m1, m3, m2⟩
  have hz : z ≠ 0 := by
    intro h0
    have ha : 2 * m1 = 0 := congrArg CubicInt.a h0
    have hb : m3 = 0 := congrArg CubicInt.b h0
    have hc : m2 = 0 := congrArg CubicInt.c h0
    rcases hm with h | h | h <;> omega
  have hs0 : sigma0R ((m1 : ℝ) / 3) ((m3 : ℝ) / 6) ((m2 : ℝ) / 6) = (1 / 6 : ℝ) * sigmaReal z := by
    rw [← sigma0R_eq_sigma0]; unfold sigma0R; dsimp only [z]; push_cast; ring
  have hs1 : sigma1NormSqR ((m1 : ℝ) / 3) ((m3 : ℝ) / 6) ((m2 : ℝ) / 6) = (1 / 36 : ℝ) * sigma1NormSq z := by
    rw [← sigma1NormSqR_eq_sigma1NormSq]; unfold sigma1NormSqR; dsimp only [z]; push_cast; ring
  unfold cubicDualQuad
  rw [hs0, hs1]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : 1 / ((M : ℝ) ^ 2 * Real.exp (-x - 2 * w)) * ((1 / 6 : ℝ) * sigmaReal z) ^ 2 +
      2 / ((M : ℝ) ^ 2 * Real.exp (-x + w)) * ((1 / 36 : ℝ) * sigma1NormSq z) =
      (1 / (36 * (M : ℝ) ^ 2)) *
        cubicHeckeQuad (Real.exp (x - 2 * (-w))) (Real.exp (x + (-w))) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
    unfold cubicHeckeQuad
    rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
    have he1 : (Real.exp (-x - 2 * w))⁻¹ = Real.exp (x - 2 * (-w)) := by
      rw [← Real.exp_neg]; congr 1; ring
    have he2 : (Real.exp (-x + w))⁻¹ = Real.exp (x + (-w)) := by
      rw [← Real.exp_neg]; congr 1; ring
    simp only [div_eq_mul_inv, mul_inv_rev, he1, he2]
    ring
  rw [hrew]
  have hamgm := cubicHeckeQuad_ge_three_mul_exp hz x (-w)
  calc (1 / (12 * (M : ℝ) ^ 2)) * Real.exp x
      = (1 / (36 * (M : ℝ) ^ 2)) * (3 * Real.exp x) := by ring
    _ ≤ (1 / (36 * (M : ℝ) ^ 2)) *
          cubicHeckeQuad (Real.exp (x - 2 * (-w))) (Real.exp (x + (-w))) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)

/-- `tsum` over `ℤ` of `∫ w in Set.Ioc 0 L, f (w + n * L)` equals `∫ w : ℝ, f w` for `L > 0`
    and integrable `f : ℝ → ℂ`. -/
lemma tsum_int_integral_Ioc_eq_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∑' n : ℤ, ∫ w in Set.Ioc 0 L, f (w + (n : ℝ) * L) = ∫ w : ℝ, f w := by
  have hshift : ∀ n : ℤ, ∫ w in Set.Ioc 0 L, f (w + (n : ℝ) * L) =
      ∫ w in Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L), f w := by
    intro n
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have ht := MeasureTheory.integral_add_right_eq_self (μ := volume)
      ((Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L)).indicator f) ((n : ℝ) * L)
    rw [← ht]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Set.Ioc 0 L
    · have hw' : w + (n : ℝ) * L ∈ Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L) := by
        constructor <;> linarith [hw.1, hw.2]
      simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : w + (n : ℝ) * L ∉ Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L) := by
        intro h; apply hw; constructor <;> linarith [h.1, h.2]
      simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  simp_rw [hshift]
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℤ => Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L))) := by
    intro m n hmn
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : ((m : ℝ) + 1) * L ≤ (n : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hlt) hL.le
      linarith [hxm.2, hxn.1]
    · have h1 : ((n : ℝ) + 1) * L ≤ (m : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hgt) hL.le
      linarith [hxn.2, hxm.1]
  have hunion : (⋃ n : ℤ, Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈x / L⌉ - 1, ?_, ?_⟩
    · have hlt : (⌈x / L⌉ : ℝ) - 1 < x / L := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (x / L))
      have h1 : (((⌈x / L⌉ - 1 : ℤ) : ℝ)) * L < (x / L) * L := by
        push_cast; exact mul_lt_mul_of_pos_right hlt hL
      rwa [div_mul_cancel₀ x hL.ne'] at h1
    · have hle : x / L ≤ (⌈x / L⌉ : ℝ) := Int.le_ceil (x / L)
      have h1 : (x / L) * L ≤ (⌈x / L⌉ : ℝ) * L := mul_le_mul_of_nonneg_right hle hL.le
      rw [div_mul_cancel₀ x hL.ne'] at h1
      convert h1 using 2; push_cast; ring
  have hmeas : ∀ n : ℤ, MeasurableSet (Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L)) :=
    fun _ => measurableSet_Ioc
  have hint_un : IntegrableOn f (⋃ n : ℤ, Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L)) volume := by
    rw [hunion]; exact hf.integrableOn
  have hsum := MeasureTheory.hasSum_integral_iUnion hmeas hdisj hint_un
  rw [hunion, Measure.restrict_univ] at hsum
  exact hsum.tsum_eq

/-! ## Section 4: Theta Bounds, Dual Transformation, and Meromorphic/Holomorphic Continuation -/

/-- Monotonicity of `cubicHeckeQuad` in `(t1, t2)`. -/
lemma cubicHeckeQuad_mono {t1 t2 t1' t2' x1 x2 x3 : ℝ} (h1 : t1 ≤ t1') (h2 : t2 ≤ t2') :
    cubicHeckeQuad t1 t2 x1 x2 x3 ≤ cubicHeckeQuad t1' t2' x1 x2 x3 := by
  unfold cubicHeckeQuad
  have hs0 : 0 ≤ sigma0R x1 x2 x3 ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ sigma1NormSqR x1 x2 x3 := by
    unfold sigma1NormSqR; positivity
  nlinarith

/-- Diagonal lower bound for `cubicHeckeQuad`: for `0 < t ≤ min t1 t2`,
    `3 * t * (x1^2 + x2^2 + x3^2) ≤ cubicHeckeQuad t1 t2 x1 x2 x3`. -/
lemma cubicHeckeQuad_diag_ge {t t1 t2 : ℝ} (ht : 0 < t) (h1 : t ≤ t1) (h2 : t ≤ t2)
    (x1 x2 x3 : ℝ) :
    3 * t * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤ cubicHeckeQuad t1 t2 x1 x2 x3 := by
  have hmono := cubicHeckeQuad_mono h1 h2 (x1 := x1) (x2 := x2) (x3 := x3)
  have hdiag : cubicHeckeQuad t t x1 x2 x3 =
      3 * t * (x1 ^ 2 + cbrt2 ^ 2 * x2 ^ 2 + cbrt2 ^ 4 * x3 ^ 2) := by
    rw [cubicHeckeQuad_eq_choleskyQuad3 ht ht]
    unfold choleskyQuad3
    have htne : (3 * t : ℝ) ≠ 0 := by linarith
    field_simp [htne]
    ring
  have hc1 : (1 : ℝ) ≤ cbrt2 := by
    have h3 : (1 : ℝ) ^ 3 ≤ cbrt2 ^ 3 := by rw [cbrt2_pow_three]; norm_num
    nlinarith [cbrt2_pos, sq_nonneg (cbrt2 - 1)]
  have hc2 : (1 : ℝ) ≤ cbrt2 ^ 2 := by nlinarith
  have hc4 : (1 : ℝ) ≤ cbrt2 ^ 4 := by nlinarith
  have hge : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ x1 ^ 2 + cbrt2 ^ 2 * x2 ^ 2 + cbrt2 ^ 4 * x3 ^ 2 := by
    nlinarith [sq_nonneg x2, sq_nonneg x3]
  linarith [mul_le_mul_of_nonneg_left hge (by linarith : 0 ≤ 3 * t)]

/-- Monotonicity of `cubicDualQuad` in `(t1, t2)` (antitone). -/
lemma cubicDualQuad_antitone {t1 t2 t1' t2' y1 y2 y3 : ℝ}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (h1 : t1 ≤ t1') (h2 : t2 ≤ t2') :
    cubicDualQuad t1' t2' y1 y2 y3 ≤ cubicDualQuad t1 t2 y1 y2 y3 := by
  unfold cubicDualQuad
  have hs0 : 0 ≤ sigma0R (y1 / 3) (y3 / 6) (y2 / 6) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ sigma1NormSqR (y1 / 3) (y3 / 6) (y2 / 6) := by
    unfold sigma1NormSqR; positivity
  have hi1 : 1 / t1' ≤ 1 / t1 := one_div_le_one_div_of_le ht1 h1
  have hi2 : 2 / t2' ≤ 2 / t2 := div_le_div_of_nonneg_left (by norm_num) ht2 h2
  nlinarith

/-- Diagonal lower bound for `cubicDualQuad`: for `0 < t1 ≤ T` and `0 < t2 ≤ T`,
    `(1 / (12 * T)) * (y1^2 + y2^2 + y3^2) ≤ cubicDualQuad t1 t2 y1 y2 y3`. -/
lemma cubicDualQuad_diag_ge {T t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (h1 : t1 ≤ T) (h2 : t2 ≤ T) (y1 y2 y3 : ℝ) :
    (1 / (12 * T)) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ≤ cubicDualQuad t1 t2 y1 y2 y3 := by
  have hT : 0 < T := lt_of_lt_of_le ht1 h1
  have hanti := cubicDualQuad_antitone ht1 ht2 h1 h2 (y1 := y1) (y2 := y2) (y3 := y3)
  have hdiag : cubicDualQuad T T y1 y2 y3 =
      (1 / (3 * T)) * (y1 ^ 2 + y2 ^ 2 / cbrt2 ^ 2 + y3 ^ 2 / cbrt2 ^ 4) := by
    rw [cubicDualQuad_eq_choleskyDualQuad3 hT hT]
    unfold choleskyDualQuad3
    have hTne : T ≠ 0 := hT.ne'
    have hcne : cbrt2 ≠ 0 := cbrt2_pos.ne'
    field_simp [hTne, hcne]
    ring
  have hc_le : cbrt2 ≤ 2 := by
    have h3 : cbrt2 ^ 3 ≤ (2 : ℝ) ^ 3 := by rw [cbrt2_pow_three]; norm_num
    nlinarith [cbrt2_pos, sq_nonneg (cbrt2 - 2)]
  have hc4_le : cbrt2 ^ 4 ≤ 4 := by
    have h4 : cbrt2 ^ 4 = 2 * cbrt2 := by
      calc cbrt2 ^ 4 = cbrt2 ^ 3 * cbrt2 := by ring
        _ = 2 * cbrt2 := by rw [cbrt2_pow_three]
    linarith
  have hc2_le : cbrt2 ^ 2 ≤ 4 := by nlinarith [cbrt2_pos]
  have h14 : (1 / 4 : ℝ) ≤ 1 / cbrt2 ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos cbrt2_pos) hc2_le
  have h14' : (1 / 4 : ℝ) ≤ 1 / cbrt2 ^ 4 := one_div_le_one_div_of_le (pow_pos cbrt2_pos 4) hc4_le
  have hge : (1 / 4 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ≤
      y1 ^ 2 + y2 ^ 2 / cbrt2 ^ 2 + y3 ^ 2 / cbrt2 ^ 4 := by
    have h2 : (1 / 4 : ℝ) * y2 ^ 2 ≤ y2 ^ 2 / cbrt2 ^ 2 := by
      rw [show y2 ^ 2 / cbrt2 ^ 2 = (1 / cbrt2 ^ 2) * y2 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h14 (sq_nonneg y2)
    have h3 : (1 / 4 : ℝ) * y3 ^ 2 ≤ y3 ^ 2 / cbrt2 ^ 4 := by
      rw [show y3 ^ 2 / cbrt2 ^ 4 = (1 / cbrt2 ^ 4) * y3 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h14' (sq_nonneg y3)
    nlinarith [sq_nonneg y1]
  have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (3 * T))
  have hconst : (1 / (3 * T)) * ((1 / 4 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) =
      (1 / (12 * T)) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by ring
  linarith

/-- Summability of `exp(-c * (a^2 + b^2 + c^2))` over `CubicInt`. -/
lemma summable_rexp_cubicInt_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun z : CubicInt => Real.exp (-c * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := summable_rexp_neg_mul_sq_int hc
  have h2 : Summable (fun p : ℤ × ℤ => Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) := by
    refine (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr ⟨?_, ?_⟩
    · intro a; exact h1.mul_left (Real.exp (-c * (a : ℝ) ^ 2))
    · simp_rw [tsum_mul_left]; exact h1.mul_right _
  have h3 : Summable (fun t : ℤ × (ℤ × ℤ) =>
      Real.exp (-c * (t.1 : ℝ) ^ 2) * (Real.exp (-c * (t.2.1 : ℝ) ^ 2) * Real.exp (-c * (t.2.2 : ℝ) ^ 2))) := by
    refine (summable_prod_of_nonneg (fun _ =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).mpr ⟨?_, ?_⟩
    · intro a; exact h2.mul_left (Real.exp (-c * (a : ℝ) ^ 2))
    · simp_rw [tsum_mul_left]; exact h1.mul_right _
  have hinj : Function.Injective (fun z : CubicInt => (z.a, (z.b, z.c))) := by
    intro z1 z2 h
    rcases z1 with ⟨a1, b1, c1⟩; rcases z2 with ⟨a2, b2, c2⟩
    injection h with ha hbc; injection hbc with hb hc; subst_vars; rfl
  have h4 := h3.comp_injective hinj
  refine h4.congr fun z => ?_
  dsimp only [Function.comp_apply]
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Summability of `exp(-c * cubicHeckeQuad t1 t2 z.a z.b z.c)` over `CubicInt` for `c, t1, t2 > 0`. -/
lemma summable_rexp_cubicHeckeQuad {c t1 t2 : ℝ} (hc : 0 < c) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    Summable (fun z : CubicInt => Real.exp (-c * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by
  set t := min t1 t2
  have ht : 0 < t := lt_min ht1 ht2
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun z => ?_)
    (summable_rexp_cubicInt_sq (c := c * (3 * t)) (by positivity))
  apply Real.exp_le_exp.mpr
  have hge := cubicHeckeQuad_diag_ge ht (min_le_left t1 t2) (min_le_right t1 t2) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)
  nlinarith

/-- Nonzero-lattice ray-class theta function on `K = Q(2^(1/3))`:
    `rayThetaNZ χ x w = ∑'_{z ≠ 0} χ(z) exp(-π * Q_{exp(x-2w), exp(x+w)}(z))`. -/
noncomputable def rayThetaNZ {M : ℕ} (χ : RayChar M) (x w : ℝ) : ℂ :=
  ∑' z : CubicInt, if z = 0 then (0 : ℂ) else
    χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
      (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)

/-- Uniform doubly-exponential decay of `rayThetaNZ χ x w` for `x > 0` and `w ∈ (0, log eps0]`. -/
lemma exists_rayThetaNZ_pos_bound {M : ℕ} (χ : RayChar M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w : ℝ, 0 < x → w ∈ Set.Ioc 0 (Real.log eps0) →
      ‖rayThetaNZ χ x w‖ ≤ C * Real.exp (-(3 * Real.pi / 2) * Real.exp x) := by
  set t0 : ℝ := eps0 ^ (-2 : ℤ)
  have ht0 : 0 < t0 := zpow_pos eps0_pos (-2)
  set C : ℝ := ∑' z : CubicInt,
    Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))
  have hsumC : Summable (fun z : CubicInt =>
      Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) := by
    have h := summable_rexp_cubicInt_sq (c := (Real.pi / 2) * (3 * t0)) (by positivity)
    refine h.congr fun z => by congr 1; ring
  refine ⟨C, tsum_nonneg (fun _ => (Real.exp_pos _).le), fun x w hx hw => ?_⟩
  have ht1 : t0 ≤ Real.exp (x - 2 * w) := by
    have hlog : -2 * Real.log eps0 ≤ x - 2 * w := by linarith [hw.2]
    have h1 := Real.exp_le_exp.mpr hlog
    have h2 : Real.exp (-2 * Real.log eps0) = t0 := by
      have : -2 * Real.log eps0 = ((-2 : ℤ) : ℝ) * Real.log eps0 := by push_cast; ring
      rw [this, mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
    linarith
  have ht2 : t0 ≤ Real.exp (x + w) := by
    have hle1 : t0 ≤ 1 := by
      show eps0 ^ (-2 : ℤ) ≤ 1
      rw [zpow_neg, zpow_ofNat, inv_le_one₀ (pow_pos eps0_pos 2)]
      nlinarith [eps0_gt_one]
    have hge1 : 1 ≤ Real.exp (x + w) := Real.one_le_exp (by linarith [hw.1])
    linarith
  have hbound : ∀ z : CubicInt,
      ‖if z = 0 then (0 : ℂ) else
        χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ ≤
      Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) *
        Real.exp (-(3 * Real.pi / 2) * Real.exp x) := by
    intro z
    split_ifs with hz
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hchi : ‖χ.val z‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime z.norm.natAbs M
        · rw [χ.norm_eq_one_of_coprime z hcop]
        · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
      have hq1 := cubicHeckeQuad_ge_three_mul_exp hz x w
      have hq2 := cubicHeckeQuad_diag_ge ht0 ht1 ht2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)
      have hexp : Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) ≤
          Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) *
            Real.exp (-(3 * Real.pi / 2) * Real.exp x) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      calc ‖χ.val z‖ * Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))
          ≤ 1 * Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) :=
            mul_le_mul_of_nonneg_right hchi (Real.exp_pos _).le
        _ = Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) := one_mul _
        _ ≤ _ := hexp
  have hsum_rhs : Summable (fun z : CubicInt =>
      Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) *
        Real.exp (-(3 * Real.pi / 2) * Real.exp x)) := hsumC.mul_right _
  calc ‖rayThetaNZ χ x w‖
      ≤ ∑' z : CubicInt, ‖if z = 0 then (0 : ℂ) else
          χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_rhs)
    _ ≤ ∑' z : CubicInt,
          Real.exp (-(Real.pi / 2) * (3 * t0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) *
            Real.exp (-(3 * Real.pi / 2) * Real.exp x) :=
        Summable.tsum_le_tsum hbound
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_rhs) hsum_rhs
    _ = C * Real.exp (-(3 * Real.pi / 2) * Real.exp x) := tsum_mul_right

/-- For `M = 1`, `rayThetaNZ (RayChar.trivial 1) x w = heckeThetaCubic (exp(x-2w)) (exp(x+w)) 0 0 0 0 0 0 - 1`. -/
lemma rayThetaNZ_trivial_one_eq (x w : ℝ) :
    rayThetaNZ (RayChar.trivial 1) x w =
      heckeThetaCubic (Real.exp (x - 2 * w)) (Real.exp (x + w)) 0 0 0 0 0 0 - 1 := by
  have ht1 : 0 < Real.exp (x - 2 * w) := Real.exp_pos _
  have ht2 : 0 < Real.exp (x + w) := Real.exp_pos _
  let G : CubicInt → ℂ := fun z =>
    (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
      (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)
  have hsum : Summable G := by
    rw [← summable_norm_iff]
    refine (summable_rexp_cubicHeckeQuad Real.pi_pos ht1 ht2).congr fun z => ?_
    dsimp only [G]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hG0 : G 0 = 1 := by
    dsimp only [G]
    have ha0 : (0 : CubicInt).a = 0 := rfl
    have hb0 : (0 : CubicInt).b = 0 := rfl
    have hc0 : (0 : CubicInt).c = 0 := rfl
    have hq0 : cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) 0 0 0 = 0 := by
      unfold cubicHeckeQuad sigma0R sigma1NormSqR; ring
    rw [ha0, hb0, hc0, Int.cast_zero, hq0, mul_zero, Real.exp_zero, Complex.ofReal_one]
  have hray_eq : rayThetaNZ (RayChar.trivial 1) x w = (∑' z : CubicInt, G z) - 1 := by
    have hray : rayThetaNZ (RayChar.trivial 1) x w = ∑' z : CubicInt, if z = 0 then (0 : ℂ) else G z := by
      unfold rayThetaNZ
      refine tsum_congr fun z => ?_
      have htriv : (RayChar.trivial 1).val z = 1 := by unfold RayChar.trivial; simp
      split_ifs <;> simp [htriv, G]
    rw [hray, eq_sub_iff_add_eq, ← hG0, add_comm]
    exact (hsum.tsum_eq_add_tsum_ite (0 : CubicInt)).symm
  rw [hray_eq]
  congr 1
  let φ : ℤ × ℤ × ℤ → CubicInt := fun t => ⟨t.2.2, t.2.1, t.1⟩
  have hφ_inj : Function.Injective φ := by
    intro t1 t2 h
    rcases t1 with ⟨c1, b1, a1⟩; rcases t2 with ⟨c2, b2, a2⟩
    have ha : a1 = a2 := congrArg CubicInt.a h
    have hb : b1 = b2 := congrArg CubicInt.b h
    have hc : c1 = c2 := congrArg CubicInt.c h
    subst_vars; rfl
  have hsum3 : Summable (fun t : ℤ × ℤ × ℤ => G (φ t)) := hsum.comp_injective hφ_inj
  have h1 : (∑' z : CubicInt, G z) = ∑' t : ℤ × ℤ × ℤ, G (φ t) := by
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun t => φ t.1) ?_ ?_ ?_
    · intro ⟨t1, _⟩ ⟨t2, _⟩ h; exact Subtype.ext (hφ_inj h)
    · intro z hz
      exact ⟨⟨(z.c, z.b, z.a), by rcases z with ⟨a, b, c⟩; exact hz⟩, by rcases z with ⟨a, b, c⟩; rfl⟩
    · intro ⟨t, _⟩; rfl
  rw [h1, hsum3.tsum_prod]
  unfold heckeThetaCubic
  refine tsum_congr fun n3 => ?_
  have hsum23 : Summable (fun p : ℤ × ℤ => G (φ (n3, p))) :=
    hsum3.comp_injective (fun p1 p2 h => by simpa using h)
  rw [hsum23.tsum_prod]
  refine tsum_congr fun n2 => tsum_congr fun n1 => ?_
  dsimp only [G, φ]
  simp only [add_zero, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- Homogeneity of `cubicHeckeQuad`: scaling `(t1, t2)` by `M^2` and `(x1, x2, x3)` by `1/M`
    preserves `cubicHeckeQuad`. -/
lemma cubicHeckeQuad_scale_M {M : ℕ} (hM : 1 ≤ M) (t1 t2 x1 x2 x3 : ℝ) :
    cubicHeckeQuad ((M : ℝ) ^ 2 * t1) ((M : ℝ) ^ 2 * t2) (x1 / (M : ℝ)) (x2 / (M : ℝ)) (x3 / (M : ℝ)) =
      cubicHeckeQuad t1 t2 x1 x2 x3 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold cubicHeckeQuad sigma0R sigma1NormSqR
  field_simp [hMne]

/-- For any nontrivial `χ : RayChar M` (`M ≥ 1`), `rayThetaNZ χ x w` is the weighted sum of
    shifted `heckeThetaCubic` over `r ∈ cubicUnitResidues M`. -/
lemma rayThetaNZ_nontrivial_eq_sum {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M} (hnt : χ.isNontrivial)
    (x w : ℝ) :
    rayThetaNZ χ x w =
      ∑ r ∈ cubicUnitResidues M, χ.val r *
        heckeThetaCubic ((M : ℝ) ^ 2 * Real.exp (x - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (x + w))
          ((r.a : ℝ) / (M : ℝ)) ((r.b : ℝ) / (M : ℝ)) ((r.c : ℝ) / (M : ℝ)) 0 0 0 := by
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hM1 : M = 1 := by omega
    subst hM1
    rcases hnt with ⟨r, _, hne⟩
    have hc : cubicCongr 1 r 1 := ⟨by omega, by omega, by omega⟩
    exact hne (by rw [χ.periodic r 1 hc, χ.map_one])
  have hchi0 : χ.val 0 = 0 := by
    apply χ.eq_zero_of_not_coprime 0
    have h0 : (0 : CubicInt).norm.natAbs = 0 := by unfold CubicInt.norm; simp
    rw [h0, Nat.coprime_zero_left]; omega
  have ht1 : 0 < Real.exp (x - 2 * w) := Real.exp_pos _
  have ht2 : 0 < Real.exp (x + w) := Real.exp_pos _
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hsum_all : Summable (fun z : CubicInt =>
      χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) := by
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
      (summable_rexp_cubicHeckeQuad Real.pi_pos ht1 ht2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hchi : ‖χ.val z‖ ≤ 1 := by
      by_cases hcop : Nat.Coprime z.norm.natAbs M
      · rw [χ.norm_eq_one_of_coprime z hcop]
      · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
    calc ‖χ.val z‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hchi (Real.exp_pos _).le
      _ = _ := one_mul _
  -- Drop `if z = 0 then 0 else ...` since `χ.val 0 = 0`.
  have hdrop : rayThetaNZ χ x w = ∑' z : CubicInt,
      χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ) := by
    unfold rayThetaNZ
    refine tsum_congr fun z => ?_
    split_ifs with hz
    · subst hz; rw [hchi0, zero_mul]
    · rfl
  rw [hdrop]
  -- Partition `z` by `cubicMod M z ∈ cubicUnitResidues M`.
  have hpart : ∀ z : CubicInt,
      χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ) =
      ∑ r ∈ cubicUnitResidues M, if cubicMod M z = r then
        χ.val r * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ) else 0 := by
    intro z
    have hcop_iff : ∀ u v : CubicInt, cubicCongr M u v →
        (Nat.Coprime u.norm.natAbs M ↔ Nat.Coprime v.norm.natAbs M) := fun u v huv => by
      have hnm : (M : ℤ) ∣ u.norm - v.norm := by
        rcases huv with ⟨ha, hb, hc⟩
        rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩; rcases hc with ⟨kc, hkc⟩
        have hua : u.a = v.a + (M : ℤ) * ka := by linarith
        have hub : u.b = v.b + (M : ℤ) * kb := by linarith
        have huc : u.c = v.c + (M : ℤ) * kc := by linarith
        unfold CubicInt.norm
        rw [hua, hub, huc]
        refine ⟨ka * (3 * v.a ^ 2 + 3 * v.a * (M : ℤ) * ka + (M : ℤ) ^ 2 * ka ^ 2) +
            2 * kb * (3 * v.b ^ 2 + 3 * v.b * (M : ℤ) * kb + (M : ℤ) ^ 2 * kb ^ 2) +
            4 * kc * (3 * v.c ^ 2 + 3 * v.c * (M : ℤ) * kc + (M : ℤ) ^ 2 * kc ^ 2) -
            6 * (ka * v.b * v.c + v.a * kb * v.c + v.a * v.b * kc +
              (M : ℤ) * (ka * kb * v.c + ka * v.b * kc + v.a * kb * kc) +
              (M : ℤ) ^ 2 * ka * kb * kc), ?_⟩
        ring
      have hgcd : Int.gcd u.norm (M : ℤ) = Int.gcd v.norm (M : ℤ) := by
        rcases hnm with ⟨k, hk⟩
        have heq : u.norm = v.norm + k * (M : ℤ) := by linarith
        rw [Int.gcd_comm, heq, Int.gcd_add_mul_right_right, Int.gcd_comm]
      change Nat.Coprime (Int.natAbs u.norm) M ↔ Nat.Coprime (Int.natAbs v.norm) M
      unfold Nat.Coprime
      have hu : Nat.gcd u.norm.natAbs M = Int.gcd u.norm (M : ℤ) := rfl
      have hv : Nat.gcd v.norm.natAbs M = Int.gcd v.norm (M : ℤ) := rfl
      rw [hu, hv, hgcd]
    by_cases hcop : Nat.Coprime z.norm.natAbs M
    · have hmem : cubicMod M z ∈ cubicUnitResidues M := by
        rw [cubicUnitResidues, Finset.mem_filter]
        refine ⟨cubicMod_mem_cubicResidueFinset hM z, ?_⟩
        exact (hcop_iff z (cubicMod M z) (cubicCongr_cubicMod z)).mp hcop
      rw [Finset.sum_ite_eq (cubicUnitResidues M) (cubicMod M z)]
      simp only [hmem, ↓reduceIte]
      rw [χ.periodic z (cubicMod M z) (cubicCongr_cubicMod z)]
    · rw [χ.eq_zero_of_not_coprime z hcop, zero_mul]
      symm; apply Finset.sum_eq_zero
      intro r hr
      split_ifs with heq
      · exfalso
        have hrcop : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
        have hzc := cubicCongr_cubicMod (M := M) z
        rw [heq] at hzc
        exact hcop ((hcop_iff z r hzc).mpr hrcop)
      · rfl
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum (fun r _ => by
    refine hsum_all.norm.of_norm_bounded_eventually (Eventually.of_forall fun z => ?_)
    split_ifs with heq
    · rw [← heq, ← χ.periodic z (cubicMod M z) (cubicCongr_cubicMod z)]
    · rw [norm_zero]; exact norm_nonneg _)]
  refine Finset.sum_congr rfl fun r hr => ?_
  -- Reindex `{z | cubicMod M z = r}` by `(n3, n2, n1) ∈ ℤ^3` via `z = ⟨M*n1 + r.a, M*n2 + r.b, M*n3 + r.c⟩`.
  have hrmem : r ∈ cubicResidueFinset M := (Finset.mem_filter.mp hr).1
  rw [mem_cubicResidueFinset_iff] at hrmem
  let φ : ℤ × ℤ × ℤ → CubicInt := fun t =>
    ⟨(M : ℤ) * t.2.2 + r.a, (M : ℤ) * t.2.1 + r.b, (M : ℤ) * t.1 + r.c⟩
  have hφ_inj : Function.Injective φ := by
    intro t1 t2 h
    have ha : (M : ℤ) * t1.2.2 + r.a = (M : ℤ) * t2.2.2 + r.a := congrArg CubicInt.a h
    have hb : (M : ℤ) * t1.2.1 + r.b = (M : ℤ) * t2.2.1 + r.b := congrArg CubicInt.b h
    have hc : (M : ℤ) * t1.1 + r.c = (M : ℤ) * t2.1 + r.c := congrArg CubicInt.c h
    have hM0 : (M : ℤ) ≠ 0 := by omega
    rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
    have : c1 = c2 := mul_left_cancel₀ hM0 (by linarith)
    have : b1 = b2 := mul_left_cancel₀ hM0 (by linarith)
    have : a1 = a2 := mul_left_cancel₀ hM0 (by linarith)
    subst_vars; rfl
  have hφ_mod : ∀ t : ℤ × ℤ × ℤ, cubicMod M (φ t) = r := by
    intro t
    rcases r with ⟨ra, rb, rc⟩
    dsimp only [cubicMod, φ] at hrmem ⊢
    congr 1
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrmem.1.1 hrmem.1.2]
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrmem.2.1.1 hrmem.2.1.2]
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrmem.2.2.1 hrmem.2.2.2]
  have hφ_surj : ∀ z : CubicInt, cubicMod M z = r → ∃ t : ℤ × ℤ × ℤ, φ t = z := by
    intro z hz
    refine ⟨(z.c / (M : ℤ), z.b / (M : ℤ), z.a / (M : ℤ)), ?_⟩
    have ha : z.a % (M : ℤ) = r.a := congrArg CubicInt.a hz
    have hb : z.b % (M : ℤ) = r.b := congrArg CubicInt.b hz
    have hc : z.c % (M : ℤ) = r.c := congrArg CubicInt.c hz
    rcases z with ⟨za, zb, zc⟩
    dsimp only [φ] at ha hb hc ⊢
    congr 1
    · rw [← ha]; linarith [Int.emod_add_mul_ediv za (M : ℤ)]
    · rw [← hb]; linarith [Int.emod_add_mul_ediv zb (M : ℤ)]
    · rw [← hc]; linarith [Int.emod_add_mul_ediv zc (M : ℤ)]
  have htsum_eq : (∑' z : CubicInt, if cubicMod M z = r then
        χ.val r * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ) else 0) =
      ∑' t : ℤ × ℤ × ℤ,
        χ.val r * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          ((φ t).a : ℝ) ((φ t).b : ℝ) ((φ t).c : ℝ)) : ℂ) := by
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun t => φ t.1) ?_ ?_ ?_
    · intro ⟨t1, _⟩ ⟨t2, _⟩ h; exact Subtype.ext (hφ_inj h)
    · intro z hz
      simp only [Function.mem_support, ne_eq] at hz
      have hmod : cubicMod M z = r := by by_contra hne; simp [hne] at hz
      obtain ⟨t, ht⟩ := hφ_surj z hmod
      refine ⟨⟨t, ?_⟩, ht⟩
      simp only [Function.mem_support, ne_eq]
      rw [← ht, hφ_mod t] at hz; simp only [↓reduceIte] at hz; exact hz
    · intro ⟨t, _⟩; simp [hφ_mod t]
  rw [htsum_eq, tsum_mul_left]
  congr 1
  have hsum_t : Summable (fun t : ℤ × ℤ × ℤ =>
      (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        ((φ t).a : ℝ) ((φ t).b : ℝ) ((φ t).c : ℝ)) : ℂ)) := by
    rw [← summable_norm_iff]
    have hbase := (summable_rexp_cubicHeckeQuad Real.pi_pos ht1 ht2).comp_injective hφ_inj
    refine hbase.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hsum_t.tsum_prod]
  unfold heckeThetaCubic
  refine tsum_congr fun n3 => ?_
  have hsum_23 : Summable (fun p : ℤ × ℤ =>
      (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        ((φ (n3, p)).a : ℝ) ((φ (n3, p)).b : ℝ) ((φ (n3, p)).c : ℝ)) : ℂ)) :=
    hsum_t.comp_injective (fun p1 p2 h => by simpa using h)
  rw [hsum_23.tsum_prod]
  refine tsum_congr fun n2 => tsum_congr fun n1 => ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero]
  rw [Complex.ofReal_exp]
  congr 1
  have hq : cubicHeckeQuad ((M : ℝ) ^ 2 * Real.exp (x - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (x + w))
        ((n1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((n2 : ℝ) + (r.b : ℝ) / (M : ℝ)) ((n3 : ℝ) + (r.c : ℝ) / (M : ℝ)) =
      cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        ((φ (n3, n2, n1)).a : ℝ) ((φ (n3, n2, n1)).b : ℝ) ((φ (n3, n2, n1)).c : ℝ) := by
    have h1 : (n1 : ℝ) + (r.a : ℝ) / (M : ℝ) = ((φ (n3, n2, n1)).a : ℝ) / (M : ℝ) := by
      dsimp only [φ]; push_cast; field_simp [hMne]
    have h2 : (n2 : ℝ) + (r.b : ℝ) / (M : ℝ) = ((φ (n3, n2, n1)).b : ℝ) / (M : ℝ) := by
      dsimp only [φ]; push_cast; field_simp [hMne]
    have h3 : (n3 : ℝ) + (r.c : ℝ) / (M : ℝ) = ((φ (n3, n2, n1)).c : ℝ) / (M : ℝ) := by
      dsimp only [φ]; push_cast; field_simp [hMne]
    rw [h1, h2, h3, cubicHeckeQuad_scale_M hM]
  rw [hq]; push_cast; ring

/-- Summability of `exp(-c * (t.1^2 + t.2.1^2 + t.2.2^2))` over `ℤ × ℤ × ℤ`. -/
lemma summable_rexp_triple_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun t : ℤ × ℤ × ℤ =>
      Real.exp (-c * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2))) := by
  have hbase := summable_rexp_cubicInt_sq hc
  let φ : ℤ × ℤ × ℤ → CubicInt := fun t => ⟨t.2.2, t.2.1, t.1⟩
  have hφ_inj : Function.Injective φ := by
    intro t1 t2 h
    rcases t1 with ⟨c1, b1, a1⟩; rcases t2 with ⟨c2, b2, a2⟩
    have ha : a1 = a2 := congrArg CubicInt.a h
    have hb : b1 = b2 := congrArg CubicInt.b h
    have hc' : c1 = c2 := congrArg CubicInt.c h
    subst_vars; rfl
  exact (hbase.comp_injective hφ_inj).congr fun _ => rfl

/-- Dual theta tail (excluding `m = (0, 0, 0)`) at `(-u, w)`. -/
noncomputable def dualThetaTail (M : ℕ) (r : CubicInt) (u w : ℝ) : ℂ :=
  ∑' t : ℤ × ℤ × ℤ, if t = (0, 0, 0) then (0 : ℂ) else
    Complex.exp (-(Real.pi : ℂ) *
        (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
          (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
          (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
          (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)))

/-- Dual transformation of `heckeThetaCubic` at `(-u, w)`. -/
lemma heckeThetaCubic_neg_eq_dual {M : ℕ} (hM : 1 ≤ M) (r : CubicInt) (u w : ℝ) :
    heckeThetaCubic ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
        ((r.a : ℝ) / (M : ℝ)) ((r.b : ℝ) / (M : ℝ)) ((r.c : ℝ) / (M : ℝ)) 0 0 0 =
      ((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) *
        (1 + dualThetaTail M r u w) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 0 < (M : ℝ) ^ 2 * Real.exp (-u - 2 * w) := by positivity
  have ht2 : 0 < (M : ℝ) ^ 2 * Real.exp (-u + w) := by positivity
  rw [heckeThetaCubic_transform ht1 ht2]
  -- Simplify the prefactor: `1 / (√108 * √t1 * t2) = (1 / (√108 * M^3)) * exp(3*u/2)`.
  have hpref : (1 / (Real.sqrt 108 * Real.sqrt ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) *
        ((M : ℝ) ^ 2 * Real.exp (-u + w))) : ℝ) =
      (1 / (Real.sqrt 108 * (M : ℝ) ^ 3)) * Real.exp (3 * u / 2) := by
    have hsqrt_t1 : Real.sqrt ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) =
        (M : ℝ) * Real.exp ((-u - 2 * w) / 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le, ← Real.exp_half]
    rw [hsqrt_t1]
    have hexp : Real.exp ((-u - 2 * w) / 2) * Real.exp (-u + w) = Real.exp (-(3 * u / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : Real.sqrt 108 * ((M : ℝ) * Real.exp ((-u - 2 * w) / 2)) * ((M : ℝ) ^ 2 * Real.exp (-u + w)) =
        (Real.sqrt 108 * (M : ℝ) ^ 3) * Real.exp (-(3 * u / 2)) := by
      calc Real.sqrt 108 * ((M : ℝ) * Real.exp ((-u - 2 * w) / 2)) * ((M : ℝ) ^ 2 * Real.exp (-u + w))
          = (Real.sqrt 108 * (M : ℝ) ^ 3) * (Real.exp ((-u - 2 * w) / 2) * Real.exp (-u + w)) := by ring
        _ = _ := by rw [hexp]
    rw [hmul, one_div, mul_inv_rev, ← Real.exp_neg, neg_neg, ← one_div, mul_comm]
  rw [hpref, Complex.ofReal_mul]
  congr 1
  -- Collapse the iterated 3D dual sum into `1 + dualThetaTail M r u w`.
  let G : ℤ × ℤ × ℤ → ℂ := fun t =>
    Complex.exp (-(Real.pi : ℂ) *
        (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
          (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
          (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
          (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)))
  have hsumG : Summable G := by
    rw [← summable_norm_iff]
    set T := max ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
    have hT : 0 < T := lt_of_lt_of_le ht1 (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
      (summable_rexp_triple_sq (c := Real.pi * (1 / (12 * T))) (by positivity))
    dsimp only [G]
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) *
          (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
            (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
            (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ))).re =
        -Real.pi * cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
          (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) := by
      have hphase : ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
          (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
          (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)) =
          (((r.a : ℝ) / (M : ℝ) * (t.2.2 : ℝ) + (r.b : ℝ) / (M : ℝ) * (t.2.1 : ℝ) +
            (r.c : ℝ) / (M : ℝ) * (t.1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hphase]
      simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hge := cubicDualQuad_diag_ge ht1 ht2 (le_max_left _ _) (le_max_right _ _)
      (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ)
    nlinarith [Real.pi_pos]
  have hiter : (∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ,
      Complex.exp (-(Real.pi : ℂ) *
          (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            ((m1 : ℝ) - 0) ((m2 : ℝ) - 0) ((m3 : ℝ) - 0) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (((m1 : ℝ) - 0 : ℝ) : ℂ) +
            (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (((m2 : ℝ) - 0 : ℝ) : ℂ) +
            (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (((m3 : ℝ) - 0 : ℝ) : ℂ)))) =
      ∑' t : ℤ × ℤ × ℤ, G t := by
    rw [hsumG.tsum_prod]
    refine tsum_congr fun m3 => ?_
    have hsum23 : Summable (fun p : ℤ × ℤ => G (m3, p)) :=
      hsumG.comp_injective (fun p1 p2 h => by simpa using h)
    rw [hsum23.tsum_prod]
    refine tsum_congr fun m2 => tsum_congr fun m1 => ?_
    dsimp only [G]
    simp only [sub_zero, Complex.ofReal_intCast]
  rw [hiter]
  have hG0 : G (0, 0, 0) = 1 := by
    dsimp only [G]
    have hq0 : cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w)) 0 0 0 = 0 := by
      unfold cubicDualQuad sigma0R sigma1NormSqR; ring
    simp only [Int.cast_zero, hq0, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero]
  have hadd := hsumG.tsum_eq_add_tsum_ite (0, 0, 0)
  rw [hG0] at hadd
  exact hadd

/-- Uniform doubly-exponential decay of `dualThetaTail M r u w` for `u > 0` and `w ∈ (0, log eps0]`. -/
lemma exists_dualThetaTail_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : CubicInt) (u w : ℝ), 0 < u → w ∈ Set.Ioc 0 (Real.log eps0) →
      ‖dualThetaTail M r u w‖ ≤ C * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set T : ℝ := (M : ℝ) ^ 2 * eps0
  have hT : 0 < T := mul_pos (sq_pos_of_pos hMpos) eps0_pos
  set c0 : ℝ := (Real.pi / 2) * (1 / (12 * T))
  have hc0 : 0 < c0 := by positivity
  set C : ℝ := ∑' t : ℤ × ℤ × ℤ, Real.exp (-c0 * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2))
  have hsumC : Summable (fun t : ℤ × ℤ × ℤ =>
      Real.exp (-c0 * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2))) :=
    summable_rexp_triple_sq hc0
  refine ⟨C, tsum_nonneg (fun _ => (Real.exp_pos _).le), fun r u w hu hw => ?_⟩
  have ht1_pos : 0 < (M : ℝ) ^ 2 * Real.exp (-u - 2 * w) := by positivity
  have ht2_pos : 0 < (M : ℝ) ^ 2 * Real.exp (-u + w) := by positivity
  have ht1_le : (M : ℝ) ^ 2 * Real.exp (-u - 2 * w) ≤ T := by
    have h1 : Real.exp (-u - 2 * w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
    have h2 : (1 : ℝ) ≤ eps0 := eps0_gt_one.le
    exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (sq_nonneg _)
  have ht2_le : (M : ℝ) ^ 2 * Real.exp (-u + w) ≤ T := by
    have h1 : Real.exp (-u + w) ≤ eps0 := by
      rw [← Real.exp_log eps0_pos]
      exact Real.exp_le_exp.mpr (by linarith [hw.2])
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hbound : ∀ t : ℤ × ℤ × ℤ,
      ‖if t = (0, 0, 0) then (0 : ℂ) else
        Complex.exp (-(Real.pi : ℂ) *
            (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
              (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
              (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
              (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)))‖ ≤
      Real.exp (-c0 * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2)) *
        Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
    intro t
    split_ifs with ht0
    · rw [norm_zero]; positivity
    · rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) *
            (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
              (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
              (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
              (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ))).re =
          -Real.pi * cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) := by
        have hphase : ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
            (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
            (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)) =
            (((r.a : ℝ) / (M : ℝ) * (t.2.2 : ℝ) + (r.b : ℝ) / (M : ℝ) * (t.2.1 : ℝ) +
              (r.c : ℝ) / (M : ℝ) * (t.1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hphase]
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hne : t.2.2 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.1 ≠ 0 := by
        rcases t with ⟨a, b, c⟩
        by_contra h
        push Not at h
        dsimp only at h; exact ht0 (by simp [h.1, h.2.1, h.2.2])
      have hq1 := cubicDualQuad_ge_inv_mul_exp hM hne u w
      have hq2 := cubicDualQuad_diag_ge ht1_pos ht2_pos ht1_le ht2_le (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ)
      have h24 : (Real.pi / 2) * ((1 / (12 * (M : ℝ) ^ 2)) * Real.exp u) =
          (Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u := by ring
      have hc0_eq : c0 = (Real.pi / 2) * (1 / (12 * T)) := rfl
      nlinarith [Real.pi_pos, h24, hc0_eq]
  have hsum_rhs : Summable (fun t : ℤ × ℤ × ℤ =>
      Real.exp (-c0 * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2)) *
        Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u)) := hsumC.mul_right _
  calc ‖dualThetaTail M r u w‖
      ≤ ∑' t : ℤ × ℤ × ℤ, ‖if t = (0, 0, 0) then (0 : ℂ) else
          Complex.exp (-(Real.pi : ℂ) *
              (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
                (t.2.2 : ℝ) (t.2.1 : ℝ) (t.1 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((((r.a : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) +
                (((r.b : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.2.1 : ℂ) +
                (((r.c : ℝ) / (M : ℝ) : ℝ) : ℂ) * (t.1 : ℂ)))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_rhs)
    _ ≤ ∑' t : ℤ × ℤ × ℤ,
          Real.exp (-c0 * ((t.2.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2)) *
            Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) :=
        Summable.tsum_le_tsum hbound
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_rhs) hsum_rhs
    _ = C * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := tsum_mul_right

/-- Dual identity for `rayThetaNZ (RayChar.trivial 1)` at `(-u, w)`. -/
lemma rayThetaNZ_trivial_one_neg (u w : ℝ) :
    rayThetaNZ (RayChar.trivial 1) (-u) w =
      ((1 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) - 1 +
        ((1 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) * dualThetaTail 1 0 u w := by
  rw [rayThetaNZ_trivial_one_eq]
  have h := heckeThetaCubic_neg_eq_dual (M := 1) le_rfl (0 : CubicInt) u w
  have ha0 : ((0 : CubicInt).a : ℝ) = 0 := by rfl
  have hb0 : ((0 : CubicInt).b : ℝ) = 0 := by rfl
  have hc0 : ((0 : CubicInt).c : ℝ) = 0 := by rfl
  simp only [Nat.cast_one, one_pow, one_mul, div_one, ha0, hb0, hc0, mul_one] at h
  rw [h]; ring

/-- Dual identity for `rayThetaNZ χ` at `(-u, w)` when `χ` is nontrivial: the `m = 0` pole term
    vanishes by character orthogonality (`sum_cubicUnitResidues_eq_zero`). -/
lemma rayThetaNZ_nontrivial_neg {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M} (hnt : χ.isNontrivial)
    (u w : ℝ) :
    rayThetaNZ χ (-u) w =
      ((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) *
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w := by
  rw [rayThetaNZ_nontrivial_eq_sum hM hnt]
  simp_rw [heckeThetaCubic_neg_eq_dual hM]
  have hsplit : (∑ r ∈ cubicUnitResidues M,
      χ.val r * (((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) *
        (1 + dualThetaTail M r u w))) =
      ((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) *
        ((∑ r ∈ cubicUnitResidues M, χ.val r) +
          ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, sum_cubicUnitResidues_eq_zero hM hnt, zero_add]

end HeathBrown2001
