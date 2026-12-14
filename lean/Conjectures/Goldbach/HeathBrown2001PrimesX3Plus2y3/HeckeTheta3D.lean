import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicUnitGroup

/-!
# 3D Gaussian Poisson Summation and Hecke Theta Transformation for `Q(2^(1/3))`

This module proves:
1. **1D Shifted Gaussian Poisson Summation (`poisson_gaussian_1d_shift`)**:
   For `a > 0` and `α β : ℝ`,
   `∑' n : ℤ, cexp (-π * a * (n + α)^2 + 2 * π * I * β * n) =
    (1 / √a) * ∑' m : ℤ, cexp (-π / a * (m - β)^2 + 2 * π * I * α * (m - β))`.
2. **2D & 3D Cholesky Gaussian Poisson Summation (`poisson_gaussian_2d`, `poisson_gaussian_3d`)**:
   Iterated 1D Poisson summation for any positive-definite 2D or 3D quadratic form
   in Cholesky coordinates.
3. **Hecke Theta Function for `K = Q(2^(1/3))` (`heckeThetaCubic_transform`)**:
   Explicit Cholesky factorization of `Q_{t1, t2}(x) = t1 * σ1(x)^2 + 2 * t2 * |σ2(x)|^2`
   with determinant `108 * t1 * t2^2 = |d_K| * t1 * t2^2` and exact dual transformation
   over the inverse different `d_K^{-1}`.
-/

namespace HeathBrown2001

noncomputable section

/-! ### 1. 1D Shifted Gaussian Summability and Poisson Summation -/

/-- Summability of `n ↦ exp (-c * n^2)` over `ℤ` for `c > 0`. -/
lemma summable_rexp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hbase : Summable (fun n : ℤ => (1 / c) * (1 / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (1 / c)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (hbase.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℤ => if n = 0 then (1 : ℝ) else 0)
      (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
  intro n
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, add_zero]
    have hpos : 0 < c * (n : ℝ) ^ 2 := by
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      positivity
    have hexp : c * (n : ℝ) ^ 2 ≤ Real.exp (c * (n : ℝ) ^ 2) := by
      have := Real.add_one_le_exp (c * (n : ℝ) ^ 2)
      linarith
    calc Real.exp (-c * (n : ℝ) ^ 2)
        = (Real.exp (c * (n : ℝ) ^ 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ (c * (n : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos hexp
      _ = 1 / c * (1 / (n : ℝ) ^ 2) := by field_simp

/-- Absolute summability of `n ↦ cexp (-π * a * (n + α)^2 + 2 * π * I * β * n)` for `a > 0`. -/
lemma summable_cexp_neg_quad_1d {a : ℝ} (ha : 0 < a) (α β : ℝ) :
    Summable (fun n : ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))) := by
  have hnorm : ∀ n : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))‖ =
      Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    have h1 : (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2) =
        (((-Real.pi * a * ((n : ℝ) + α) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ)) =
        (((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [← summable_norm_iff]
  simp_rw [hnorm]
  have hle : ∀ n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2) ≤
      Real.exp (Real.pi * a * α ^ 2) * Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2) := by
    intro n
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ((n : ℝ) + 2 * α) ^ 2 := sq_nonneg _
    have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    nlinarith
  have hsum_base : Summable (fun n : ℤ => Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2)) := by
    have hpos : 0 < Real.pi * (a / 2) := mul_pos Real.pi_pos (half_pos ha)
    have h1 := summable_rexp_neg_mul_sq_int hpos
    convert h1 using 1
    ext n; congr 1; ring
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle (hsum_base.mul_left _)

/-- Norm bound for 1D shifted Gaussian independent of the phase `β`. -/
lemma norm_cexp_neg_quad_1d (a α β : ℝ) (n : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))‖ =
    Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2) =
      (((-Real.pi * a * ((n : ℝ) + α) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ)) =
      (((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

/-- **1D Shifted Gaussian Poisson Summation**:
    For `a > 0` and real shifts `α, β`:
    `∑' n : ℤ, cexp (-π * a * (n + α)^2 + 2 * π * I * β * n) =
     (1 / √a) * ∑' m : ℤ, cexp (-π / a * (m - β)^2 + 2 * π * I * α * (m - β))`. -/
theorem poisson_gaussian_1d_shift {a : ℝ} (ha : 0 < a) (α β : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))) =
    ((1 / Real.sqrt a : ℝ) : ℂ) *
      ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((m : ℝ) - β : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (((m : ℝ) - β : ℝ) : ℂ)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hq := Complex.tsum_exp_neg_quadratic haC (-(a : ℂ) * (α : ℂ) + Complex.I * (β : ℂ))
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set E : ℂ := Complex.exp ((Real.pi : ℂ) * (a : ℂ) * (α : ℂ) ^ 2)
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hLHS :
      (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (-(a : ℂ) * (α : ℂ) + Complex.I * (β : ℂ)) * (n : ℂ))) =
      E * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ)) := by
    rw [← tsum_mul_left]
    congr 1; ext n
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hRHS :
      (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) *
        ((m : ℂ) + Complex.I * (-(a : ℂ) * (α : ℂ) + Complex.I * (β : ℂ))) ^ 2)) =
      E * ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((m : ℝ) - β : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (((m : ℝ) - β : ℝ) : ℂ)) := by
    rw [← tsum_mul_left]
    congr 1; ext m
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 1
    have hlin : (m : ℂ) + Complex.I * (-(a : ℂ) * (α : ℂ) + Complex.I * (β : ℂ)) =
        (((m : ℝ) - β : ℝ) : ℂ) - Complex.I * (a : ℂ) * (α : ℂ) := by
      push_cast; linear_combination (β : ℂ) * Complex.I_sq
    have hsq : ((m : ℂ) + Complex.I * (-(a : ℂ) * (α : ℂ) + Complex.I * (β : ℂ))) ^ 2 =
        (((m : ℝ) - β : ℝ) : ℂ) ^ 2 - 2 * Complex.I * (a : ℂ) * (α : ℂ) * (((m : ℝ) - β : ℝ) : ℂ) -
        (a : ℂ) ^ 2 * (α : ℂ) ^ 2 := by
      rw [hlin]
      linear_combination ((a : ℂ) ^ 2 * (α : ℂ) ^ 2) * Complex.I_sq
    rw [hsq]
    field_simp [ha_ne]
    ring
  have hcpow : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((1 / Real.sqrt a : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    push_cast
    rw [Complex.ofReal_cpow ha.le]
    norm_num
  rw [hLHS, hRHS, hcpow] at hq
  apply mul_left_cancel₀ hE_ne
  calc E * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((n : ℝ) + α : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))
      = ((1 / Real.sqrt a : ℝ) : ℂ) * (E * ∑' m : ℤ, Complex.exp (
          -(Real.pi : ℂ) / (a : ℂ) * (((m : ℝ) - β : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (((m : ℝ) - β : ℝ) : ℂ))) := hq
    _ = E * (((1 / Real.sqrt a : ℝ) : ℂ) * ∑' m : ℤ, Complex.exp (
          -(Real.pi : ℂ) / (a : ℂ) * (((m : ℝ) - β : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (((m : ℝ) - β : ℝ) : ℂ))) := by ring

/-! ### 2. 2D Cholesky Gaussian Poisson Summation -/

/-- Uniform upper bound on the `l1` sum of a shifted 1D Gaussian independent of the shift `α`. -/
lemma tsum_exp_neg_quad_1d_le_const {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, ∑' n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2) ≤ C := by
  -- Shift `α` into `[0, 1)` by subtracting `⌊α⌋`.
  refine ⟨∑' k : ℤ, Real.exp (Real.pi * a) * Real.exp (-Real.pi * (a / 2) * (k : ℝ) ^ 2), ?_, ?_⟩
  · exact tsum_nonneg fun _ => by positivity
  · intro α
    set q : ℤ := ⌊α⌋
    set r : ℝ := α - (q : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le α)
    have hr1 : r ≤ 1 := by
      have : α < (q : ℝ) + 1 := Int.lt_floor_add_one α
      linarith
    have hshift : (∑' n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2)) =
        ∑' k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + r) ^ 2) := by
      have := Equiv.tsum_eq (Equiv.addRight q) (fun k : ℤ => Real.exp (-Real.pi * a * ((k : ℝ) + r) ^ 2))
      rw [← this]
      congr 1; ext n
      simp only [Equiv.coe_addRight, r]
      push_cast; congr 2; ring
    rw [hshift]
    have hle : ∀ k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + r) ^ 2) ≤
        Real.exp (Real.pi * a) * Real.exp (-Real.pi * (a / 2) * (k : ℝ) ^ 2) := by
      intro k
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ ((k : ℝ) + 2 * r) ^ 2 := sq_nonneg _
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
      nlinarith
    have hsum1 : Summable (fun k : ℤ => Real.exp (-Real.pi * a * ((k : ℝ) + r) ^ 2)) := by
      have h1 := (summable_cexp_neg_quad_1d ha r 0).norm
      simpa only [norm_cexp_neg_quad_1d] using h1
    have hsum2 : Summable (fun k : ℤ => Real.exp (Real.pi * a) * Real.exp (-Real.pi * (a / 2) * (k : ℝ) ^ 2)) := by
      have hpos : 0 < Real.pi * (a / 2) := mul_pos Real.pi_pos (half_pos ha)
      have h1 := summable_rexp_neg_mul_sq_int hpos
      exact (by convert h1 using 1; ext k; congr 1; ring :
        Summable (fun k : ℤ => Real.exp (-Real.pi * (a / 2) * (k : ℝ) ^ 2))).mul_left _
    exact hsum1.tsum_le_tsum hle hsum2

/-- Summability of `n ↦ exp (-π * a * (n + α)^2)` over `ℤ` for `a > 0`. -/
lemma summable_rexp_neg_quad_1d {a : ℝ} (ha : 0 < a) (α : ℝ) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2)) := by
  have hle : ∀ n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + α) ^ 2) ≤
      Real.exp (Real.pi * a * α ^ 2) * Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2) := by
    intro n
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ((n : ℝ) + 2 * α) ^ 2 := sq_nonneg _
    have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    nlinarith
  have hsum_base : Summable (fun n : ℤ => Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2)) := by
    have hpos : 0 < Real.pi * (a / 2) := mul_pos Real.pi_pos (half_pos ha)
    have h1 := summable_rexp_neg_mul_sq_int hpos
    convert h1 using 1
    ext n; congr 1; ring
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle (hsum_base.mul_left _)

/-- Product summability for any 2D triangular Gaussian `exp(-π b1 (p.1 + s1)^2) * exp(-π b2 (p.2 + s2 p.1)^2)`. -/
lemma summable_prod_gauss_2d {b1 b2 : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (s1 : ℝ) (s2 : ℤ → ℝ) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * b1 * ((p.1 : ℝ) + s1) ^ 2) *
      Real.exp (-Real.pi * b2 * ((p.2 : ℝ) + s2 p.1) ^ 2)) := by
  obtain ⟨C, _, hC⟩ := tsum_exp_neg_quad_1d_le_const hb2
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr ⟨?_, ?_⟩
  · intro k
    exact (summable_rexp_neg_quad_1d hb2 (s2 k)).mul_left (Real.exp (-Real.pi * b1 * ((k : ℝ) + s1) ^ 2))
  · have hle : ∀ k : ℤ,
        (∑' j : ℤ, Real.exp (-Real.pi * b1 * ((k : ℝ) + s1) ^ 2) *
          Real.exp (-Real.pi * b2 * ((j : ℝ) + s2 k) ^ 2)) ≤
        Real.exp (-Real.pi * b1 * ((k : ℝ) + s1) ^ 2) * C := by
      intro k
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le
    exact Summable.of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      hle ((summable_rexp_neg_quad_1d hb1 s1).mul_right C)

/-- Helper: `‖cexp ((x : ℂ) + (y : ℂ) * I)‖ = exp x`. -/
lemma norm_cexp_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
  rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]

/-- Summability of the intermediate 2D Poisson summand. -/
lemma summable_poisson_2d_mid {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (u α1 α2 β1 β2 : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((β2 + u * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ))) := by
  rw [← summable_norm_iff]
  have hgnorm : ∀ p : ℤ × ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((β2 + u * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ))‖ =
      Real.exp (-Real.pi * a2 * ((p.1 : ℝ) + α2) ^ 2) *
      Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2) := by
    intro p
    rw [norm_mul]
    refine (mul_comm _ _).trans ?_
    congr 1
    · exact norm_cexp_neg_quad_1d a2 α2 (β2 + u * ((p.2 : ℝ) - β1)) p.1
    · have harg : -(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) =
          (((-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2 : ℝ) : ℂ) +
           ((2 * Real.pi * (α1 + u * α2) * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * Complex.I) := by
        push_cast; generalize (Real.pi : ℂ) = piC; ring
      rw [harg, norm_cexp_ofReal_add_ofReal_mul_I]
  exact (summable_congr hgnorm).mpr (summable_prod_gauss_2d ha2 (one_div_pos.mpr ha1) α2 (fun _ => -β1))

/-- Summability of the dual 2D Poisson summand. -/
lemma summable_poisson_2d_dual {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (u α1 α2 β1 β2 : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) / (a2 : ℂ) * (((p.2 : ℝ) - β2 - u * ((p.1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((p.2 : ℝ) - β2 : ℝ) : ℂ)))) := by
  rw [← summable_norm_iff]
  have hhnorm : ∀ p : ℤ × ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) / (a2 : ℂ) * (((p.2 : ℝ) - β2 - u * ((p.1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((p.2 : ℝ) - β2 : ℝ) : ℂ)))‖ =
      Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
      Real.exp (-Real.pi * (1 / a2) * ((p.2 : ℝ) + (-β2 - u * ((p.1 : ℝ) - β1))) ^ 2) := by
    intro p
    have harg : -(Real.pi : ℂ) / (a1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) / (a2 : ℂ) * (((p.2 : ℝ) - β2 - u * ((p.1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((p.2 : ℝ) - β2 : ℝ) : ℂ)) =
        (((-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2 +
          -Real.pi * (1 / a2) * ((p.2 : ℝ) + (-β2 - u * ((p.1 : ℝ) - β1))) ^ 2 : ℝ) : ℂ) +
         ((2 * Real.pi * (α1 * ((p.1 : ℝ) - β1) + α2 * ((p.2 : ℝ) - β2)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; generalize (Real.pi : ℂ) = piC; ring
    rw [harg, norm_cexp_ofReal_add_ofReal_mul_I, Real.exp_add]
  exact (summable_congr hhnorm).mpr
    (summable_prod_gauss_2d (one_div_pos.mpr ha1) (one_div_pos.mpr ha2) (-β1)
      (fun m1 => -β2 - u * ((m1 : ℝ) - β1)))

/-- **2D Cholesky Gaussian Poisson Summation**:
    For `a1, a2 > 0`, coupling `u : ℝ`, shifts `α1, α2`, and phases `β1, β2`:
    `∑'_{n2, n1} exp(-π a1 (n1+α1 + u(n2+α2))^2 - π a2 (n2+α2)^2 + 2πi(β1 n1 + β2 n2))
     = (1 / √(a1 * a2)) * ∑'_{m2, m1} exp(-π/a1 (m1-β1)^2 - π/a2 ((m2-β2) - u(m1-β1))^2
         + 2πi(α1(m1-β1) + α2(m2-β2)))`. -/
theorem poisson_gaussian_2d {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (u α1 α2 β1 β2 : ℝ) :
    (∑' n2 : ℤ, ∑' n1 : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) * (((n1 : ℝ) + α1 + u * ((n2 : ℝ) + α2) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ)))) =
    ((1 / Real.sqrt (a1 * a2) : ℝ) : ℂ) *
      ∑' m2 : ℤ, ∑' m1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) / (a2 : ℂ) * (((m2 : ℝ) - β2 - u * ((m1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ))) := by
  have hswap_mul : ∀ x y z : ℂ, x * (y * z) = y * (x * z) := fun x y z => by ring
  -- Step 1: Apply 1D Poisson summation to the inner `n1` sum for each `n2`.
  have hinner1 : ∀ n2 : ℤ,
      (∑' n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) * (((n1 : ℝ) + α1 + u * ((n2 : ℝ) + α2) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ)))) =
      ((1 / Real.sqrt a1 : ℝ) : ℂ) *
        ∑' m1 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((β2 + u * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ)) := by
    intro n2
    set c2 : ℂ := Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (β2 : ℂ) * (n2 : ℂ))
    have hfac : ∀ n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) * (((n1 : ℝ) + α1 + u * ((n2 : ℝ) + α2) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ))) =
        c2 * Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) *
          (((n1 : ℝ) + (α1 + u * ((n2 : ℝ) + α2)) : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β1 : ℂ) * (n1 : ℂ)) := by
      intro n1; dsimp only [c2]; rw [← Complex.exp_add]; congr 1; push_cast; generalize (Real.pi : ℂ) = p; ring
    rw [tsum_congr hfac, tsum_mul_left, poisson_gaussian_1d_shift ha1 (α1 + u * ((n2 : ℝ) + α2)) β1]
    rw [hswap_mul]
    refine congrArg (((1 / Real.sqrt a1 : ℝ) : ℂ) * ·) ?_
    rw [← tsum_mul_left]
    apply tsum_congr; intro m1
    dsimp only [c2]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; generalize (Real.pi : ℂ) = p; ring
  rw [tsum_congr hinner1, tsum_mul_left]
  -- Step 2: Swap `∑' n2` and `∑' m1`.
  have hswap1 := Summable.tsum_comm (f := fun n2 m1 : ℤ =>
    Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((β2 + u * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ)))
    (summable_poisson_2d_mid ha1 ha2 u α1 α2 β1 β2)
  rw [← hswap1]
  -- Step 3: Apply 1D Poisson summation to the inner `n2` sum for each `m1`.
  have hinner2 : ∀ m1 : ℤ,
      (∑' n2 : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((α1 + u * α2 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((β2 + u * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ))) =
      ((1 / Real.sqrt a2 : ℝ) : ℂ) *
        ∑' m2 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
            (Real.pi : ℂ) / (a2 : ℂ) * (((m2 : ℝ) - β2 - u * ((m1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ))) := by
    intro m1
    rw [tsum_mul_left, poisson_gaussian_1d_shift ha2 α2 (β2 + u * ((m1 : ℝ) - β1)), hswap_mul]
    refine congrArg (((1 / Real.sqrt a2 : ℝ) : ℂ) * ·) ?_
    rw [← tsum_mul_left]
    apply tsum_congr; intro m2
    rw [← Complex.exp_add]
    congr 1; push_cast; generalize (Real.pi : ℂ) = piC; ring
  rw [tsum_congr hinner2, tsum_mul_left, ← mul_assoc]
  have hsqrt : ((1 / Real.sqrt a1 : ℝ) : ℂ) * ((1 / Real.sqrt a2 : ℝ) : ℂ) =
      ((1 / Real.sqrt (a1 * a2) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul ha1.le]
    push_cast
    ring
  rw [hsqrt]
  refine congrArg (((1 / Real.sqrt (a1 * a2) : ℝ) : ℂ) * ·) ?_
  -- Step 4: Swap `∑' m1` and `∑' m2`.
  exact (Summable.tsum_comm (f := fun m1 m2 : ℤ =>
    Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 -
      (Real.pi : ℂ) / (a2 : ℂ) * (((m2 : ℝ) - β2 - u * ((m1 : ℝ) - β1) : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I *
        ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ))))
    (summable_poisson_2d_dual ha1 ha2 u α1 α2 β1 β2)).symm


/-! ### 3. 3D Cholesky Gaussian Poisson Summation -/

/-- 3D Cholesky positive-definite quadratic form. -/
def choleskyQuad3 (a1 a2 a3 u12 u13 u23 x1 x2 x3 : ℝ) : ℝ :=
  a1 * (x1 + u12 * x2 + u13 * x3) ^ 2 + a2 * (x2 + u23 * x3) ^ 2 + a3 * x3 ^ 2

/-- Dual of `choleskyQuad3`. -/
def choleskyDualQuad3 (a1 a2 a3 u12 u13 u23 y1 y2 y3 : ℝ) : ℝ :=
  (1 / a1) * y1 ^ 2 + (1 / a2) * (y2 - u12 * y1) ^ 2 +
    (1 / a3) * (y3 - u13 * y1 - u23 * (y2 - u12 * y1)) ^ 2

/-- Summability of the 3D intermediate summand in `(n2, m1)` for fixed `n3`. -/
lemma summable_poisson_3d_mid_21 {a1 a2 a3 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2)
    (u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) (n3 : ℤ) :
    Summable (fun p : ℤ × ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)))) := by
  rw [← summable_norm_iff]
  have hnorm : ∀ p : ℤ × ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)))‖ =
      Real.exp (-Real.pi * a3 * ((n3 : ℝ) + α3) ^ 2) *
        (Real.exp (-Real.pi * a2 * ((p.1 : ℝ) + (α2 + u23 * ((n3 : ℝ) + α3))) ^ 2) *
         Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2)) := by
    intro p
    rw [norm_mul]
    have h1 : ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ))‖ =
        Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2) := by
      have harg : -(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) =
          (((-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2 : ℝ) : ℂ) +
           ((2 * Real.pi * (α1 + u12 * α2 + u13 * α3) * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * Complex.I) := by
        push_cast; generalize (Real.pi : ℂ) = piC; ring
      rw [harg, norm_cexp_ofReal_add_ofReal_mul_I]
    have h2 : ‖Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)))‖ =
        Real.exp (-Real.pi * a3 * ((n3 : ℝ) + α3) ^ 2) *
        Real.exp (-Real.pi * a2 * ((p.1 : ℝ) + (α2 + u23 * ((n3 : ℝ) + α3))) ^ 2) := by
      have harg : -(Real.pi : ℂ) * (a2 : ℂ) * (((p.1 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ) +
             ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)) =
          (((-Real.pi * a3 * ((n3 : ℝ) + α3) ^ 2 +
            -Real.pi * a2 * ((p.1 : ℝ) + (α2 + u23 * ((n3 : ℝ) + α3))) ^ 2 : ℝ) : ℂ) +
           ((2 * Real.pi * ((β2 + u12 * ((p.2 : ℝ) - β1)) * (p.1 : ℝ) +
             (β3 + u13 * ((p.2 : ℝ) - β1)) * (n3 : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; generalize (Real.pi : ℂ) = piC; ring
      rw [harg, norm_cexp_ofReal_add_ofReal_mul_I, Real.exp_add]
    rw [h1, h2]; ring
  exact (summable_congr hnorm).mpr
    ((summable_prod_gauss_2d ha2 (one_div_pos.mpr ha1) (α2 + u23 * ((n3 : ℝ) + α3)) (fun _ => -β1)).mul_left _)

/-- Summability of the 3D intermediate summand in `(n3, m1)` after summing over `n2`. -/
lemma summable_poisson_3d_mid_31 {a1 a2 a3 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      ∑' n2 : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((p.1 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a3 : ℂ) * (((p.1 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
             ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ)))) := by
  obtain ⟨C, _, hC⟩ := tsum_exp_neg_quad_1d_le_const ha2
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_prod_gauss_2d ha3 (one_div_pos.mpr ha1) α3 (fun _ => -β1)).mul_right C)
  intro p
  have hterm : ∀ n2 : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((p.1 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((p.1 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ)))‖ =
      (Real.exp (-Real.pi * a3 * ((p.1 : ℝ) + α3) ^ 2) *
       Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2)) *
      Real.exp (-Real.pi * a2 * ((n2 : ℝ) + (α2 + u23 * ((p.1 : ℝ) + α3))) ^ 2) := by
    intro n2
    rw [norm_mul]
    have h1 : ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ))‖ =
        Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2) := by
      have harg : -(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) =
          (((-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2 : ℝ) : ℂ) +
           ((2 * Real.pi * (α1 + u12 * α2 + u13 * α3) * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * Complex.I) := by
        push_cast; generalize (Real.pi : ℂ) = piC; ring
      rw [harg, norm_cexp_ofReal_add_ofReal_mul_I]
    have h2 : ‖Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((p.1 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((p.1 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ)))‖ =
        Real.exp (-Real.pi * a3 * ((p.1 : ℝ) + α3) ^ 2) *
        Real.exp (-Real.pi * a2 * ((n2 : ℝ) + (α2 + u23 * ((p.1 : ℝ) + α3))) ^ 2) := by
      have harg : -(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((p.1 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a3 : ℂ) * (((p.1 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
             ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ)) =
          (((-Real.pi * a3 * ((p.1 : ℝ) + α3) ^ 2 +
            -Real.pi * a2 * ((n2 : ℝ) + (α2 + u23 * ((p.1 : ℝ) + α3))) ^ 2 : ℝ) : ℂ) +
           ((2 * Real.pi * ((β2 + u12 * ((p.2 : ℝ) - β1)) * (n2 : ℝ) +
             (β3 + u13 * ((p.2 : ℝ) - β1)) * (p.1 : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; generalize (Real.pi : ℂ) = piC; ring
      rw [harg, norm_cexp_ofReal_add_ofReal_mul_I, Real.exp_add]
    rw [h1, h2]; ring
  have hs_n2 : Summable (fun n2 : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((p.2 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((p.1 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((p.1 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
           ((β3 + u13 * ((p.2 : ℝ) - β1) : ℝ) : ℂ) * (p.1 : ℂ)))‖) :=
    (summable_congr hterm).mpr ((summable_rexp_neg_quad_1d ha2 _).mul_left _)
  calc ‖∑' n2 : ℤ, _‖
      ≤ ∑' n2 : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hs_n2
    _ = (Real.exp (-Real.pi * a3 * ((p.1 : ℝ) + α3) ^ 2) *
         Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2)) *
        ∑' n2 : ℤ, Real.exp (-Real.pi * a2 * ((n2 : ℝ) + (α2 + u23 * ((p.1 : ℝ) + α3))) ^ 2) := by
        rw [tsum_congr hterm, tsum_mul_left]
    _ ≤ (Real.exp (-Real.pi * a3 * ((p.1 : ℝ) + α3) ^ 2) *
         Real.exp (-Real.pi * (1 / a1) * ((p.2 : ℝ) + (-β1)) ^ 2)) * C :=
        mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Norm of the 3D dual Gaussian summand. -/
lemma norm_dual_3d_term (a1 a2 a3 u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) (m1 m2 m3 : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
        ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
         (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ)))‖ =
    Real.exp (-Real.pi * (1 / a1) * ((m1 : ℝ) + (-β1)) ^ 2) *
    Real.exp (-Real.pi * (1 / a2) * ((m2 : ℝ) + (-β2 - u12 * ((m1 : ℝ) - β1))) ^ 2) *
    Real.exp (-Real.pi * (1 / a3) * ((m3 : ℝ) + (-β3 - u13 * ((m1 : ℝ) - β1) -
      u23 * (((m2 : ℝ) - β2) - u12 * ((m1 : ℝ) - β1)))) ^ 2) := by
  unfold choleskyDualQuad3
  have harg : -(Real.pi : ℂ) * (((1 / a1 * ((m1 : ℝ) - β1) ^ 2 +
        1 / a2 * ((m2 : ℝ) - β2 - u12 * ((m1 : ℝ) - β1)) ^ 2 +
        1 / a3 * ((m3 : ℝ) - β3 - u13 * ((m1 : ℝ) - β1) -
          u23 * ((m2 : ℝ) - β2 - u12 * ((m1 : ℝ) - β1))) ^ 2 : ℝ) : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
         (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ)) =
      (((-Real.pi * (1 / a1) * ((m1 : ℝ) + (-β1)) ^ 2 +
        -Real.pi * (1 / a2) * ((m2 : ℝ) + (-β2 - u12 * ((m1 : ℝ) - β1))) ^ 2 +
        -Real.pi * (1 / a3) * ((m3 : ℝ) + (-β3 - u13 * ((m1 : ℝ) - β1) -
          u23 * (((m2 : ℝ) - β2) - u12 * ((m1 : ℝ) - β1)))) ^ 2 : ℝ) : ℂ) +
       ((2 * Real.pi * (α1 * ((m1 : ℝ) - β1) + α2 * ((m2 : ℝ) - β2) +
          α3 * ((m3 : ℝ) - β3)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; generalize (Real.pi : ℂ) = piC; ring
  rw [harg, norm_cexp_ofReal_add_ofReal_mul_I, Real.exp_add, Real.exp_add]

/-- Summability of the 3D dual summand in `(m1, m2)` for fixed `m3`. -/
lemma summable_poisson_3d_dual_12 {a1 a2 a3 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) (m3 : ℤ) :
    Summable (fun p : ℤ × ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
          ((p.1 : ℝ) - β1) ((p.2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((p.2 : ℝ) - β2 : ℝ) : ℂ) +
           (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ)))) := by
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_prod_gauss_2d (one_div_pos.mpr ha1) (one_div_pos.mpr ha2) (-β1)
      (fun m1 => -β2 - u12 * ((m1 : ℝ) - β1)))
  intro p
  rw [norm_dual_3d_term]
  have hle1 : Real.exp (-Real.pi * (1 / a3) * ((m3 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1) -
      u23 * (((p.2 : ℝ) - β2) - u12 * ((p.1 : ℝ) - β1)))) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < Real.pi * (1 / a3) := mul_pos Real.pi_pos (one_div_pos.mpr ha3)
    nlinarith [sq_nonneg ((m3 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1) -
      u23 * (((p.2 : ℝ) - β2) - u12 * ((p.1 : ℝ) - β1))))]
  calc _ ≤ (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
            Real.exp (-Real.pi * (1 / a2) * ((p.2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := mul_one _

/-- Summability of the 3D dual summand in `(m1, m3)` after summing over `m2`. -/
lemma summable_poisson_3d_dual_13 {a1 a2 a3 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      ∑' m2 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
            ((p.1 : ℝ) - β1) ((m2 : ℝ) - β2) ((p.2 : ℝ) - β3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
             (α3 : ℂ) * (((p.2 : ℝ) - β3 : ℝ) : ℂ)))) := by
  -- Use `u23`-independent bound: `1/a2 * z2^2 + 1/a3 * (z3 - u23 * z2)^2 >= c2 * z2^2 + c3 * z3^2`
  -- with `c2 = 1/(2*a2)` and `c3 = 1/(a3 + 2*a2*u23^2)`.
  set c2 : ℝ := 1 / (2 * a2)
  set c3 : ℝ := 1 / (a3 + 2 * a2 * u23 ^ 2)
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  have hquad_lb : ∀ z2 z3 : ℝ,
      (1 / a2) * z2 ^ 2 + (1 / a3) * (z3 - u23 * z2) ^ 2 ≥ c2 * z2 ^ 2 + c3 * z3 ^ 2 := by
    intro z2 z3
    have hd : 0 < a3 + 2 * a2 * u23 ^ 2 := by positivity
    have hdiff : (1 / a2) * z2 ^ 2 + (1 / a3) * (z3 - u23 * z2) ^ 2 - (c2 * z2 ^ 2 + c3 * z3 ^ 2) =
        ((a3 + 2 * a2 * u23 ^ 2) * z2 - 2 * a2 * u23 * z3) ^ 2 /
          (2 * a2 * a3 * (a3 + 2 * a2 * u23 ^ 2)) := by
      dsimp only [c2, c3]
      field_simp [ha2.ne', ha3.ne', hd.ne']
      ring
    have hnn : 0 ≤ ((a3 + 2 * a2 * u23 ^ 2) * z2 - 2 * a2 * u23 * z3) ^ 2 /
        (2 * a2 * a3 * (a3 + 2 * a2 * u23 ^ 2)) := by positivity
    linarith
  obtain ⟨C, _, hC⟩ := tsum_exp_neg_quad_1d_le_const hc2
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_prod_gauss_2d (one_div_pos.mpr ha1) hc3 (-β1) (fun m1 => -β3 - u13 * ((m1 : ℝ) - β1))).mul_right C)
  intro p
  have hterm_le : ∀ m2 : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
          ((p.1 : ℝ) - β1) ((m2 : ℝ) - β2) ((p.2 : ℝ) - β3) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
           (α3 : ℂ) * (((p.2 : ℝ) - β3 : ℝ) : ℂ)))‖ ≤
      (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
       Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2)) *
      Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) := by
    intro m2
    rw [norm_dual_3d_term]
    set z2 : ℝ := (m2 : ℝ) - β2 - u12 * ((p.1 : ℝ) - β1)
    set z3 : ℝ := (p.2 : ℝ) - β3 - u13 * ((p.1 : ℝ) - β1)
    have hq := hquad_lb z2 z3
    have h23 : Real.exp (-Real.pi * (1 / a2) * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) *
        Real.exp (-Real.pi * (1 / a3) * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1) -
          u23 * (((m2 : ℝ) - β2) - u12 * ((p.1 : ℝ) - β1)))) ^ 2) ≤
        Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2) *
        Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1)) = z2 := by dsimp only [z2]; ring
      have h2 : (p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1) -
          u23 * (((m2 : ℝ) - β2) - u12 * ((p.1 : ℝ) - β1))) = z3 - u23 * z2 := by
        dsimp only [z2, z3]; ring
      have h3 : (p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1)) = z3 := by dsimp only [z3]; ring
      rw [h1, h2, h3]
      nlinarith [Real.pi_pos]
    rw [mul_assoc]
    calc Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
          (Real.exp (-Real.pi * (1 / a2) * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) *
           Real.exp (-Real.pi * (1 / a3) * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1) -
             u23 * (((m2 : ℝ) - β2) - u12 * ((p.1 : ℝ) - β1)))) ^ 2))
        ≤ Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
          (Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2) *
           Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2)) :=
          mul_le_mul_of_nonneg_left h23 (Real.exp_pos _).le
      _ = (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
           Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2)) *
          Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) := by
          ring
  have hmaj_sum : Summable (fun m2 : ℤ =>
      (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
       Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2)) *
      Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2)) :=
    (summable_rexp_neg_quad_1d hc2 _).mul_left _
  have hs_m2 : Summable (fun m2 : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
          ((p.1 : ℝ) - β1) ((m2 : ℝ) - β2) ((p.2 : ℝ) - β3) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((p.1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
           (α3 : ℂ) * (((p.2 : ℝ) - β3 : ℝ) : ℂ)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
  calc ‖∑' m2 : ℤ, _‖
      ≤ ∑' m2 : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hs_m2
    _ ≤ ∑' m2 : ℤ, _ := hs_m2.tsum_le_tsum hterm_le hmaj_sum
    _ = (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
         Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2)) *
        ∑' m2 : ℤ, Real.exp (-Real.pi * c2 * ((m2 : ℝ) + (-β2 - u12 * ((p.1 : ℝ) - β1))) ^ 2) :=
        tsum_mul_left
    _ ≤ (Real.exp (-Real.pi * (1 / a1) * ((p.1 : ℝ) + (-β1)) ^ 2) *
         Real.exp (-Real.pi * c3 * ((p.2 : ℝ) + (-β3 - u13 * ((p.1 : ℝ) - β1))) ^ 2)) * C :=
        mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- **3D Cholesky Gaussian Poisson Summation**:
    For any `a1, a2, a3 > 0`, couplings `u12, u13, u23`, shifts `α1, α2, α3`, and phases `β1, β2, β3`,
    the 3D shifted Gaussian theta sum transforms into the dual 3D Gaussian theta sum with
    prefactor `1 / √(a1 * a2 * a3)`. -/
theorem poisson_gaussian_3d {a1 a2 a3 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (u12 u13 u23 α1 α2 α3 β1 β2 β3 : ℝ) :
    (∑' n3 : ℤ, ∑' n2 : ℤ, ∑' n1 : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (choleskyQuad3 a1 a2 a3 u12 u13 u23
          ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ)))) =
    ((1 / Real.sqrt (a1 * a2 * a3) : ℝ) : ℂ) *
      ∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
            ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
             (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))) := by
  have hswap_mul : ∀ x y z : ℂ, x * (y * z) = y * (x * z) := fun x y z => by ring
  -- Step 1: Apply 1D Poisson summation to the innermost `n1` sum.
  have hinner1 : ∀ n3 n2 : ℤ,
      (∑' n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyQuad3 a1 a2 a3 u12 u13 u23
            ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ)))) =
      ((1 / Real.sqrt a1 : ℝ) : ℂ) *
        ∑' m1 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
            (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
               ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ))) := by
    intro n3 n2
    set c23 : ℂ := Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) *
        (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
      (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ)))
    have hfac : ∀ n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyQuad3 a1 a2 a3 u12 u13 u23
            ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ))) =
        c23 * Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) *
          (((n1 : ℝ) + (α1 + u12 * ((n2 : ℝ) + α2) + u13 * ((n3 : ℝ) + α3)) : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (β1 : ℂ) * (n1 : ℂ)) := by
      intro n1; dsimp only [c23, choleskyQuad3]; rw [← Complex.exp_add]; congr 1
      push_cast; generalize (Real.pi : ℂ) = piC; ring
    rw [tsum_congr hfac, tsum_mul_left,
        poisson_gaussian_1d_shift ha1 (α1 + u12 * ((n2 : ℝ) + α2) + u13 * ((n3 : ℝ) + α3)) β1,
        hswap_mul]
    refine congrArg (((1 / Real.sqrt a1 : ℝ) : ℂ) * ·) ?_
    rw [← tsum_mul_left]
    apply tsum_congr; intro m1
    dsimp only [c23]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; generalize (Real.pi : ℂ) = piC; ring
  have hstep1 : ∀ n3 : ℤ,
      (∑' n2 : ℤ, ∑' n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyQuad3 a1 a2 a3 u12 u13 u23
            ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ)))) =
      ((1 / Real.sqrt a1 : ℝ) : ℂ) *
        ∑' m1 : ℤ, ∑' n2 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
            (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
               ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ))) := by
    intro n3
    rw [tsum_congr (hinner1 n3), tsum_mul_left]
    refine congrArg (((1 / Real.sqrt a1 : ℝ) : ℂ) * ·) ?_
    exact (Summable.tsum_comm (f := fun n2 m1 : ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
           ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ))))
      (summable_poisson_3d_mid_21 ha1 ha2 u12 u13 u23 α1 α2 α3 β1 β2 β3 n3)).symm
  rw [tsum_congr hstep1, tsum_mul_left]
  -- Step 2: Swap `∑' n3` and `∑' m1`.
  have hswap31 := Summable.tsum_comm (f := fun n3 m1 : ℤ =>
    ∑' n2 : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
        (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I *
          (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
           ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ))))
    (summable_poisson_3d_mid_31 ha1 ha2 ha3 u12 u13 u23 α1 α2 α3 β1 β2 β3)
  rw [← hswap31]
  -- Step 3: For each `m1`, apply 2D Poisson summation to `(n3, n2)`.
  have hinner23 : ∀ m1 : ℤ,
      (∑' n3 : ℤ, ∑' n2 : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I *
            (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
             ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)))) =
      ((1 / Real.sqrt (a2 * a3) : ℝ) : ℂ) *
        ∑' m3 : ℤ, ∑' m2 : ℤ,
          Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
              ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
               (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))) := by
    intro m1
    have hpull : ∀ n3 : ℤ,
        (∑' n2 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
            (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
               ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ)))) =
        Complex.exp (-(Real.pi : ℂ) / (a1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 + u12 * α2 + u13 * α3 : ℝ) : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ)) *
          ∑' n2 : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (((n2 : ℝ) + α2 + u23 * ((n3 : ℝ) + α3) : ℝ) : ℂ) ^ 2 -
              (Real.pi : ℂ) * (a3 : ℂ) * (((n3 : ℝ) + α3 : ℝ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I *
                (((β2 + u12 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n2 : ℂ) +
                 ((β3 + u13 * ((m1 : ℝ) - β1) : ℝ) : ℂ) * (n3 : ℂ))) :=
      fun _ => tsum_mul_left
    rw [tsum_congr hpull, tsum_mul_left,
        poisson_gaussian_2d ha2 ha3 u23 α2 α3 (β2 + u12 * ((m1 : ℝ) - β1)) (β3 + u13 * ((m1 : ℝ) - β1)),
        hswap_mul]
    refine congrArg (((1 / Real.sqrt (a2 * a3) : ℝ) : ℂ) * ·) ?_
    rw [← tsum_mul_left]
    apply tsum_congr; intro m3
    rw [← tsum_mul_left]
    apply tsum_congr; intro m2
    rw [← Complex.exp_add]
    congr 1; unfold choleskyDualQuad3
    push_cast; generalize (Real.pi : ℂ) = piC; ring
  rw [tsum_congr hinner23, tsum_mul_left, ← mul_assoc]
  have hsqrt : ((1 / Real.sqrt a1 : ℝ) : ℂ) * ((1 / Real.sqrt (a2 * a3) : ℝ) : ℂ) =
      ((1 / Real.sqrt (a1 * a2 * a3) : ℝ) : ℂ) := by
    have hmul : a1 * a2 * a3 = a1 * (a2 * a3) := by ring
    rw [hmul, Real.sqrt_mul ha1.le]
    push_cast; ring
  rw [hsqrt]
  refine congrArg (((1 / Real.sqrt (a1 * a2 * a3) : ℝ) : ℂ) * ·) ?_
  -- Step 4: Swap `m1` past `m3` and then `m2`.
  have hswap13 := Summable.tsum_comm (f := fun m1 m3 : ℤ =>
    ∑' m2 : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
          ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
           (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))))
    (summable_poisson_3d_dual_13 ha1 ha2 ha3 u12 u13 u23 α1 α2 α3 β1 β2 β3)
  rw [← hswap13]
  apply tsum_congr; intro m3
  exact (Summable.tsum_comm (f := fun m1 m2 : ℤ =>
    Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3 a1 a2 a3 u12 u13 u23
        ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
         (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))))
    (summable_poisson_3d_dual_12 ha1 ha2 ha3 u12 u13 u23 α1 α2 α3 β1 β2 β3 m3)).symm

/-! ### 4. Hecke Theta Transformation for `K = Q(2^(1/3))` -/

/-- Real embedding `σ0` extended to `ℝ^3`. -/
def sigma0R (x1 x2 x3 : ℝ) : ℝ :=
  x1 + x2 * cbrt2 + x3 * cbrt2 ^ 2

/-- Squared modulus `|σ1|^2` extended to `ℝ^3`. -/
def sigma1NormSqR (x1 x2 x3 : ℝ) : ℝ :=
  (x1 - (x2 * cbrt2 + x3 * cbrt2 ^ 2) / 2) ^ 2 + (3 / 4) * (x2 * cbrt2 - x3 * cbrt2 ^ 2) ^ 2

/-- Hecke quadratic form on `K = Q(2^(1/3))`: `t1 * σ0(x)^2 + 2 * t2 * |σ1(x)|^2`. -/
def cubicHeckeQuad (t1 t2 x1 x2 x3 : ℝ) : ℝ :=
  t1 * sigma0R x1 x2 x3 ^ 2 + 2 * t2 * sigma1NormSqR x1 x2 x3

/-- Dual Hecke quadratic form on the inverse different `d_K^{-1} = (1/3, θ^2/6, θ/6) Z^3`. -/
def cubicDualQuad (t1 t2 y1 y2 y3 : ℝ) : ℝ :=
  (1 / t1) * sigma0R (y1 / 3) (y3 / 6) (y2 / 6) ^ 2 +
    (2 / t2) * sigma1NormSqR (y1 / 3) (y3 / 6) (y2 / 6)

/-- Agreement of `sigma0R` with `sigmaReal` on `CubicInt`. -/
lemma sigma0R_eq_sigma0 (z : CubicInt) :
    sigma0R (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) = sigmaReal z := rfl

/-- Agreement of `sigma1NormSqR` with `sigma1NormSq` on `CubicInt`. -/
lemma sigma1NormSqR_eq_sigma1NormSq (z : CubicInt) :
    sigma1NormSqR (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) = sigma1NormSq z := by
  change sigma1NormSqR (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) = Complex.normSq ⟨sigma1Re z, sigma1Im z⟩
  rw [Complex.normSq_mk]
  unfold sigma1NormSqR sigma1Re sigma1Im
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [hsq3]

/-- Explicit Cholesky factorization of `cubicHeckeQuad`. -/
theorem cubicHeckeQuad_eq_choleskyQuad3 {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (x1 x2 x3 : ℝ) :
    cubicHeckeQuad t1 t2 x1 x2 x3 =
      choleskyQuad3
        (t1 + 2 * t2)
        ((3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
        ((9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4)
        (((t1 - t2) / (t1 + 2 * t2)) * cbrt2)
        (((t1 - t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
        (((t1 - t2) / (2 * t1 + t2)) * cbrt2)
        x1 x2 x3 := by
  unfold cubicHeckeQuad sigma0R sigma1NormSqR choleskyQuad3
  have hA : t1 + 2 * t2 ≠ 0 := by linarith
  have hB : 2 * t1 + t2 ≠ 0 := by linarith
  field_simp [hA, hB]
  ring

/-- Explicit Cholesky dual identity for `cubicDualQuad`. -/
theorem cubicDualQuad_eq_choleskyDualQuad3 {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (y1 y2 y3 : ℝ) :
    cubicDualQuad t1 t2 y1 y2 y3 =
      choleskyDualQuad3
        (t1 + 2 * t2)
        ((3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
        ((9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4)
        (((t1 - t2) / (t1 + 2 * t2)) * cbrt2)
        (((t1 - t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
        (((t1 - t2) / (2 * t1 + t2)) * cbrt2)
        y1 y2 y3 := by
  unfold cubicDualQuad sigma0R sigma1NormSqR choleskyDualQuad3
  have hA : t1 + 2 * t2 ≠ 0 := by linarith
  have hB : 2 * t1 + t2 ≠ 0 := by linarith
  have hc : cbrt2 ≠ 0 := cbrt2_pos.ne'
  have hc3 : cbrt2 ^ 3 = 2 := cbrt2_pow_three
  field_simp [ht1.ne', ht2.ne', hA, hB, hc]
  -- Reduce powers of `cbrt2` using `cbrt2^3 = 2`.
  have hc4 : cbrt2 ^ 4 = 2 * cbrt2 := by calc cbrt2 ^ 4 = cbrt2 ^ 3 * cbrt2 := by ring
    _ = 2 * cbrt2 := by rw [hc3]
  have hc5 : cbrt2 ^ 5 = 2 * cbrt2 ^ 2 := by calc cbrt2 ^ 5 = cbrt2 ^ 3 * cbrt2 ^ 2 := by ring
    _ = 2 * cbrt2 ^ 2 := by rw [hc3]
  have hc6 : cbrt2 ^ 6 = 4 := by calc cbrt2 ^ 6 = (cbrt2 ^ 3) ^ 2 := by ring
    _ = 4 := by rw [hc3]; norm_num
  have hc7 : cbrt2 ^ 7 = 4 * cbrt2 := by calc cbrt2 ^ 7 = cbrt2 ^ 6 * cbrt2 := by ring
    _ = 4 * cbrt2 := by rw [hc6]
  have hc8 : cbrt2 ^ 8 = 4 * cbrt2 ^ 2 := by calc cbrt2 ^ 8 = cbrt2 ^ 6 * cbrt2 ^ 2 := by ring
    _ = 4 * cbrt2 ^ 2 := by rw [hc6]
  ring_nf
  rw [hc8, hc7, hc6, hc5, hc4, hc3]
  ring

/-- Determinant of the cubic Hecke quadratic form: `a1 * a2 * a3 = 108 * t1 * t2^2 = |d_K| * t1 * t2^2`. -/
theorem cholesky_det_cubic {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2) :
    (t1 + 2 * t2) *
      ((3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2) *
      ((9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4) =
    108 * t1 * t2 ^ 2 := by
  have hA : t1 + 2 * t2 ≠ 0 := by linarith
  have hB : 2 * t1 + t2 ≠ 0 := by linarith
  have hc6 : cbrt2 ^ 6 = 4 := by
    calc cbrt2 ^ 6 = (cbrt2 ^ 3) ^ 2 := by ring
      _ = 4 := by rw [cbrt2_pow_three]; norm_num
  field_simp [hA, hB]
  rw [hc6]
  norm_num

/-- **Hecke Theta Function for `K = Q(2^(1/3))`**:
    `Θ_K(t1, t2; α, β) = ∑_{n in Z^3} exp(-π (t1 σ0(n+α)^2 + 2 t2 |σ1(n+α)|^2) + 2πi (β · n))`. -/
def heckeThetaCubic (t1 t2 α1 α2 α3 β1 β2 β3 : ℝ) : ℂ :=
  ∑' n3 : ℤ, ∑' n2 : ℤ, ∑' n1 : ℤ,
    Complex.exp (-(Real.pi : ℂ) * (cubicHeckeQuad t1 t2 ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ)))

/-- **Hecke Theta Transformation Law for `K = Q(2^(1/3))`**:
    For any `t1, t2 > 0` and real shifts `α, β`,
    `Θ_K(t1, t2; α, β) = (1 / (√108 * √t1 * t2)) * ∑_{m in Z^3} exp(-π Q*_{t1,t2}(m - β) + 2πi (α · (m - β)))`,
    where `|d_K| = 108` is the discriminant of `K = Q(2^(1/3))`. -/
theorem heckeThetaCubic_transform {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (α1 α2 α3 β1 β2 β3 : ℝ) :
    heckeThetaCubic t1 t2 α1 α2 α3 β1 β2 β3 =
      ((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ) *
        ∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (cubicDualQuad t1 t2 ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
               (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))) := by
  have ha1 : 0 < t1 + 2 * t2 := by linarith
  have ha2 : 0 < (3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2 := by
    have := cbrt2_pos; positivity
  have ha3 : 0 < (9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4 := by
    have := cbrt2_pos; positivity
  have hpois := poisson_gaussian_3d ha1 ha2 ha3
    (((t1 - t2) / (t1 + 2 * t2)) * cbrt2)
    (((t1 - t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
    (((t1 - t2) / (2 * t1 + t2)) * cbrt2)
    α1 α2 α3 β1 β2 β3
  have hLHS : heckeThetaCubic t1 t2 α1 α2 α3 β1 β2 β3 =
      ∑' n3 : ℤ, ∑' n2 : ℤ, ∑' n1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyQuad3
            (t1 + 2 * t2)
            ((3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
            ((9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4)
            (((t1 - t2) / (t1 + 2 * t2)) * cbrt2)
            (((t1 - t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
            (((t1 - t2) / (2 * t1 + t2)) * cbrt2)
            ((n1 : ℝ) + α1) ((n2 : ℝ) + α2) ((n3 : ℝ) + α3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((β1 : ℂ) * (n1 : ℂ) + (β2 : ℂ) * (n2 : ℂ) + (β3 : ℂ) * (n3 : ℂ))) := by
    unfold heckeThetaCubic
    apply tsum_congr; intro n3
    apply tsum_congr; intro n2
    apply tsum_congr; intro n1
    rw [cubicHeckeQuad_eq_choleskyQuad3 ht1 ht2]
  have hRHS :
      (∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (choleskyDualQuad3
            (t1 + 2 * t2)
            ((3 * t2 * (2 * t1 + t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
            ((9 * t1 * t2 / (2 * t1 + t2)) * cbrt2 ^ 4)
            (((t1 - t2) / (t1 + 2 * t2)) * cbrt2)
            (((t1 - t2) / (t1 + 2 * t2)) * cbrt2 ^ 2)
            (((t1 - t2) / (2 * t1 + t2)) * cbrt2)
            ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
             (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ)))) =
      ∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (cubicDualQuad t1 t2 ((m1 : ℝ) - β1) ((m2 : ℝ) - β2) ((m3 : ℝ) - β3) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((α1 : ℂ) * (((m1 : ℝ) - β1 : ℝ) : ℂ) + (α2 : ℂ) * (((m2 : ℝ) - β2 : ℝ) : ℂ) +
             (α3 : ℂ) * (((m3 : ℝ) - β3 : ℝ) : ℂ))) := by
    apply tsum_congr; intro m3
    apply tsum_congr; intro m2
    apply tsum_congr; intro m1
    rw [← cubicDualQuad_eq_choleskyDualQuad3 ht1 ht2]
  rw [hLHS, hpois, hRHS, cholesky_det_cubic ht1 ht2]
  have hdet_sqrt : Real.sqrt (108 * t1 * t2 ^ 2) = Real.sqrt 108 * Real.sqrt t1 * t2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ht2.le]
  rw [hdet_sqrt]

end

end HeathBrown2001
