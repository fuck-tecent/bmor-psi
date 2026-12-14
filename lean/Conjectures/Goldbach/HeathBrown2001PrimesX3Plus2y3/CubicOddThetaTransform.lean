import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicDedekindContinuation

/-!
# Holomorphic Continuation of Odd Real Ray-Class L-Functions on `K = Q(2^(1/3))`

This file proves the holomorphic continuation to `{Re(s) > 0}` for odd ray-class L-functions
`L(s, χ, 0, 0)` where `χ.val CubicInt.fundUnit = 1` and `χ.val (-1) = -1`:

1. Directional derivative of `heckeThetaCubic_transform` along the real-embedding unit vector
   `e0 = (1/3, 1/(3*cbrt2), 1/(3*cbrt2^2))` (`heckeThetaCubic_odd_transform`).
2. Odd theta function `rayThetaOdd χ x w` with `x > 0` and `x < 0` super-exponential bounds.
3. Mellin unfolding (`rayThetaOdd_mellin_eq_rayHeckeL`) via `integral_unitFold_cubic` at `α = 1/2`.
4. Holomorphic continuation `exists_holomorphic_ext_rayHeckeL_odd` to `{s : ℂ | 0 < s.re}`.
-/

namespace HeathBrown2001

open Complex MeasureTheory Filter Topology
open scoped Real

private instance : Countable CubicInt :=
  Function.Injective.countable (f := fun z : CubicInt => (z.a, z.b, z.c))
    (fun z1 z2 h => by
      cases z1; cases z2
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl)

/-! ### Section 1: Directional Derivative of the 3D Hecke Theta Transformation Law -/

noncomputable def e0_1 : ℝ := 1 / 3
noncomputable def e0_2 : ℝ := 1 / (3 * cbrt2)
noncomputable def e0_3 : ℝ := 1 / (3 * cbrt2 ^ 2)

noncomputable def dualSigma0 (m1 m2 m3 : ℝ) : ℝ :=
  e0_1 * m1 + e0_2 * m2 + e0_3 * m3

lemma sigma0R_shift_e0 (x1 x2 x3 τ : ℝ) :
    sigma0R (x1 + τ * e0_1) (x2 + τ * e0_2) (x3 + τ * e0_3) = sigma0R x1 x2 x3 + τ := by
  unfold sigma0R e0_1 e0_2 e0_3
  have hc : cbrt2 ≠ 0 := cbrt2_pos.ne'
  field_simp [hc]; ring

lemma sigma1NormSqR_shift_e0 (x1 x2 x3 τ : ℝ) :
    sigma1NormSqR (x1 + τ * e0_1) (x2 + τ * e0_2) (x3 + τ * e0_3) = sigma1NormSqR x1 x2 x3 := by
  unfold sigma1NormSqR e0_1 e0_2 e0_3
  have hc : cbrt2 ≠ 0 := cbrt2_pos.ne'
  congr 1
  · congr 1; field_simp [hc]; ring
  · congr 1; congr 1; field_simp [hc]; ring

lemma cubicHeckeQuad_shift_e0 (t1 t2 x1 x2 x3 τ : ℝ) :
    cubicHeckeQuad t1 t2 (x1 + τ * e0_1) (x2 + τ * e0_2) (x3 + τ * e0_3) =
      t1 * (sigma0R x1 x2 x3 + τ) ^ 2 + 2 * t2 * sigma1NormSqR x1 x2 x3 := by
  unfold cubicHeckeQuad
  rw [sigma0R_shift_e0, sigma1NormSqR_shift_e0]

/-- Elementary Gaussian absorption inequality: `|y| * exp(-c * y^2) ≤ (1 / √c) * exp(-(c/2) * y^2)`
    for all `c > 0` and `y : ℝ`. -/
lemma abs_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    |y| * Real.exp (-c * y ^ 2) ≤ (1 / Real.sqrt c) * Real.exp (-(c / 2) * y ^ 2) := by
  have h1 : Real.sqrt c * |y| ≤ Real.exp ((c / 2) * y ^ 2) := by
    have hsq : (Real.sqrt c * |y|) ^ 2 = c * y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, sq_abs]
    have hle1 : Real.sqrt c * |y| ≤ 1 + (c / 2) * y ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt c * |y| - 1), hsq]
    exact hle1.trans (by linarith [Real.add_one_le_exp ((c / 2) * y ^ 2)])
  have h2 : |y| ≤ (1 / Real.sqrt c) * Real.exp ((c / 2) * y ^ 2) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hc), mul_comm]
    exact h1
  calc |y| * Real.exp (-c * y ^ 2)
      ≤ ((1 / Real.sqrt c) * Real.exp ((c / 2) * y ^ 2)) * Real.exp (-c * y ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (1 / Real.sqrt c) * Real.exp (-(c / 2) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma norm_dualSigma0_le (m1 m2 m3 : ℝ) :
    |dualSigma0 m1 m2 m3| ≤ (1 / 3) * (|m1| + |m2| + |m3|) := by
  unfold dualSigma0 e0_1 e0_2 e0_3
  have hc1 : (1 : ℝ) ≤ cbrt2 := by
    have h3 : (1 : ℝ) ^ 3 ≤ cbrt2 ^ 3 := by rw [cbrt2_pow_three]; norm_num
    nlinarith [sq_nonneg cbrt2, cbrt2_pos]
  have hcpos : 0 < cbrt2 := cbrt2_pos
  have he2 : 1 / (3 * cbrt2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he3 : 1 / (3 * cbrt2 ^ 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hcpos]
  calc |1 / 3 * m1 + 1 / (3 * cbrt2) * m2 + 1 / (3 * cbrt2 ^ 2) * m3|
      ≤ |1 / 3 * m1 + 1 / (3 * cbrt2) * m2| + |1 / (3 * cbrt2 ^ 2) * m3| := abs_add_le _ _
    _ ≤ |1 / 3 * m1| + |1 / (3 * cbrt2) * m2| + |1 / (3 * cbrt2 ^ 2) * m3| := by
        linarith [abs_add_le (1 / 3 * m1) (1 / (3 * cbrt2) * m2)]
    _ = (1 / 3) * |m1| + (1 / (3 * cbrt2)) * |m2| + (1 / (3 * cbrt2 ^ 2)) * |m3| := by
        rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 * cbrt2)),
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 * cbrt2 ^ 2))]
    _ ≤ (1 / 3) * |m1| + (1 / 3) * |m2| + (1 / 3) * |m3| := by
        nlinarith [abs_nonneg m2, abs_nonneg m3]
    _ = _ := by ring

lemma abs_sum_triple_le_one_add_sq (a b c : ℝ) :
    |a| + |b| + |c| ≤ 3 + a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (|a| - 1), sq_nonneg (|b| - 1), sq_nonneg (|c| - 1),
    sq_abs a, sq_abs b, sq_abs c]

lemma one_add_sq_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (hx : 0 ≤ x) :
    (3 + x) * Real.exp (-δ * x) ≤ (3 + 2 / δ) * Real.exp (-(δ / 2) * x) := by
  have h1 : (δ / 2) * x ≤ Real.exp ((δ / 2) * x) := by
    linarith [Real.add_one_le_exp ((δ / 2) * x)]
  have h2 : x ≤ (2 / δ) * Real.exp ((δ / 2) * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  have h3 : 3 + x ≤ (3 + 2 / δ) * Real.exp ((δ / 2) * x) := by
    have hexp1 : 1 ≤ Real.exp ((δ / 2) * x) := Real.one_le_exp (by positivity)
    nlinarith
  calc (3 + x) * Real.exp (-δ * x)
      ≤ ((3 + 2 / δ) * Real.exp ((δ / 2) * x)) * Real.exp (-δ * x) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (3 + 2 / δ) * Real.exp (-(δ / 2) * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma summable_rexp_triple_sq_ord {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ × ℤ × ℤ =>
      Real.exp (-c * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) :=
  (summable_rexp_triple_sq hc).congr fun m => by congr 1; ring

/-- Summability of `exp(-c * (m1^2 + m2^2 + m3^2))` with a shifted center `(α1, α2, α3)`. -/
lemma summable_rexp_triple_shift_sq {c : ℝ} (hc : 0 < c) (α1 α2 α3 : ℝ) :
    Summable (fun m : ℤ × ℤ × ℤ =>
      Real.exp (-c * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2))) := by
  have hbase := (summable_rexp_triple_sq_ord (by linarith : 0 < c / 2)).mul_left
    (Real.exp (c * (α1 ^ 2 + α2 ^ 2 + α3 ^ 2)))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) hbase
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (m.1 : ℝ) ^ 2 / 2 - α1 ^ 2 ≤ ((m.1 : ℝ) + α1) ^ 2 := by
    nlinarith [sq_nonneg ((m.1 : ℝ) + 2 * α1)]
  have h2 : (m.2.1 : ℝ) ^ 2 / 2 - α2 ^ 2 ≤ ((m.2.1 : ℝ) + α2) ^ 2 := by
    nlinarith [sq_nonneg ((m.2.1 : ℝ) + 2 * α2)]
  have h3 : (m.2.2 : ℝ) ^ 2 / 2 - α3 ^ 2 ≤ ((m.2.2 : ℝ) + α3) ^ 2 := by
    nlinarith [sq_nonneg ((m.2.2 : ℝ) + 2 * α3)]
  nlinarith

/-- Iterated `tsum` over `ℤ` equals triple-product `tsum` for a summable `ℤ × ℤ × ℤ → ℂ` family. -/
private lemma tsum_triple_eq_iter {f : ℤ × ℤ × ℤ → ℂ} (hf : Summable f) :
    (∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ, f (m1, m2, m3)) = ∑' m : ℤ × ℤ × ℤ, f m := by
  let e : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun q => (q.2.2, q.2.1, q.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hfe : Summable (fun p : ℤ × (ℤ × ℤ) => f (p.2.2, p.2.1, p.1)) :=
    (hf.comp_injective e.injective).congr fun _ => rfl
  rw [← Equiv.tsum_eq e]
  have hcongr : (∑' p : ℤ × (ℤ × ℤ), f (e p)) = ∑' p : ℤ × (ℤ × ℤ), f (p.2.2, p.2.1, p.1) :=
    tsum_congr fun _ => rfl
  rw [hcongr, hfe.tsum_prod]
  refine tsum_congr fun m3 => ?_
  have hf2 : Summable (fun p : ℤ × ℤ => f (p.2, p.1, m3)) :=
    (hfe.comp_injective (i := fun p : ℤ × ℤ => (m3, p))
      (fun a b h => (Prod.mk.inj h).2)).congr fun _ => rfl
  exact hf2.tsum_prod.symm

/-- **Odd Hecke Theta Transformation Law**:
    Taking the directional derivative of `heckeThetaCubic_transform` along `e0` at `β = 0` yields:
    `∑_{m ∈ ℤ^3} σ₀(m + α) * exp(-π Q_{t1,t2}(m + α)) =`
    `(-I / (√108 * t1 * √t1 * t2)) * ∑_{m ∈ ℤ^3} dualSigma0(m) * exp(-π Q*_{t1,t2}(m) + 2πi (α · m))`. -/
theorem heckeThetaCubic_odd_transform {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (α1 α2 α3 : ℝ) :
    (∑' m : ℤ × ℤ × ℤ,
      ((sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) : ℝ) : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)) : ℂ)) =
      (-Complex.I / ((Real.sqrt 108 * t1 * Real.sqrt t1 * t2 : ℝ) : ℂ)) *
        ∑' m : ℤ × ℤ × ℤ,
          (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((α1 : ℂ) * (m.1 : ℂ) + (α2 : ℂ) * (m.2.1 : ℂ) + (α3 : ℂ) * (m.2.2 : ℂ))) := by
  let tmin : ℝ := min t1 t2
  have htmin : 0 < tmin := lt_min ht1 ht2
  let gL : (ℤ × ℤ × ℤ) → ℝ → ℂ := fun m τ =>
    (Real.exp (-Real.pi * cubicHeckeQuad t1 t2
      ((m.1 : ℝ) + (α1 + τ * e0_1)) ((m.2.1 : ℝ) + (α2 + τ * e0_2)) ((m.2.2 : ℝ) + (α3 + τ * e0_3))) : ℂ)
  let gL' : (ℤ × ℤ × ℤ) → ℝ → ℂ := fun m τ =>
    ((-2 * Real.pi * t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) *
      Real.exp (-Real.pi * cubicHeckeQuad t1 t2
        ((m.1 : ℝ) + (α1 + τ * e0_1)) ((m.2.1 : ℝ) + (α2 + τ * e0_2)) ((m.2.2 : ℝ) + (α3 + τ * e0_3))) : ℝ) : ℂ)
  let gR : (ℤ × ℤ × ℤ) → ℝ → ℂ := fun m τ =>
    Complex.exp (-(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        (((α1 + τ * e0_1 : ℝ) : ℂ) * (m.1 : ℂ) + ((α2 + τ * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ) +
         ((α3 + τ * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ)))
  let gR' : (ℤ × ℤ × ℤ) → ℝ → ℂ := fun m τ =>
    (2 * (Real.pi : ℂ) * Complex.I * (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ)) * gR m τ
  have hQ_eq : ∀ (m : ℤ × ℤ × ℤ) (τ : ℝ),
      cubicHeckeQuad t1 t2 ((m.1 : ℝ) + (α1 + τ * e0_1)) ((m.2.1 : ℝ) + (α2 + τ * e0_2))
        ((m.2.2 : ℝ) + (α3 + τ * e0_3)) =
      t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) ^ 2 +
        2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) := by
    intro m τ
    have h1 : (m.1 : ℝ) + (α1 + τ * e0_1) = ((m.1 : ℝ) + α1) + τ * e0_1 := by ring
    have h2 : (m.2.1 : ℝ) + (α2 + τ * e0_2) = ((m.2.1 : ℝ) + α2) + τ * e0_2 := by ring
    have h3 : (m.2.2 : ℝ) + (α3 + τ * e0_3) = ((m.2.2 : ℝ) + α3) + τ * e0_3 := by ring
    rw [h1, h2, h3, cubicHeckeQuad_shift_e0]
  have hsum_L : ∀ τ : ℝ, Summable (fun m => gL m τ) := by
    intro τ
    rw [← summable_norm_iff]
    have hbase := summable_rexp_triple_shift_sq (c := Real.pi * tmin) (by positivity)
      (α1 + τ * e0_1) (α2 + τ * e0_2) (α3 + τ * e0_3)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hbase
    dsimp only [gL]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hq := cubicHeckeQuad_diag_ge htmin (min_le_left t1 t2) (min_le_right t1 t2)
      ((m.1 : ℝ) + (α1 + τ * e0_1)) ((m.2.1 : ℝ) + (α2 + τ * e0_2)) ((m.2.2 : ℝ) + (α3 + τ * e0_3))
    have hS_nn : 0 ≤ ((m.1 : ℝ) + (α1 + τ * e0_1)) ^ 2 + ((m.2.1 : ℝ) + (α2 + τ * e0_2)) ^ 2 +
        ((m.2.2 : ℝ) + (α3 + τ * e0_3)) ^ 2 := by positivity
    have hq1 : tmin * (((m.1 : ℝ) + (α1 + τ * e0_1)) ^ 2 + ((m.2.1 : ℝ) + (α2 + τ * e0_2)) ^ 2 +
        ((m.2.2 : ℝ) + (α3 + τ * e0_3)) ^ 2) ≤
        cubicHeckeQuad t1 t2 ((m.1 : ℝ) + (α1 + τ * e0_1)) ((m.2.1 : ℝ) + (α2 + τ * e0_2))
          ((m.2.2 : ℝ) + (α3 + τ * e0_3)) := by nlinarith [hq, htmin, hS_nn]
    nlinarith [Real.pi_pos, hq1]
  let tmax : ℝ := max t1 t2
  have htmax : 0 < tmax := lt_max_of_lt_left ht1
  have hsum_R : ∀ τ : ℝ, Summable (fun m => gR m τ) := by
    intro τ
    rw [← summable_norm_iff]
    have hbase := summable_rexp_triple_sq_ord (c := Real.pi / (12 * tmax)) (by positivity)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hbase
    dsimp only [gR]
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (((α1 + τ * e0_1 : ℝ) : ℂ) * (m.1 : ℂ) + ((α2 + τ * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ) +
           ((α3 + τ * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ))).re =
        -Real.pi * cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hq := cubicDualQuad_diag_ge ht1 ht2 (le_max_left t1 t2) (le_max_right t1 t2)
      (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)
    have hpi_mul : Real.pi * ((1 / (12 * tmax)) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) =
        (Real.pi / (12 * tmax)) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) := by ring
    nlinarith [Real.pi_pos, hq, hpi_mul]
  have hfeq : ∀ τ : ℝ, (∑' m : ℤ × ℤ × ℤ, gL m τ) =
      ((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ, gR m τ := by
    intro τ
    rw [← tsum_triple_eq_iter (hsum_L τ), ← tsum_triple_eq_iter (hsum_R τ)]
    have htr := heckeThetaCubic_transform ht1 ht2 (α1 + τ * e0_1) (α2 + τ * e0_2) (α3 + τ * e0_3) 0 0 0
    have hlhs : heckeThetaCubic t1 t2 (α1 + τ * e0_1) (α2 + τ * e0_2) (α3 + τ * e0_3) 0 0 0 =
        ∑' m3 : ℤ, ∑' m2 : ℤ, ∑' m1 : ℤ, gL (m1, m2, m3) τ := by
      unfold heckeThetaCubic
      refine tsum_congr fun m3 => tsum_congr fun m2 => tsum_congr fun m1 => ?_
      dsimp only [gL]
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_mul]
    rw [← hlhs, htr]
    refine congrArg (((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ) * ·) ?_
    refine tsum_congr fun m3 => tsum_congr fun m2 => tsum_congr fun m1 => ?_
    dsimp only [gR]
    simp only [sub_zero, Complex.ofReal_intCast]
  have hderiv_L : HasDerivAt (fun τ : ℝ => ∑' m : ℤ × ℤ × ℤ, gL m τ)
      (∑' m : ℤ × ℤ × ℤ, gL' m 0) 0 := by
    let cL : ℝ := Real.pi * tmin / 4
    have hcL : 0 < cL := by positivity
    let CL : ℝ := (2 * Real.pi * t1 / Real.sqrt (Real.pi * t1)) * Real.exp (Real.pi * t1 / 4)
    let uL : (ℤ × ℤ × ℤ) → ℝ := fun m =>
      CL * Real.exp (-cL * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2))
    have huL : Summable uL := (summable_rexp_triple_shift_sq hcL α1 α2 α3).mul_left CL
    refine hasDerivAt_tsum_of_isPreconnected huL isOpen_Ioo isPreconnected_Ioo
      (t := Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (y₀ := 0) (fun m τ _ => ?_) (fun m τ hτ => ?_)
      (by norm_num) (hsum_L 0) (by norm_num)
    · have hreal : HasDerivAt (fun r : ℝ =>
          Real.exp (-Real.pi * (t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + r) ^ 2 +
            2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3))))
          (-2 * Real.pi * t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) *
            Real.exp (-Real.pi * (t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) ^ 2 +
              2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)))) τ := by
        have hlin : HasDerivAt (fun r : ℝ => sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + r) 1 τ :=
          (hasDerivAt_id τ).const_add _
        have hsq := hlin.pow 2
        have harg : HasDerivAt (fun r : ℝ =>
            -Real.pi * (t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + r) ^ 2 +
              2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)))
            (-2 * Real.pi * t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ)) τ := by
          convert ((hsq.const_mul t1).add_const (2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3))).const_mul (-Real.pi) using 1
          ring
        convert harg.exp using 1; ring
      have hofR : HasDerivAt (fun r : ℝ =>
          (Real.exp (-Real.pi * (t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + r) ^ 2 +
            2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3))) : ℂ))
          ((-2 * Real.pi * t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) *
            Real.exp (-Real.pi * (t1 * (sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) + τ) ^ 2 +
              2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3))) : ℝ) : ℂ) τ :=
        hreal.ofReal_comp
      convert hofR using 1
      · funext r; dsimp only [gL]; rw [hQ_eq]
      · dsimp only [gL']; rw [hQ_eq]
    · dsimp only [gL', uL, CL, cL]
      rw [hQ_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_neg (by nlinarith [Real.pi_pos, ht1] : -2 * Real.pi * t1 < 0),
          show -(-2 * Real.pi * t1) = 2 * Real.pi * t1 by ring, abs_of_pos (Real.exp_pos _)]
      set s0 : ℝ := sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)
      set s1 : ℝ := sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)
      have habs := abs_mul_exp_neg_sq_le (c := Real.pi * t1) (by positivity) (s0 + τ)
      have hexp_split : Real.exp (-Real.pi * (t1 * (s0 + τ) ^ 2 + 2 * t2 * s1)) =
          Real.exp (-(Real.pi * t1) * (s0 + τ) ^ 2) * Real.exp (-Real.pi * (2 * t2 * s1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq_lb : s0 ^ 2 / 2 - 1 / 2 ≤ (s0 + τ) ^ 2 := by
        have hτ2 : τ ^ 2 ≤ 1 / 4 := by nlinarith [hτ.1, hτ.2]
        nlinarith [sq_nonneg (s0 + 2 * τ)]
      have hq_lb : Real.pi * tmin / 4 * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2) ≤
          (Real.pi * t1 / 2) * (s0 ^ 2 / 2) + Real.pi * (2 * t2 * s1) := by
        have hdiag := cubicHeckeQuad_diag_ge htmin (min_le_left t1 t2) (min_le_right t1 t2)
          ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)
        unfold cubicHeckeQuad at hdiag
        have hS_nn : 0 ≤ ((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2 := by positivity
        have h1 : tmin * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2) ≤
            t1 * s0 ^ 2 + 2 * t2 * s1 := by
          change _ ≤ t1 * sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) ^ 2 +
            2 * t2 * sigma1NormSqR ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)
          nlinarith [hdiag, htmin, hS_nn]
        have hs1_nn : 0 ≤ s1 := by unfold s1 sigma1NormSqR; positivity
        have h2 : (1 / 4 : ℝ) * (t1 * s0 ^ 2 + 2 * t2 * s1) ≤ (t1 / 2) * (s0 ^ 2 / 2) + 2 * t2 * s1 := by
          nlinarith [ht2, hs1_nn]
        have h3 : (tmin / 4) * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2) ≤
            (t1 / 2) * (s0 ^ 2 / 2) + 2 * t2 * s1 := by linarith
        nlinarith [Real.pi_pos, h3]
      calc 2 * Real.pi * t1 * |s0 + τ| * Real.exp (-Real.pi * (t1 * (s0 + τ) ^ 2 + 2 * t2 * s1))
          = 2 * Real.pi * t1 * (|s0 + τ| * Real.exp (-(Real.pi * t1) * (s0 + τ) ^ 2)) *
              Real.exp (-Real.pi * (2 * t2 * s1)) := by rw [hexp_split]; ring
        _ ≤ 2 * Real.pi * t1 * ((1 / Real.sqrt (Real.pi * t1)) * Real.exp (-(Real.pi * t1 / 2) * (s0 + τ) ^ 2)) *
              Real.exp (-Real.pi * (2 * t2 * s1)) := by
            gcongr
        _ = (2 * Real.pi * t1 / Real.sqrt (Real.pi * t1)) *
              Real.exp (-((Real.pi * t1 / 2) * (s0 + τ) ^ 2 + Real.pi * (2 * t2 * s1))) := by
            rw [show 2 * Real.pi * t1 * ((1 / Real.sqrt (Real.pi * t1)) *
                  Real.exp (-(Real.pi * t1 / 2) * (s0 + τ) ^ 2)) * Real.exp (-Real.pi * (2 * t2 * s1)) =
                (2 * Real.pi * t1 / Real.sqrt (Real.pi * t1)) *
                  (Real.exp (-(Real.pi * t1 / 2) * (s0 + τ) ^ 2) * Real.exp (-Real.pi * (2 * t2 * s1))) by ring,
                ← Real.exp_add]
            congr 2; ring
        _ ≤ (2 * Real.pi * t1 / Real.sqrt (Real.pi * t1)) *
              Real.exp (Real.pi * t1 / 4 -
                Real.pi * tmin / 4 * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2)) := by
            gcongr
            have hpi_sq : (Real.pi * t1 / 2) * (s0 ^ 2 / 2 - 1 / 2) ≤ (Real.pi * t1 / 2) * (s0 + τ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_lb (by positivity)
            linarith [hpi_sq, hq_lb]
        _ = (2 * Real.pi * t1 / Real.sqrt (Real.pi * t1)) * Real.exp (Real.pi * t1 / 4) *
              Real.exp (-(Real.pi * tmin / 4) * (((m.1 : ℝ) + α1) ^ 2 + ((m.2.1 : ℝ) + α2) ^ 2 + ((m.2.2 : ℝ) + α3) ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
  have hderiv_R : HasDerivAt (fun τ : ℝ => ∑' m : ℤ × ℤ × ℤ, gR m τ)
      (∑' m : ℤ × ℤ × ℤ, gR' m 0) 0 := by
    let δR : ℝ := Real.pi / (12 * tmax)
    have hδR : 0 < δR := by positivity
    let CR : ℝ := (2 * Real.pi / 3) * (3 + 2 / δR)
    let uR : (ℤ × ℤ × ℤ) → ℝ := fun m =>
      CR * Real.exp (-(δR / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))
    have huR : Summable uR := (summable_rexp_triple_sq_ord (by positivity)).mul_left CR
    refine hasDerivAt_tsum_of_isPreconnected huR isOpen_Ioo isPreconnected_Ioo
      (t := Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (y₀ := 0) (fun m τ _ => ?_) (fun m τ _ => ?_)
      (by norm_num) (hsum_R 0) (by norm_num)
    · have hlin : HasDerivAt (fun r : ℝ =>
          -(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (((α1 + r * e0_1 : ℝ) : ℂ) * (m.1 : ℂ) + ((α2 + r * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ) +
             ((α3 + r * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ)))
          (2 * (Real.pi : ℂ) * Complex.I * (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ)) τ := by
        have h_ofR : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
        have h1 : HasDerivAt (fun r : ℝ => ((α1 + r * e0_1 : ℝ) : ℂ) * (m.1 : ℂ)) ((e0_1 : ℂ) * (m.1 : ℂ)) τ := by
          have : (fun r : ℝ => ((α1 + r * e0_1 : ℝ) : ℂ) * (m.1 : ℂ)) =
              (fun r : ℝ => ((α1 : ℂ) + (r : ℂ) * (e0_1 : ℂ)) * (m.1 : ℂ)) := by funext r; push_cast; rfl
          rw [this]
          convert (((h_ofR.mul_const (e0_1 : ℂ)).const_add (α1 : ℂ)).mul_const (m.1 : ℂ)) using 1; ring
        have h2 : HasDerivAt (fun r : ℝ => ((α2 + r * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ)) ((e0_2 : ℂ) * (m.2.1 : ℂ)) τ := by
          have : (fun r : ℝ => ((α2 + r * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ)) =
              (fun r : ℝ => ((α2 : ℂ) + (r : ℂ) * (e0_2 : ℂ)) * (m.2.1 : ℂ)) := by funext r; push_cast; rfl
          rw [this]
          convert (((h_ofR.mul_const (e0_2 : ℂ)).const_add (α2 : ℂ)).mul_const (m.2.1 : ℂ)) using 1; ring
        have h3 : HasDerivAt (fun r : ℝ => ((α3 + r * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ)) ((e0_3 : ℂ) * (m.2.2 : ℂ)) τ := by
          have : (fun r : ℝ => ((α3 + r * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ)) =
              (fun r : ℝ => ((α3 : ℂ) + (r : ℂ) * (e0_3 : ℂ)) * (m.2.2 : ℂ)) := by funext r; push_cast; rfl
          rw [this]
          convert (((h_ofR.mul_const (e0_3 : ℂ)).const_add (α3 : ℂ)).mul_const (m.2.2 : ℂ)) using 1; ring
        convert (((h1.add h2).add h3).const_mul (2 * (Real.pi : ℂ) * Complex.I)).const_add _ using 1
        unfold dualSigma0; push_cast; ring
      have hexp := hlin.cexp
      convert hexp using 1; dsimp only [gR']; ring
    · dsimp only [gR', gR, uR, CR]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (((α1 + τ * e0_1 : ℝ) : ℂ) * (m.1 : ℂ) + ((α2 + τ * e0_2 : ℝ) : ℂ) * (m.2.1 : ℂ) +
             ((α3 + τ * e0_3 : ℝ) : ℂ) * (m.2.2 : ℂ))).re =
          -Real.pi * cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      have hq := cubicDualQuad_diag_ge ht1 ht2 (le_max_left t1 t2) (le_max_right t1 t2)
        (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)
      have hds := (norm_dualSigma0_le (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)).trans
        (mul_le_mul_of_nonneg_left (abs_sum_triple_le_one_add_sq (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)) (by norm_num))
      have habs_exp := one_add_sq_mul_exp_le hδR ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) (by positivity)
      calc 2 * Real.pi * |dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)| *
              Real.exp (-Real.pi * cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ))
          ≤ 2 * Real.pi * ((1 / 3) * (3 + (m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) *
              Real.exp (-δR * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hds (by positivity))
              (Real.exp_le_exp.mpr (by
                have hpi_mul : Real.pi * ((1 / (12 * tmax)) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) =
                    δR * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) := by dsimp only [δR]; ring
                nlinarith [Real.pi_pos, hq, hpi_mul]))
              (Real.exp_pos _).le (by positivity)
        _ = (2 * Real.pi / 3) * ((3 + ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) *
              Real.exp (-δR * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) := by ring
        _ ≤ (2 * Real.pi / 3) * ((3 + 2 / δR) *
              Real.exp (-(δR / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left habs_exp (by positivity)
        _ = _ := by ring
  have hderiv_R_mul := hderiv_R.const_mul ((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ)
  have hderiv_L' : HasDerivAt (fun τ : ℝ =>
      ((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ) * ∑' m : ℤ × ℤ × ℤ, gR m τ)
      (∑' m : ℤ × ℤ × ℤ, gL' m 0) 0 := by
    convert hderiv_L using 1; funext τ; exact (hfeq τ).symm
  have heq_deriv := hderiv_L'.unique hderiv_R_mul
  have hlhs_fac : (∑' m : ℤ × ℤ × ℤ, gL' m 0) =
      ((-2 * Real.pi * t1 : ℝ) : ℂ) *
        ∑' m : ℤ × ℤ × ℤ,
          ((sigma0R ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3) : ℝ) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 ((m.1 : ℝ) + α1) ((m.2.1 : ℝ) + α2) ((m.2.2 : ℝ) + α3)) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [gL']
    simp only [zero_mul, add_zero]
    push_cast; ring
  have hrhs_fac : (∑' m : ℤ × ℤ × ℤ, gR' m 0) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑' m : ℤ × ℤ × ℤ,
          (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (cubicDualQuad t1 t2 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((α1 : ℂ) * (m.1 : ℂ) + (α2 : ℂ) * (m.2.1 : ℂ) + (α3 : ℂ) * (m.2.2 : ℂ))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [gR', gR]
    simp only [zero_mul, add_zero]
    ring
  rw [hlhs_fac, hrhs_fac] at heq_deriv
  have hcne : ((-2 * Real.pi * t1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [Real.pi_pos, ht1])
  have hdiv := congrArg (fun z : ℂ => z / ((-2 * Real.pi * t1 : ℝ) : ℂ)) heq_deriv
  rw [mul_div_cancel_left₀ _ hcne] at hdiv
  rw [hdiv]
  have hcoeff : ((1 / (Real.sqrt 108 * Real.sqrt t1 * t2) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
      ((-2 * Real.pi * t1 : ℝ) : ℂ) =
      -Complex.I / ((Real.sqrt 108 * t1 * Real.sqrt t1 * t2 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have ht1c : (t1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht1.ne'
    have hst1c : (Real.sqrt t1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht1).ne'
    have ht2c : (t2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht2.ne'
    have hs108 : (Real.sqrt 108 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi, ht1c, hst1c, ht2c, hs108]
  rw [← hcoeff]; ring

/-! ### Section 2: Odd Ray-Class Theta Function and Bounds -/

/-- Weighted odd ray-class theta function `θ_odd(χ; x, w)` for `χ(-1) = -1`. -/
noncomputable def rayThetaOdd {M : ℕ} (χ : RayChar M) (x w : ℝ) : ℂ :=
  (Real.exp ((x - 2 * w) / 2) : ℂ) *
    ∑' z : CubicInt, χ.val z * (sigmaReal z : ℂ) *
      (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)

/-- Dual odd theta tail (the `m = (0,0,0)` term vanishes automatically since `dualSigma0 0 0 0 = 0`). -/
noncomputable def dualThetaOddTail (M : ℕ) (r : CubicInt) (u w : ℝ) : ℂ :=
  ∑' m : ℤ × ℤ × ℤ,
    if m = (0, 0, 0) then (0 : ℂ)
    else (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) *
          (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (((r.a : ℝ) / (M : ℝ) : ℂ) * (m.1 : ℂ) +
           ((r.b : ℝ) / (M : ℝ) : ℂ) * (m.2.1 : ℂ) +
           ((r.c : ℝ) / (M : ℝ) : ℂ) * (m.2.2 : ℂ)))

lemma exists_rayThetaOdd_pos_bound {M : ℕ} (χ : RayChar M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w : ℝ, 0 < x → w ∈ Set.Ioc 0 (Real.log eps0) →
      ‖rayThetaOdd χ x w‖ ≤ C * Real.exp (-(3 * Real.pi / 4) * Real.exp x) := by
  let c0 : ℝ := Real.pi * Real.exp (-2 * Real.log eps0) / 4
  have hc0 : 0 < c0 := by positivity
  have hsum0 : Summable (fun z : CubicInt => Real.exp (-c0 * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) :=
    summable_rexp_cubicInt_sq hc0
  refine ⟨(1 / Real.sqrt Real.pi) * ∑' z : CubicInt,
      Real.exp (-c0 * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)),
    mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le), fun x w hx hw => ?_⟩
  unfold rayThetaOdd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hterm : ∀ z : CubicInt,
      Real.exp ((x - 2 * w) / 2) *
        ‖χ.val z * (sigmaReal z : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ ≤
      ((1 / Real.sqrt Real.pi) * Real.exp (-(3 * Real.pi / 4) * Real.exp x)) *
        Real.exp (-c0 * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp only [map_zero, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
      positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      have hchi : ‖χ.val z‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime z.norm.natAbs M
        · rw [χ.norm_eq_one_of_coprime z hcop]
        · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
      have hq_exp := cubicHeckeQuad_ge_three_mul_exp hz x w
      have hq_diag : Real.exp (-2 * Real.log eps0) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2) ≤
          cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
        have h1 : Real.exp (-2 * Real.log eps0) ≤ Real.exp (x - 2 * w) :=
          Real.exp_le_exp.mpr (by linarith [hx, hw.2])
        have h2 : Real.exp (-2 * Real.log eps0) ≤ Real.exp (x + w) :=
          Real.exp_le_exp.mpr (by linarith [hx, hw.1, log_eps0_pos])
        have hq3 := cubicHeckeQuad_diag_ge (Real.exp_pos _) h1 h2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)
        nlinarith [Real.exp_pos (-2 * Real.log eps0), sq_nonneg (z.a : ℝ), sq_nonneg (z.b : ℝ), sq_nonneg (z.c : ℝ)]
      set y : ℝ := Real.exp ((x - 2 * w) / 2) * sigmaReal z
      have hy_sq : y ^ 2 = Real.exp (x - 2 * w) * sigmaReal z ^ 2 := by
        dsimp only [y]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have habs := abs_mul_exp_neg_sq_le Real.pi_pos y
      have hQ_ge_y2 : y ^ 2 ≤ cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
        rw [hy_sq]; unfold cubicHeckeQuad
        rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
        have hs1 : 0 ≤ sigma1NormSq z := sigma1NormSq_nonneg z
        nlinarith [Real.exp_pos (x + w)]
      have hQ_split : Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) =
          Real.exp (-Real.pi * y ^ 2) *
          Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((x - 2 * w) / 2) * (‖χ.val z‖ * |sigmaReal z| *
              Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)))
          ≤ Real.exp ((x - 2 * w) / 2) * (1 * |sigmaReal z| *
              Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by gcongr
        _ = (|y| * Real.exp (-Real.pi * y ^ 2)) *
              Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
            rw [one_mul, hQ_split, show |y| = Real.exp ((x - 2 * w) / 2) * |sigmaReal z| by
              dsimp only [y]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]]
            ring
        _ ≤ ((1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) * y ^ 2)) *
              Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) :=
            mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
        _ = (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) *
              cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) -
              (Real.pi / 2) * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) *
              cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) := by
            gcongr; nlinarith [Real.pi_pos, hQ_ge_y2]
        _ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(3 * Real.pi / 4) * Real.exp x -
              c0 * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) := by
            gcongr; dsimp only [c0]; nlinarith [Real.pi_pos, hq_exp, hq_diag]
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have hsum_norm : Summable (fun z : CubicInt =>
      ‖χ.val z * (sigmaReal z : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖) := by
    have hmul := (hsum0.mul_left ((1 / Real.sqrt Real.pi) * Real.exp (-(3 * Real.pi / 4) * Real.exp x))).mul_left
      (Real.exp (-(x - 2 * w) / 2))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hmul
    have h1 := hterm z
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(x - 2 * w) / 2)).le
    rw [← mul_assoc, ← Real.exp_add, show -(x - 2 * w) / 2 + (x - 2 * w) / 2 = 0 by ring,
        Real.exp_zero, one_mul] at h2
    exact h2
  calc Real.exp ((x - 2 * w) / 2) * ‖∑' z : CubicInt, _‖
      ≤ Real.exp ((x - 2 * w) / 2) * ∑' z : CubicInt, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) (Real.exp_pos _).le
    _ = ∑' z : CubicInt, Real.exp ((x - 2 * w) / 2) * ‖_‖ := (tsum_mul_left).symm
    _ ≤ ∑' z : CubicInt, ((1 / Real.sqrt Real.pi) * Real.exp (-(3 * Real.pi / 4) * Real.exp x)) *
          Real.exp (-c0 * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) :=
        Summable.tsum_le_tsum hterm (hsum_norm.mul_left _) (hsum0.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

lemma exists_dualThetaOddTail_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : CubicInt) (u w : ℝ), 0 < u → w ∈ Set.Ioc 0 (Real.log eps0) →
      ‖dualThetaOddTail M r u w‖ ≤ C * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let c0 : ℝ := Real.pi / (24 * (M : ℝ) ^ 2 * eps0)
  have hc0 : 0 < c0 := by have := eps0_pos; positivity
  let C1 : ℝ := (1 / 3) * (3 + 2 / c0)
  have hC1 : 0 ≤ C1 := by positivity
  have hsum0 : Summable (fun m : ℤ × ℤ × ℤ =>
      Real.exp (-(c0 / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) :=
    summable_rexp_triple_sq_ord (by positivity)
  refine ⟨C1 * ∑' m : ℤ × ℤ × ℤ,
      Real.exp (-(c0 / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)),
    mul_nonneg hC1 (tsum_nonneg fun _ => (Real.exp_pos _).le), fun r u w hu hw => ?_⟩
  unfold dualThetaOddTail
  have hterm : ∀ m : ℤ × ℤ × ℤ,
      ‖if m = (0, 0, 0) then (0 : ℂ)
        else (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) *
              (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
                (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (((r.a : ℝ) / (M : ℝ) : ℂ) * (m.1 : ℂ) +
               ((r.b : ℝ) / (M : ℝ) : ℂ) * (m.2.1 : ℂ) +
               ((r.c : ℝ) / (M : ℝ) : ℂ) * (m.2.2 : ℂ)))‖ ≤
      (C1 * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)) *
        Real.exp (-(c0 / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) := by
    intro m
    split_ifs with hm
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) *
          (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (((r.a : ℝ) / (M : ℝ) : ℂ) * (m.1 : ℂ) +
           ((r.b : ℝ) / (M : ℝ) : ℂ) * (m.2.1 : ℂ) +
           ((r.c : ℝ) / (M : ℝ) : ℂ) * (m.2.2 : ℂ))).re =
        -Real.pi * cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
          (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      have hm_ne : m.1 ≠ 0 ∨ m.2.1 ≠ 0 ∨ m.2.2 ≠ 0 := by
        by_contra h; push Not at h
        exact hm (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      have hsq_ge1 : (1 : ℝ) ≤ (m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2 := by
        have h1 : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ (k : ℝ) ^ 2 := fun k hk => by
          have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk, sq_abs k]
          exact_mod_cast this
        rcases hm_ne with h | h | h
        · nlinarith [h1 m.1 h, sq_nonneg (m.2.1 : ℝ), sq_nonneg (m.2.2 : ℝ)]
        · nlinarith [h1 m.2.1 h, sq_nonneg (m.1 : ℝ), sq_nonneg (m.2.2 : ℝ)]
        · nlinarith [h1 m.2.2 h, sq_nonneg (m.1 : ℝ), sq_nonneg (m.2.1 : ℝ)]
      have hq_lb1 : (1 / (12 * (M : ℝ) ^ 2 * eps0)) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) ≤
          cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) := by
        have hle1 : (M : ℝ) ^ 2 * Real.exp (-u - 2 * w) ≤ (M : ℝ) ^ 2 * eps0 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_log eps0_pos]; exact Real.exp_le_exp.mpr (by linarith [hu, hw.1, log_eps0_pos])
        have hle2 : (M : ℝ) ^ 2 * Real.exp (-u + w) ≤ (M : ℝ) ^ 2 * eps0 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_log eps0_pos]; exact Real.exp_le_exp.mpr (by linarith [hu, hw.2])
        convert cubicDualQuad_diag_ge (by positivity) (by positivity) hle1 hle2
          (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) using 2
        ring
      have hq_lb2 : (1 / (24 * (M : ℝ) ^ 2)) * Real.exp u ≤
          cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
            (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) := by
        have h1 := cubicDualQuad_ge_inv_mul_exp hM hm_ne u w
        have h2 : (1 / (24 * (M : ℝ) ^ 2)) * Real.exp u ≤ (1 / (12 * (M : ℝ) ^ 2)) * Real.exp u := by
          have : 0 < (1 / (M : ℝ) ^ 2) * Real.exp u := by positivity
          have ha : (1 / (24 * (M : ℝ) ^ 2)) * Real.exp u = (1 / 24) * ((1 / (M : ℝ) ^ 2) * Real.exp u) := by ring
          have hb : (1 / (12 * (M : ℝ) ^ 2)) * Real.exp u = (1 / 12) * ((1 / (M : ℝ) ^ 2) * Real.exp u) := by ring
          linarith
        exact h2.trans h1
      have hds := (norm_dualSigma0_le (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)).trans
        (mul_le_mul_of_nonneg_left (abs_sum_triple_le_one_add_sq (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)) (by norm_num))
      have habs_exp := one_add_sq_mul_exp_le hc0 ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) (by positivity)
      have hexp_le : Real.exp (-Real.pi * cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w))
            ((M : ℝ) ^ 2 * Real.exp (-u + w)) (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)) ≤
          Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) *
            Real.exp (-c0 * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (Real.pi / 2) * ((1 / (12 * (M : ℝ) ^ 2 * eps0)) *
            ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) =
            c0 * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2) := by dsimp only [c0]; ring
        have h2 : (Real.pi / 2) * ((1 / (24 * (M : ℝ) ^ 2)) * Real.exp u) =
            (Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u := by ring
        nlinarith [Real.pi_pos, hq_lb1, hq_lb2, h1, h2]
      calc |dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ)| * Real.exp (-Real.pi * _)
          ≤ ((1 / 3) * (3 + ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) *
              (Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) *
                Real.exp (-c0 * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) :=
            mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
        _ = (1 / 3) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) *
              ((3 + ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) *
                Real.exp (-c0 * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) := by ring
        _ ≤ (1 / 3) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) *
              ((3 + 2 / c0) * Real.exp (-(c0 / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left habs_exp (by positivity)
        _ = _ := by dsimp only [C1]; ring
  have hsum_norm : Summable (fun m : ℤ × ℤ × ℤ =>
      ‖if m = (0, 0, 0) then (0 : ℂ)
        else (dualSigma0 (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) *
              (cubicDualQuad ((M : ℝ) ^ 2 * Real.exp (-u - 2 * w)) ((M : ℝ) ^ 2 * Real.exp (-u + w))
                (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (((r.a : ℝ) / (M : ℝ) : ℂ) * (m.1 : ℂ) +
               ((r.b : ℝ) / (M : ℝ) : ℂ) * (m.2.1 : ℂ) +
               ((r.c : ℝ) / (M : ℝ) : ℂ) * (m.2.2 : ℂ)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum0.mul_left _)
  calc ‖∑' m : ℤ × ℤ × ℤ, _‖
      ≤ ∑' m : ℤ × ℤ × ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℤ × ℤ × ℤ, (C1 * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)) *
          Real.exp (-(c0 / 2) * ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)) :=
        Summable.tsum_le_tsum hterm hsum_norm (hsum0.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- Dual transformation of `rayThetaOdd χ (-u) w` for any `M ≥ 1` and `χ : RayChar M`. -/
lemma rayThetaOdd_neg {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (u w : ℝ) :
    rayThetaOdd χ (-u) w =
      (-Complex.I / ((Real.sqrt 108 * (M : ℝ) ^ 4 : ℝ) : ℂ)) *
        (Real.exp (3 * u / 2) : ℂ) * (Real.exp (u / 2 + w) : ℂ) *
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set t1 : ℝ := Real.exp (-u - 2 * w)
  set t2 : ℝ := Real.exp (-u + w)
  have ht1 : 0 < t1 := Real.exp_pos _
  have ht2 : 0 < t2 := Real.exp_pos _
  have hnatCast : ∀ n : ℕ, (n : CubicInt) = ⟨(n : ℤ), 0, 0⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      push_cast; rw [ih]
      exact CubicInt.ext (by simp [CubicInt.add_a]) (by simp [CubicInt.add_b]) (by simp [CubicInt.add_c])
  have hdecomp : (∑' z : CubicInt, χ.val z * (sigmaReal z : ℂ) *
      (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) =
      ∑ r ∈ cubicUnitResidues M, χ.val r *
        ((M : ℝ) : ℂ) *
          ∑' m : ℤ × ℤ × ℤ,
            ((sigma0R ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
              ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
              (Real.exp (-Real.pi * cubicHeckeQuad ((M : ℝ) ^ 2 * t1) ((M : ℝ) ^ 2 * t2)
                ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
                ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ))) : ℂ) := by
    let eR : (CubicInt × {r : CubicInt // r ∈ cubicResidueFinset M}) ≃ CubicInt :=
      { toFun := fun p => (M : CubicInt) * p.1 + p.2.1
        invFun := fun z =>
          (⟨z.a / (M : ℤ), z.b / (M : ℤ), z.c / (M : ℤ)⟩,
           ⟨⟨z.a % (M : ℤ), z.b % (M : ℤ), z.c % (M : ℤ)⟩, by
             rw [mem_cubicResidueFinset_iff]
             have hM_int : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
             exact ⟨⟨Int.emod_nonneg _ hM_int.ne', Int.emod_lt_of_pos _ hM_int⟩,
               ⟨Int.emod_nonneg _ hM_int.ne', Int.emod_lt_of_pos _ hM_int⟩,
               ⟨Int.emod_nonneg _ hM_int.ne', Int.emod_lt_of_pos _ hM_int⟩⟩⟩)
        left_inv := fun ⟨k, ⟨r, hr⟩⟩ => by
          rw [mem_cubicResidueFinset_iff] at hr
          rcases hr with ⟨ha_r, hb_r, hc_r⟩
          have hM_int : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
          have hmul_c : ((M : CubicInt) * k + r).a = (M : ℤ) * k.a + r.a ∧
              ((M : CubicInt) * k + r).b = (M : ℤ) * k.b + r.b ∧
              ((M : CubicInt) * k + r).c = (M : ℤ) * k.c + r.c := by
            rw [hnatCast M]; exact ⟨by simp [CubicInt.mul_a, CubicInt.add_a],
              by simp [CubicInt.mul_b, CubicInt.add_b], by simp [CubicInt.mul_c, CubicInt.add_c]⟩
          refine Prod.ext (CubicInt.ext (by dsimp only; rw [hmul_c.1]; simp [Int.mul_add_ediv_left _ _ hM_int.ne', Int.ediv_eq_zero_of_lt, ha_r.1, ha_r.2])
            (by dsimp only; rw [hmul_c.2.1]; simp [Int.mul_add_ediv_left _ _ hM_int.ne', Int.ediv_eq_zero_of_lt, hb_r.1, hb_r.2])
            (by dsimp only; rw [hmul_c.2.2]; simp [Int.mul_add_ediv_left _ _ hM_int.ne', Int.ediv_eq_zero_of_lt, hc_r.1, hc_r.2]))
            (Subtype.ext (CubicInt.ext (by dsimp only; rw [hmul_c.1]; simp [Int.mul_add_emod_self_left, Int.emod_eq_of_lt, ha_r.1, ha_r.2])
              (by dsimp only; rw [hmul_c.2.1]; simp [Int.mul_add_emod_self_left, Int.emod_eq_of_lt, hb_r.1, hb_r.2])
              (by dsimp only; rw [hmul_c.2.2]; simp [Int.mul_add_emod_self_left, Int.emod_eq_of_lt, hc_r.1, hc_r.2])))
        right_inv := fun z => by
          rw [hnatCast M]
          exact CubicInt.ext (by simp [CubicInt.mul_a, CubicInt.add_a, Int.mul_ediv_add_emod])
            (by simp [CubicInt.mul_b, CubicInt.add_b, Int.mul_ediv_add_emod])
            (by simp [CubicInt.mul_c, CubicInt.add_c, Int.mul_ediv_add_emod]) }
    have hsum_z : Summable (fun z : CubicInt => χ.val z * (sigmaReal z : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) := by
      rw [← summable_norm_iff]
      let tmin : ℝ := min t1 t2
      have htmin : 0 < tmin := lt_min ht1 ht2
      have hbase := (summable_rexp_cubicInt_sq (c := Real.pi * tmin / 2) (by positivity)).mul_left
        (1 / Real.sqrt (Real.pi * t1))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hbase
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      have hchi : ‖χ.val z‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime z.norm.natAbs M
        · rw [χ.norm_eq_one_of_coprime z hcop]
        · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
      have habs := abs_mul_exp_neg_sq_le (c := Real.pi * t1) (by positivity) (sigmaReal z)
      have hQ_ge : t1 * sigmaReal z ^ 2 ≤ cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
        unfold cubicHeckeQuad; rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
        nlinarith [ht2, sigma1NormSq_nonneg z]
      have hq_diag := cubicHeckeQuad_diag_ge htmin (min_le_left t1 t2) (min_le_right t1 t2)
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)
      have hQ_split : Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) =
          Real.exp (-(Real.pi * t1) * sigmaReal z ^ 2) *
          Real.exp (-Real.pi * (cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - t1 * sigmaReal z ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖χ.val z‖ * |sigmaReal z| * Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))
          ≤ 1 * |sigmaReal z| * Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) := by gcongr
        _ = (|sigmaReal z| * Real.exp (-(Real.pi * t1) * sigmaReal z ^ 2)) *
              Real.exp (-Real.pi * (cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - t1 * sigmaReal z ^ 2)) := by
            rw [one_mul, hQ_split]; ring
        _ ≤ ((1 / Real.sqrt (Real.pi * t1)) * Real.exp (-(Real.pi * t1 / 2) * sigmaReal z ^ 2)) *
              Real.exp (-Real.pi * (cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - t1 * sigmaReal z ^ 2)) :=
            mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
        _ = (1 / Real.sqrt (Real.pi * t1)) * Real.exp (-(Real.pi / 2) *
              cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) -
              (Real.pi / 2) * (cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - t1 * sigmaReal z ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / Real.sqrt (Real.pi * t1)) * Real.exp (-(Real.pi * tmin / 2) *
              ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) := by
            gcongr
            have hS_nn : 0 ≤ (z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2 := by positivity
            have hq1 : tmin * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2) ≤
                cubicHeckeQuad t1 t2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by nlinarith [hq_diag, htmin, hS_nn]
            nlinarith [Real.pi_pos, hQ_ge, hq1]
    have hsum_p : Summable (fun p : CubicInt × {r : CubicInt // r ∈ cubicResidueFinset M} =>
        χ.val ((M : CubicInt) * p.1 + p.2.1) * (sigmaReal ((M : CubicInt) * p.1 + p.2.1) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (((M : CubicInt) * p.1 + p.2.1).a : ℝ)
            (((M : CubicInt) * p.1 + p.2.1).b : ℝ) (((M : CubicInt) * p.1 + p.2.1).c : ℝ)) : ℂ)) :=
      (hsum_z.comp_injective eR.injective).congr fun _ => rfl
    have hsum_swap : Summable (fun p : {r : CubicInt // r ∈ cubicResidueFinset M} × CubicInt =>
        χ.val ((M : CubicInt) * p.2 + p.1.1) * (sigmaReal ((M : CubicInt) * p.2 + p.1.1) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (((M : CubicInt) * p.2 + p.1.1).a : ℝ)
            (((M : CubicInt) * p.2 + p.1.1).b : ℝ) (((M : CubicInt) * p.2 + p.1.1).c : ℝ)) : ℂ)) :=
      (hsum_p.comp_injective (i := fun p : {r : CubicInt // r ∈ cubicResidueFinset M} × CubicInt => (p.2, p.1))
        (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)).congr fun _ => rfl
    rw [← Equiv.tsum_eq eR, ← Equiv.tsum_eq (Equiv.prodComm {r : CubicInt // r ∈ cubicResidueFinset M} CubicInt)]
    have hcongr : (∑' p : {r : CubicInt // r ∈ cubicResidueFinset M} × CubicInt,
        χ.val (eR (Equiv.prodComm _ _ p)) * (sigmaReal (eR (Equiv.prodComm _ _ p)) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 ((eR (Equiv.prodComm _ _ p)).a : ℝ)
            ((eR (Equiv.prodComm _ _ p)).b : ℝ) ((eR (Equiv.prodComm _ _ p)).c : ℝ)) : ℂ)) =
        ∑' p : {r : CubicInt // r ∈ cubicResidueFinset M} × CubicInt,
          χ.val ((M : CubicInt) * p.2 + p.1.1) * (sigmaReal ((M : CubicInt) * p.2 + p.1.1) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (((M : CubicInt) * p.2 + p.1.1).a : ℝ)
              (((M : CubicInt) * p.2 + p.1.1).b : ℝ) (((M : CubicInt) * p.2 + p.1.1).c : ℝ)) : ℂ) :=
      tsum_congr fun _ => rfl
    rw [hcongr, hsum_swap.tsum_prod, tsum_fintype, Finset.sum_coe_sort (cubicResidueFinset M) (fun r =>
      ∑' k : CubicInt, χ.val ((M : CubicInt) * k + r) * (sigmaReal ((M : CubicInt) * k + r) : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad t1 t2 (((M : CubicInt) * k + r).a : ℝ)
          (((M : CubicInt) * k + r).b : ℝ) (((M : CubicInt) * k + r).c : ℝ)) : ℂ))]
    unfold cubicUnitResidues
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hcop
    · let eZ : (ℤ × ℤ × ℤ) ≃ CubicInt :=
        { toFun := fun m => ⟨m.1, m.2.1, m.2.2⟩
          invFun := fun k => (k.a, k.b, k.c)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.tsum_eq eZ, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have hcoords : ((M : CubicInt) * eZ m + r).a = (M : ℤ) * m.1 + r.a ∧
          ((M : CubicInt) * eZ m + r).b = (M : ℤ) * m.2.1 + r.b ∧
          ((M : CubicInt) * eZ m + r).c = (M : ℤ) * m.2.2 + r.c := by
        rw [hnatCast M]; exact ⟨by simp [eZ, CubicInt.mul_a, CubicInt.add_a],
          by simp [eZ, CubicInt.mul_b, CubicInt.add_b], by simp [eZ, CubicInt.mul_c, CubicInt.add_c]⟩
      have hchi_eq : χ.val ((M : CubicInt) * eZ m + r) = χ.val r := by
        apply χ.periodic
        refine ⟨⟨m.1, ?_⟩, ⟨m.2.1, ?_⟩, ⟨m.2.2, ?_⟩⟩
        · rw [hcoords.1]; ring
        · rw [hcoords.2.1]; ring
        · rw [hcoords.2.2]; ring
      have hsig_eq : sigmaReal ((M : CubicInt) * eZ m + r) =
          (M : ℝ) * sigma0R ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
            ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) := by
        rw [← sigma0R_eq_sigma0, hcoords.1, hcoords.2.1, hcoords.2.2]
        unfold sigma0R; push_cast; field_simp [hMne]
      have hq_eq : cubicHeckeQuad t1 t2 (((M : CubicInt) * eZ m + r).a : ℝ)
          (((M : CubicInt) * eZ m + r).b : ℝ) (((M : CubicInt) * eZ m + r).c : ℝ) =
          cubicHeckeQuad ((M : ℝ) ^ 2 * t1) ((M : ℝ) ^ 2 * t2)
            ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
            ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) := by
        rw [hcoords.1, hcoords.2.1, hcoords.2.2]
        have h1 : (((M : ℤ) * m.1 + r.a : ℤ) : ℝ) = (M : ℝ) * ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) := by
          push_cast; field_simp [hMne]
        have h2 : (((M : ℤ) * m.2.1 + r.b : ℤ) : ℝ) = (M : ℝ) * ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ)) := by
          push_cast; field_simp [hMne]
        have h3 : (((M : ℤ) * m.2.2 + r.c : ℤ) : ℝ) = (M : ℝ) * ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) := by
          push_cast; field_simp [hMne]
        rw [h1, h2, h3]
        unfold cubicHeckeQuad sigma0R sigma1NormSqR
        ring
      rw [hchi_eq, hsig_eq, hq_eq]; push_cast; ring
    · have hzero : ∀ k : CubicInt, χ.val ((M : CubicInt) * k + r) = 0 := fun k => by
        have hcoords : ((M : CubicInt) * k + r).a = (M : ℤ) * k.a + r.a ∧
            ((M : CubicInt) * k + r).b = (M : ℤ) * k.b + r.b ∧
            ((M : CubicInt) * k + r).c = (M : ℤ) * k.c + r.c := by
          rw [hnatCast M]; exact ⟨by simp [CubicInt.mul_a, CubicInt.add_a],
            by simp [CubicInt.mul_b, CubicInt.add_b], by simp [CubicInt.mul_c, CubicInt.add_c]⟩
        have hchi_eq : χ.val ((M : CubicInt) * k + r) = χ.val r := by
          apply χ.periodic
          refine ⟨⟨k.a, ?_⟩, ⟨k.b, ?_⟩, ⟨k.c, ?_⟩⟩
          · rw [hcoords.1]; ring
          · rw [hcoords.2.1]; ring
          · rw [hcoords.2.2]; ring
        rw [hchi_eq, χ.eq_zero_of_not_coprime r hcop]
      simp only [hzero, zero_mul, tsum_zero]
  unfold rayThetaOdd
  change (Real.exp ((-u - 2 * w) / 2) : ℂ) * _ = _
  rw [hdecomp]
  have htr_each : ∀ r ∈ cubicUnitResidues M,
      ∑' m : ℤ × ℤ × ℤ,
        ((sigma0R ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
          ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad ((M : ℝ) ^ 2 * t1) ((M : ℝ) ^ 2 * t2)
            ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
            ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ))) : ℂ) =
      (-Complex.I / ((Real.sqrt 108 * ((M : ℝ) ^ 2 * t1) * Real.sqrt ((M : ℝ) ^ 2 * t1) *
        ((M : ℝ) ^ 2 * t2) : ℝ) : ℂ)) * dualThetaOddTail M r u w := by
    intro r _
    rw [heckeThetaCubic_odd_transform (by positivity) (by positivity)]
    refine congrArg _ ?_
    unfold dualThetaOddTail
    refine tsum_congr fun m => ?_
    by_cases hm : m = (0, 0, 0)
    · subst hm; simp [dualSigma0]
    · simp only [hm, ↓reduceIte]
      refine congrArg _ (congrArg Complex.exp ?_)
      dsimp only [t1, t2]; push_cast; ring
  have hsum_rew : (∑ r ∈ cubicUnitResidues M, χ.val r * ((M : ℝ) : ℂ) *
      ∑' m : ℤ × ℤ × ℤ,
        ((sigma0R ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
          ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad ((M : ℝ) ^ 2 * t1) ((M : ℝ) ^ 2 * t2)
            ((m.1 : ℝ) + (r.a : ℝ) / (M : ℝ)) ((m.2.1 : ℝ) + (r.b : ℝ) / (M : ℝ))
            ((m.2.2 : ℝ) + (r.c : ℝ) / (M : ℝ))) : ℂ)) =
      (((M : ℝ) : ℂ) * (-Complex.I / ((Real.sqrt 108 * ((M : ℝ) ^ 2 * t1) *
        Real.sqrt ((M : ℝ) ^ 2 * t1) * ((M : ℝ) ^ 2 * t2) : ℝ) : ℂ))) *
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [htr_each r hr]; ring
  rw [hsum_rew, ← mul_assoc]
  congr 1
  have hsqrt : Real.sqrt ((M : ℝ) ^ 2 * t1) = (M : ℝ) * Real.exp ((-u - 2 * w) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hMpos.le, ← Real.exp_half]
  have hprod_t : t1 * t2 = Real.exp (-2 * u - w) := by
    dsimp only [t1, t2]; rw [← Real.exp_add]; congr 1; ring
  have hexp_inv : (Real.exp (3 * u / 2) : ℂ) * (Real.exp (u / 2 + w) : ℂ) *
      (Real.exp (-2 * u - w) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    have : 3 * u / 2 + (u / 2 + w) + (-2 * u - w) = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one]
  rw [hsqrt]
  have hden1 : (Real.sqrt 108 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hden2 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMne
  have hden3 : (Real.exp ((-u - 2 * w) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hden4 : (t1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht1.ne'
  have hden5 : (t2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht2.ne'
  have hprod_tc : (t1 : ℂ) * (t2 : ℂ) = (Real.exp (-2 * u - w) : ℂ) := by
    rw [← Complex.ofReal_mul, hprod_t]
  have hcomb : (Real.exp (3 * u / 2) : ℂ) * (Real.exp (u / 2 + w) : ℂ) * ((t1 : ℂ) * (t2 : ℂ)) = 1 := by
    rw [hprod_tc, hexp_inv]
  push_cast at hcomb ⊢
  field_simp [hden1, hden2, hden3, hden4, hden5]
  have hcomb' : Complex.exp ((u : ℂ) * 3 / 2) * Complex.exp (((u : ℂ) + 2 * (w : ℂ)) / 2) * ((t1 : ℂ) * (t2 : ℂ)) = 1 := by
    rw [show (u : ℂ) * 3 / 2 = 3 * (u : ℂ) / 2 by ring,
        show ((u : ℂ) + 2 * (w : ℂ)) / 2 = (u : ℂ) / 2 + (w : ℂ) by ring]
    exact hcomb
  linear_combination hcomb'


end HeathBrown2001
