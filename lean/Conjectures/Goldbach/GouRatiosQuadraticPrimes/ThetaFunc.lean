import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.BasicComplex
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianArith

/-!
# Harmonic Hecke theta functional equation and vertical growth of `L_k(s)`

Proves:
1. 1D Gaussian Poisson summation with complex linear shift `α`.
2. 2D generating function identity (using `α^2 + (i α)^2 = 0`) and circle integral
   extraction giving the exact theta transformation `thetaK k (1/t) = t^(1 + 4*k) * thetaK k t`.
3. Entire Mellin integral representation of `4 * π^(-(s + 2*k)) * Γ(s + 2*k) * L_k(s)` on `Re s > 0`.
4. Uniform exponential vertical bound `‖L_k(σ + i v)‖ ≤ 2048 * (2*k + 8)^4 * exp(π * |v|)`
   for `1/2 ≤ σ ≤ 4` and `k ≥ 1`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped FourierTransform

namespace GouQuadPrimes

/-- Harmonic theta series associated to the angular Hecke character `ξ_k`. -/
noncomputable def thetaK (k : ℕ) (t : ℝ) : ℂ :=
  ∑' z : ℤ × ℤ, (lat z) ^ (4 * k) *
    Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ))

/-- Fourier transform of a complex-shifted 1D Gaussian. -/
lemma fourier_cexp_quad {t : ℝ} (ht : 0 < t) (α : ℂ) (w : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-(Real.pi * t : ℂ) * (x : ℂ) ^ 2 + α * (x : ℂ))) w =
      ((t : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) * (t : ℂ))) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) •
      Complex.exp (-(Real.pi * t : ℂ) * (x : ℂ) ^ 2 + α * (x : ℂ))) =
      fun x : ℝ => Complex.exp ((-(Real.pi * t : ℂ)) * (x : ℂ) ^ 2 +
        (α - 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (x : ℂ) + 0) := by
    ext x
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq]
  have hb : (-(Real.pi * t : ℂ)).re < 0 := by
    have : (-(Real.pi * t : ℂ)).re = -(Real.pi * t) := by
      simp [Complex.mul_re]
    rw [this]
    nlinarith [Real.pi_pos]
  rw [integral_cexp_quadratic hb (α - 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) 0]
  have hbase : ((Real.pi : ℂ) / -(-(Real.pi * t : ℂ))) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [neg_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) = (t : ℂ)⁻¹ := by
      field_simp [hpi, ht0]
    rw [hdiv, ← Complex.ofReal_inv,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le),
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.le,
      Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  rw [hbase]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [hpi, ht0]
  ring

/-- Quadratic exponential decay dominates `|x|^(-2)` at `cocompact ℝ`. -/
lemma isBigO_exp_neg_quad_rpow {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun x : ℝ => Real.exp (-c * x ^ 2 + a * x + b)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  have hC : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |x| ≥ 1 →
      Real.exp (-c * x ^ 2 + a * x + b) ≤ M * |x| ^ (-(2 : ℝ)) := by
    let B := a ^ 2 / (2 * c) + b
    refine ⟨(2 / c) * Real.exp B, by positivity, fun x hx => ?_⟩
    have hxpos : 0 < |x| := by linarith
    have hquad : -c * x ^ 2 + a * x + b ≤ -(c / 2) * x ^ 2 + B := by
      dsimp [B]
      have hsq : 0 ≤ (Real.sqrt (c / 2) * x - a / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
      have hsqrt : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
      have hsqrt_ne : Real.sqrt (c / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h1 : (Real.sqrt (c / 2) * x - a / (2 * Real.sqrt (c / 2))) ^ 2 =
          (c / 2) * x ^ 2 - a * x + a ^ 2 / (2 * c) := by
        have h2 : (a / (2 * Real.sqrt (c / 2))) ^ 2 = a ^ 2 / (2 * c) := by
          rw [div_pow, mul_pow, hsqrt]; ring
        have h3 : 2 * (Real.sqrt (c / 2) * x) * (a / (2 * Real.sqrt (c / 2))) = a * x := by
          field_simp [hsqrt_ne]
        calc
          (Real.sqrt (c / 2) * x - a / (2 * Real.sqrt (c / 2))) ^ 2
            = (Real.sqrt (c / 2)) ^ 2 * x ^ 2 - 2 * (Real.sqrt (c / 2) * x) *
                (a / (2 * Real.sqrt (c / 2))) + (a / (2 * Real.sqrt (c / 2))) ^ 2 := by ring
          _ = (c / 2) * x ^ 2 - a * x + a ^ 2 / (2 * c) := by rw [hsqrt, h3, h2]
      linarith
    have hexp_le : Real.exp (-(c / 2) * x ^ 2) ≤ (2 / c) * |x| ^ (-(2 : ℝ)) := by
      have hx2 : 0 < x ^ 2 := by nlinarith [sq_abs x]
      have hu : 0 < (c / 2) * x ^ 2 := by positivity
      have h1 : (c / 2) * x ^ 2 ≤ Real.exp ((c / 2) * x ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 2) * x ^ 2)]
      have h2 : Real.exp (-(c / 2) * x ^ 2) = (Real.exp ((c / 2) * x ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2, Real.rpow_neg hxpos.le, show |x| ^ (2 : ℝ) = x ^ 2 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
      calc
        (Real.exp ((c / 2) * x ^ 2))⁻¹ ≤ ((c / 2) * x ^ 2)⁻¹ := inv_anti₀ hu h1
        _ = (2 / c) * (x ^ 2)⁻¹ := by field_simp [hc.ne']
    calc
      Real.exp (-c * x ^ 2 + a * x + b)
        ≤ Real.exp (-(c / 2) * x ^ 2 + B) := Real.exp_le_exp.mpr hquad
      _ = Real.exp (-(c / 2) * x ^ 2) * Real.exp B := Real.exp_add _ _
      _ ≤ ((2 / c) * |x| ^ (-(2 : ℝ))) * Real.exp B :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = (2 / c) * Real.exp B * |x| ^ (-(2 : ℝ)) := by ring
  obtain ⟨M, hM, hbound⟩ := hC
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  have hmem : { x : ℝ | (1 : ℝ) ≤ |x| } ∈ cocompact ℝ := by
    rw [Filter.mem_cocompact]
    refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun x hx => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    show (1 : ℝ) ≤ |x|
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  filter_upwards [hmem] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  exact hbound x hx

/-- 1D Poisson summation for a complex-shifted Gaussian. -/
lemma poisson_cexp_quad {t : ℝ} (ht : 0 < t) (α : ℂ) :
    (∑' a : ℤ, Complex.exp (-(Real.pi * t : ℂ) * (a : ℂ) ^ 2 + α * (a : ℂ))) =
      ((t : ℂ) ^ (-(1 / 2 : ℂ))) *
        ∑' u : ℤ, Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
          (4 * (Real.pi : ℂ) * (t : ℂ))) := by
  let f : ℝ → ℂ := fun x => Complex.exp (-(Real.pi * t : ℂ) * (x : ℂ) ^ 2 + α * (x : ℂ))
  have hc : Continuous f := by fun_prop
  have hf_bigO : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    have h1 := isBigO_exp_neg_quad_rpow (mul_pos Real.pi_pos ht) α.re 0
    refine Asymptotics.IsBigO.trans ?_ h1
    refine Asymptotics.isBigO_of_le (cocompact ℝ) fun x => ?_
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_of_eq (congrArg Real.exp ?_)
    simp [Complex.add_re, Complex.mul_re, sq]
  have hFf_bigO : (𝓕 f) =O[cocompact ℝ] (fun w : ℝ => |w| ^ (-(2 : ℝ))) := by
    have h1 := isBigO_exp_neg_quad_rpow (div_pos Real.pi_pos ht)
      (α.im / t) ((α.re ^ 2 - α.im ^ 2) / (4 * Real.pi * t))
    have hconst : (fun w : ℝ => ‖(t : ℂ) ^ (-(1 / 2 : ℂ))‖ *
        Real.exp (-(Real.pi / t) * w ^ 2 + (α.im / t) * w +
          (α.re ^ 2 - α.im ^ 2) / (4 * Real.pi * t))) =O[cocompact ℝ]
        (fun w : ℝ => |w| ^ (-(2 : ℝ))) := h1.const_mul_left _
    refine Asymptotics.IsBigO.trans ?_ hconst
    refine Asymptotics.isBigO_of_le (cocompact ℝ) fun w => ?_
    rw [fourier_cexp_quad ht α w, norm_mul, Complex.norm_exp,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    refine le_of_eq (congrArg (fun r : ℝ => ‖(t : ℂ) ^ (-(1 / 2 : ℂ))‖ * Real.exp r) ?_)
    have hdenom : (4 * (Real.pi : ℂ) * (t : ℂ)) = ((4 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
    rw [hdenom, Complex.div_ofReal_re]
    have hsq : ((α - 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ^ 2).re =
        α.re ^ 2 - (α.im - 2 * Real.pi * w) ^ 2 := by
      simp [sq, Complex.mul_re, Complex.mul_im]
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [hpi, ht0]; ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hc (by norm_num : (1 : ℝ) < 2)
    hf_bigO hFf_bigO 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  have hFf_eq : ∀ u : ℤ, 𝓕 f (u : ℝ) = ((t : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
        (4 * (Real.pi : ℂ) * (t : ℂ))) := fun u => fourier_cexp_quad ht α (u : ℝ)
  simpa only [f, hFf_eq, tsum_mul_left, Complex.ofReal_intCast] using hpois

/-- Summability of 2D Gaussian with linear complex exponent. -/
lemma summable_2d_gaussian {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Summable (fun z : ℤ × ℤ =>
      Real.exp (-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) + R * (|(z.1 : ℝ)| + |(z.2 : ℝ)|))) := by
  have h1d : Summable (fun a : ℤ => Real.exp (-Real.pi * t * (a : ℝ) ^ 2 + R * |(a : ℝ)|)) := by
    have hpos : Summable (fun a : ℤ => Real.exp (-Real.pi * t * (a : ℝ) ^ 2 + R * (a : ℝ))) := by
      have ho := isBigO_exp_neg_quad_rpow (mul_pos Real.pi_pos ht) R 0
      have hs := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
        (ho.comp_tendsto Int.tendsto_coe_cofinite)
      exact hs.congr fun a => by dsimp [Function.comp]; ring_nf
    have hneg : Summable (fun a : ℤ => Real.exp (-Real.pi * t * (a : ℝ) ^ 2 + (-R) * (a : ℝ))) := by
      have ho := isBigO_exp_neg_quad_rpow (mul_pos Real.pi_pos ht) (-R) 0
      have hs := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
        (ho.comp_tendsto Int.tendsto_coe_cofinite)
      exact hs.congr fun a => by dsimp [Function.comp]; ring_nf
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun a => ?_) (hpos.add hneg)
    by_cases ha : 0 ≤ (a : ℝ)
    · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-Real.pi * t * (a : ℝ) ^ 2 + (-R) * (a : ℝ))]
    · rw [abs_of_neg (lt_of_not_ge ha), mul_neg, ← neg_mul]
      linarith [Real.exp_pos (-Real.pi * t * (a : ℝ) ^ 2 + R * (a : ℝ))]
  have hprod := h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hprod.congr fun z => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- 2D generating function identity via product of two 1D Poisson summations (`α^2 + (iα)^2 = 0`). -/
lemma poisson_2d_gen {t : ℝ} (ht : 0 < t) (α : ℂ) :
    (∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
        Complex.exp (α * lat z)) =
      (t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
        Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
          Complex.exp ((-Complex.I * lat w / (t : ℂ)) * α) := by
  have h1 := poisson_cexp_quad ht α
  have h2 := poisson_cexp_quad ht (Complex.I * α)
  have hprod := congrArg₂ (· * ·) h1 h2
  have hsL1 : Summable (fun a : ℤ => Complex.exp (-(Real.pi * t : ℂ) * (a : ℂ) ^ 2 + α * (a : ℂ))) := by
    have ho := isBigO_exp_neg_quad_rpow (mul_pos Real.pi_pos ht) α.re 0
    have hnorm : Summable (fun a : ℤ => ‖Complex.exp (-(Real.pi * t : ℂ) * (a : ℂ) ^ 2 + α * (a : ℂ))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
        (summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
          (ho.comp_tendsto Int.tendsto_coe_cofinite))
      rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
      simp [Complex.add_re, Complex.mul_re, sq]
    exact hnorm.of_norm
  have hsL2 : Summable (fun b : ℤ => Complex.exp (-(Real.pi * t : ℂ) * (b : ℂ) ^ 2 + (Complex.I * α) * (b : ℂ))) := by
    have ho := isBigO_exp_neg_quad_rpow (mul_pos Real.pi_pos ht) (Complex.I * α).re 0
    have hnorm : Summable (fun b : ℤ => ‖Complex.exp (-(Real.pi * t : ℂ) * (b : ℂ) ^ 2 + (Complex.I * α) * (b : ℂ))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
        (summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
          (ho.comp_tendsto Int.tendsto_coe_cofinite))
      rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
      simp [Complex.add_re, Complex.mul_re, sq]
    exact hnorm.of_norm
  have hsL_prod : Summable (fun z : ℤ × ℤ =>
      Complex.exp (-(Real.pi * t : ℂ) * (z.1 : ℂ) ^ 2 + α * (z.1 : ℂ)) *
      Complex.exp (-(Real.pi * t : ℂ) * (z.2 : ℂ) ^ 2 + (Complex.I * α) * (z.2 : ℂ))) :=
    (hsL1.norm.mul_of_nonneg hsL2.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      (fun _ => (norm_mul _ _).symm) |>.of_norm
  have hsR1 : Summable (fun u : ℤ => Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
      (4 * (Real.pi : ℂ) * (t : ℂ)))) := by
    have ho := isBigO_exp_neg_quad_rpow (div_pos Real.pi_pos ht)
      (α.im / t) ((α.re ^ 2 - α.im ^ 2) / (4 * Real.pi * t))
    have hnorm : Summable (fun u : ℤ => ‖Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
        (4 * (Real.pi : ℂ) * (t : ℂ)))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
        (summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
          (ho.comp_tendsto Int.tendsto_coe_cofinite))
      rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
      have hdenom : (4 * (Real.pi : ℂ) * (t : ℂ)) = ((4 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
      rw [hdenom, Complex.div_ofReal_re]
      have hsq : ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2).re =
          α.re ^ 2 - (α.im - 2 * Real.pi * u) ^ 2 := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [hsq]; field_simp [Real.pi_pos.ne', ht.ne']; ring
    exact hnorm.of_norm
  have hsR2 : Summable (fun v : ℤ => Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 /
      (4 * (Real.pi : ℂ) * (t : ℂ)))) := by
    have ho := isBigO_exp_neg_quad_rpow (div_pos Real.pi_pos ht)
      ((Complex.I * α).im / t) (((Complex.I * α).re ^ 2 - (Complex.I * α).im ^ 2) / (4 * Real.pi * t))
    have hnorm : Summable (fun v : ℤ => ‖Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 /
        (4 * (Real.pi : ℂ) * (t : ℂ)))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
        (summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
          (ho.comp_tendsto Int.tendsto_coe_cofinite))
      rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
      have hdenom : (4 * (Real.pi : ℂ) * (t : ℂ)) = ((4 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
      rw [hdenom, Complex.div_ofReal_re]
      have hsq : ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2).re =
          (Complex.I * α).re ^ 2 - ((Complex.I * α).im - 2 * Real.pi * v) ^ 2 := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [hsq]; field_simp [Real.pi_pos.ne', ht.ne']; ring
    exact hnorm.of_norm
  have hsR_prod : Summable (fun w : ℤ × ℤ =>
      Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (w.1 : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) * (t : ℂ))) *
      Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (w.2 : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) * (t : ℂ)))) :=
    (hsR1.norm.mul_of_nonneg hsR2.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      (fun _ => (norm_mul _ _).symm) |>.of_norm
  have hLHS : (∑' a : ℤ, Complex.exp (-(Real.pi * t : ℂ) * (a : ℂ) ^ 2 + α * (a : ℂ))) *
      (∑' b : ℤ, Complex.exp (-(Real.pi * t : ℂ) * (b : ℂ) ^ 2 + (Complex.I * α) * (b : ℂ))) =
      ∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
        Complex.exp (α * lat z) := by
    rw [hsL1.tsum_mul_tsum hsL2 hsL_prod]
    refine tsum_congr fun z => ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [lat]; push_cast; ring
  have htpow : (t : ℂ) ^ (-(1 / 2 : ℂ)) * (t : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    have : (-(1 / 2 : ℂ) + -(1 / 2 : ℂ)) = (-1 : ℂ) := by norm_num
    rw [this, Complex.cpow_neg_one]
  have hRHS : (((t : ℂ) ^ (-(1 / 2 : ℂ))) * ∑' u : ℤ, Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
        (4 * (Real.pi : ℂ) * (t : ℂ)))) *
      (((t : ℂ) ^ (-(1 / 2 : ℂ))) * ∑' v : ℤ, Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 /
        (4 * (Real.pi : ℂ) * (t : ℂ)))) =
      (t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
        Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
          Complex.exp ((-Complex.I * lat w / (t : ℂ)) * α) := by
    calc
      _ = ((t : ℂ) ^ (-(1 / 2 : ℂ)) * (t : ℂ) ^ (-(1 / 2 : ℂ))) *
          ((∑' u : ℤ, Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 /
              (4 * (Real.pi : ℂ) * (t : ℂ)))) *
           (∑' v : ℤ, Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 /
              (4 * (Real.pi : ℂ) * (t : ℂ))))) := by ring
      _ = (t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
            Complex.exp ((α - 2 * (Real.pi : ℂ) * Complex.I * (w.1 : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) * (t : ℂ))) *
            Complex.exp ((Complex.I * α - 2 * (Real.pi : ℂ) * Complex.I * (w.2 : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) * (t : ℂ))) := by
            rw [htpow, hsR1.tsum_mul_tsum hsR2 hsR_prod]
      _ = _ := by
            refine congrArg ((t : ℂ)⁻¹ * ·) (tsum_congr fun w => ?_)
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
            have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
            have h4pt : 4 * (Real.pi : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) ht0
            rw [← add_div, div_eq_iff h4pt]
            have hcast : ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ) = (w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2 := by
              push_cast; rfl
            rw [hcast]
            have h1_mul : (-(Real.pi / t : ℂ) * ((w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2)) * (4 * (Real.pi : ℂ) * (t : ℂ)) =
                -4 * (Real.pi : ℂ) ^ 2 * ((w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2) := by
              have hdiv_t : ((Real.pi : ℂ) / (t : ℂ)) * (t : ℂ) = (Real.pi : ℂ) := div_mul_cancel₀ _ ht0
              calc
                (-(Real.pi / t : ℂ) * ((w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2)) * (4 * (Real.pi : ℂ) * (t : ℂ))
                  = -4 * (Real.pi : ℂ) * (((Real.pi : ℂ) / (t : ℂ)) * (t : ℂ)) * ((w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2) := by ring
                _ = -4 * (Real.pi : ℂ) ^ 2 * ((w.1 : ℂ) ^ 2 + (w.2 : ℂ) ^ 2) := by rw [hdiv_t]; ring
            have h2_mul : ((-Complex.I * lat w / (t : ℂ)) * α) * (4 * (Real.pi : ℂ) * (t : ℂ)) =
                -4 * (Real.pi : ℂ) * Complex.I * lat w * α := by
              have hdiv_t : (-Complex.I * lat w / (t : ℂ)) * (t : ℂ) = -Complex.I * lat w := div_mul_cancel₀ _ ht0
              calc
                ((-Complex.I * lat w / (t : ℂ)) * α) * (4 * (Real.pi : ℂ) * (t : ℂ))
                  = 4 * (Real.pi : ℂ) * ((-Complex.I * lat w / (t : ℂ)) * (t : ℂ)) * α := by ring
                _ = -4 * (Real.pi : ℂ) * Complex.I * lat w * α := by rw [hdiv_t]; ring
            rw [add_mul, h1_mul, h2_mul]
            dsimp only [lat]
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination (α ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (w.1 : ℂ) ^ 2 +
              4 * (Real.pi : ℂ) ^ 2 * (w.2 : ℂ) ^ 2) * hI2
  rw [← hLHS, hprod, hRHS]

/-- Circle Fourier coefficient of `exp(w * e^{iθ})`. -/
lemma integral_cexp_mul_circle (w : ℂ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (w * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * w ^ m / (m.factorial : ℂ) := by
  have horth : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) =
      if n = m then (2 * Real.pi : ℂ) else 0 := by
    intro n
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [if_neg hnm]
      have hne : ((n : ℂ) - (m : ℂ)) * Complex.I ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hnm)) Complex.I_ne_zero
      let F : ℝ → ℂ := fun θ =>
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) / (((n : ℂ) - (m : ℂ)) * Complex.I)
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt F (Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) θ := by
        intro θ _
        have hlin : HasDerivAt (fun x : ℝ => ((n : ℂ) - (m : ℂ)) * (x : ℂ) * Complex.I)
            (((n : ℂ) - (m : ℂ)) * Complex.I) θ := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n : ℂ) - (m : ℂ))).mul_const Complex.I
          simpa using this
        have hexp := hlin.cexp.div_const (((n : ℂ) - (m : ℂ)) * Complex.I)
        convert hexp using 1
        have hsub_ne : (n : ℂ) - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
        field_simp [hsub_ne, Complex.I_ne_zero]
      have hcont : Continuous (fun θ : ℝ => Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp only [F, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hper : Complex.exp (((n : ℂ) - (m : ℂ)) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
        let d : ℤ := (n : ℤ) - (m : ℤ)
        have hcast : ((n : ℂ) - (m : ℂ)) * (2 * (Real.pi : ℂ)) * Complex.I =
            (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp [d]; push_cast; ring
        rw [hcast, Complex.exp_int_mul_two_pi_mul_I]
      rw [hper, sub_self]
  have hsum_pt : ∀ θ : ℝ,
      Complex.exp (w * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
      ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) *
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
    intro θ
    set z₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hz₀
    have hexp_ser : Complex.exp (w * z₀) = ∑' n : ℕ, (w * z₀) ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_ser, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [mul_pow, hz₀, ← Complex.exp_nat_mul]
    have hmul : Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      w ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) / (n.factorial : ℂ) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)
        = (w ^ n / (n.factorial : ℂ)) *
          (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hsum_pt]
  have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) *
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) =
      ∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w ^ n / (n.factorial : ℂ)) *
          Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine integral_tsum (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    have hfin : (∑' n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖(w ^ n / (n.factorial : ℂ)) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)‖ₑ) ≤
        ∑' n : ℕ, ENNReal.ofReal ((2 * Real.pi) * (‖w‖ ^ n / (n.factorial : ℝ))) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      calc
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖(w ^ n / (n.factorial : ℂ)) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (‖w‖ ^ n / (n.factorial : ℝ)) := by
            refine lintegral_mono fun θ => ?_
            rw [← ofReal_norm_eq_enorm, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
            have hexp1 : ‖Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)‖ = 1 := by
              rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
            rw [hexp1, mul_one]
        _ = ENNReal.ofReal (‖w‖ ^ n / (n.factorial : ℝ)) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal ((2 * Real.pi) * (‖w‖ ^ n / (n.factorial : ℝ))) := by
            rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    refine ne_top_of_le_ne_top ?_ hfin
    have hsum_real : Summable (fun n : ℕ => (2 * Real.pi) * (‖w‖ ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ‖w‖).mul_left (2 * Real.pi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [hswap]
  have hterm : ∀ n : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w ^ n / (n.factorial : ℂ)) *
          Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) =
      if n = m then (2 * Real.pi : ℂ) * w ^ m / (m.factorial : ℂ) else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul, horth n]
    split_ifs with h
    · subst h; ring
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- Exact functional equation of the harmonic Hecke theta function `thetaK`. -/
theorem thetaK_inv {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    thetaK k (1 / t) = (t : ℂ) ^ (1 + 4 * k) * thetaK k t := by
  have hint_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
          Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * lat z)) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
          Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            Complex.exp ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [poisson_2d_gen ht (Complex.exp ((θ : ℂ) * Complex.I))]
  have hLHS :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
          Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * lat z)) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℂ) / ((4 * k).factorial : ℂ)) * thetaK k t := by
    have hmul : ∀ θ : ℝ,
        (∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
          Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * lat z)) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I) =
        ∑' z : ℤ × ℤ, Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
          (Complex.exp (lat z * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) := by
      intro θ
      rw [← tsum_mul_right]
      refine tsum_congr fun z => by ring_nf
    simp_rw [hmul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [integral_tsum (fun z => (by fun_prop : Continuous _).aestronglyMeasurable)]
    · simp_rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_const_mul,
        show (4 * k : ℂ) = (((4 * k : ℕ) : ℂ)) by push_cast; rfl,
        integral_cexp_mul_circle]
      unfold thetaK
      rw [← tsum_mul_left]
      refine tsum_congr fun z => by ring
    · have hfin : (∑' z : ℤ × ℤ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖Complex.exp (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)) *
            (Complex.exp (lat z * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I))‖ₑ) ≤
          ∑' z : ℤ × ℤ, ENNReal.ofReal ((2 * Real.pi) *
            Real.exp (-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) +
              1 * (|(z.1 : ℝ)| + |(z.2 : ℝ)|))) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        calc
          _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (Real.exp (-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) +
                  1 * (|(z.1 : ℝ)| + |(z.2 : ℝ)|))) := by
              refine lintegral_mono fun θ => ?_
              rw [← ofReal_norm_eq_enorm, norm_mul, norm_mul, Complex.norm_exp,
                Complex.norm_exp, Complex.norm_exp]
              have h1 : (-(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ)).re =
                  -Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
                have hcast : -(Real.pi * t : ℂ) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) =
                    ((-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) : ℝ) : ℂ) := by
                  push_cast; ring
                rw [hcast, Complex.ofReal_re]
              have h2 : (lat z * Complex.exp ((θ : ℂ) * Complex.I)).re ≤
                  |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
                calc
                  (lat z * Complex.exp ((θ : ℂ) * Complex.I)).re
                    ≤ ‖lat z * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
                  _ = ‖lat z‖ := by
                      rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re]
                  _ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
                      dsimp [lat]
                      calc
                        ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖
                          ≤ ‖(z.1 : ℂ)‖ + ‖(z.2 : ℂ) * Complex.I‖ := norm_add_le _ _
                        _ = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by simp
              have h3 : (-(4 * k : ℂ) * (θ : ℂ) * Complex.I).re = 0 := by
                simp [Complex.mul_re, Complex.mul_im]
              rw [h1, h3, Real.exp_zero, mul_one, ← Real.exp_add]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
          _ = _ := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (by positivity), mul_comm]
      refine ne_top_of_le_ne_top ?_ hfin
      have hsum := (summable_2d_gaussian ht 1).mul_left (2 * Real.pi)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
  have hRHS :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
          Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            Complex.exp ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℂ) / ((4 * k).factorial : ℂ)) * (t : ℂ)⁻¹ *
        ((t : ℂ) ^ (4 * k))⁻¹ * thetaK k (1 / t) := by
    have hmul : ∀ θ : ℝ,
        ((t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
          Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            Complex.exp ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) *
        Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I) =
        (t : ℂ)⁻¹ * ∑' w : ℤ × ℤ,
          Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            (Complex.exp ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I)) := by
      intro θ
      rw [mul_assoc, ← tsum_mul_right]
      congr 1; refine tsum_congr fun w => by ring
    simp_rw [hmul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [integral_tsum (fun w => (by fun_prop : Continuous _).aestronglyMeasurable)]
    · simp_rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_const_mul,
        show (4 * k : ℂ) = (((4 * k : ℕ) : ℂ)) by push_cast; rfl,
        integral_cexp_mul_circle]
      have hIpow : (-Complex.I) ^ (4 * k) = 1 := by
        rw [pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp [Complex.I_sq], one_pow]
      have htsum : (∑' w : ℤ × ℤ,
          Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            ((2 * Real.pi : ℂ) * (-Complex.I * lat w / (t : ℂ)) ^ (4 * k) / ((4 * k).factorial : ℂ))) =
          ((2 * Real.pi : ℂ) / ((4 * k).factorial : ℂ)) * ((t : ℂ) ^ (4 * k))⁻¹ * thetaK k (1 / t) := by
        unfold thetaK
        rw [← tsum_mul_left]
        refine tsum_congr fun w => ?_
        rw [div_pow, mul_pow, hIpow, one_mul]
        have hpt : -((Real.pi : ℂ) * ((1 / t : ℝ) : ℂ)) = -(Real.pi / t : ℂ) := by push_cast; ring
        rw [hpt]
        ring
      rw [htsum]; ring
    · have hfin : (∑' w : ℤ × ℤ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖Complex.exp (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)) *
            (Complex.exp ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(4 * k : ℂ) * (θ : ℂ) * Complex.I))‖ₑ) ≤
          ∑' w : ℤ × ℤ, ENNReal.ofReal ((2 * Real.pi) *
            Real.exp (-Real.pi * (1 / t) * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) +
              (1 / t) * (|(w.1 : ℝ)| + |(w.2 : ℝ)|))) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        calc
          _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (Real.exp (-Real.pi * (1 / t) * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) +
                  (1 / t) * (|(w.1 : ℝ)| + |(w.2 : ℝ)|))) := by
              refine lintegral_mono fun θ => ?_
              rw [← ofReal_norm_eq_enorm, norm_mul, norm_mul, Complex.norm_exp,
                Complex.norm_exp, Complex.norm_exp]
              have h1 : (-(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ)).re =
                  -Real.pi * (1 / t) * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := by
                have hcast : -(Real.pi / t : ℂ) * ((w.1 ^ 2 + w.2 ^ 2 : ℤ) : ℂ) =
                    ((-Real.pi * (1 / t) * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) : ℝ) : ℂ) := by
                  push_cast; ring
                rw [hcast, Complex.ofReal_re]
              have h2 : ((-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re ≤
                  (1 / t) * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) := by
                calc
                  _ ≤ ‖(-Complex.I * lat w / (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
                      Complex.re_le_norm _
                  _ = ‖lat w‖ / t := by
                      rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
                        Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp]
                      simp [Complex.mul_re]
                  _ ≤ (|(w.1 : ℝ)| + |(w.2 : ℝ)|) / t := by
                      gcongr
                      dsimp [lat]
                      calc
                        ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖
                          ≤ ‖(w.1 : ℂ)‖ + ‖(w.2 : ℂ) * Complex.I‖ := norm_add_le _ _
                        _ = |(w.1 : ℝ)| + |(w.2 : ℝ)| := by simp
                  _ = (1 / t) * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) := by ring
              have h3 : (-(4 * k : ℂ) * (θ : ℂ) * Complex.I).re = 0 := by
                simp [Complex.mul_re, Complex.mul_im]
              rw [h1, h3, Real.exp_zero, mul_one, ← Real.exp_add]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
          _ = _ := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (by positivity), mul_comm]
      refine ne_top_of_le_ne_top ?_ hfin
      have hsum := (summable_2d_gaussian (one_div_pos.mpr ht) (1 / t)).mul_left (2 * Real.pi)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
  rw [hLHS, hRHS] at hint_eq
  have hcne : ((2 * Real.pi : ℂ) / ((4 * k).factorial : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcancel : thetaK k t = (t : ℂ)⁻¹ * ((t : ℂ) ^ (4 * k))⁻¹ * thetaK k (1 / t) := by
    apply mul_left_cancel₀ hcne
    simpa [mul_assoc] using hint_eq
  calc
    thetaK k (1 / t)
      = (t : ℂ) ^ (1 + 4 * k) * ((t : ℂ)⁻¹ * ((t : ℂ) ^ (4 * k))⁻¹ * thetaK k (1 / t)) := by
        rw [pow_add, pow_one]; field_simp [htne]
    _ = (t : ℂ) ^ (1 + 4 * k) * thetaK k t := by rw [← hcancel]

end GouQuadPrimes
