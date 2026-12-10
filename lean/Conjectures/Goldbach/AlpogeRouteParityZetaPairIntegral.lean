import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

namespace AlpogeZetaPair

open Complex
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.Explicit
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZetaBoundary

private noncomputable def verticalPoint (δ y : ℝ) : ℂ := (δ : ℂ) + (y : ℂ) * Complex.I

@[simp] private theorem verticalPoint_re (δ y : ℝ) : (verticalPoint δ y).re = δ := by
  simp [verticalPoint]

@[simp] private theorem verticalPoint_im (δ y : ℝ) : (verticalPoint δ y).im = y := by
  simp [verticalPoint]

private theorem zeta_shift_upper (δ y : ℝ) (hd : 0 < δ) :
    ‖riemannZeta (1+verticalPoint δ y)‖ ≤ 2*(1+|y|)+‖verticalPoint δ y‖⁻¹ := by
  let z := verticalPoint δ y
  let s := 1+z
  have hz0 : z ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [z] at this
    linarith
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsR : s.re = 1+δ := by simp [s, z]
  have hsI : s.im = y := by simp [s, z]
  have hs : 0 < s.re := by rw [hsR]; positivity
  have hs1 : s - 1 = z := by dsimp [s]; ring
  have hnot1 : s ≠ 1 := by rw [← sub_ne_zero, hs1]; exact hz0
  have h := norm_zetaF_le hs
  rw [zetaF_of_ne hnot1, hs1, norm_mul] at h
  have hterm : ‖riemannZeta s‖ ≤ (‖s‖ / ‖z‖) + (‖s‖ / s.re) := by
    calc
      _ ≤ (‖s‖ + ‖s‖*‖z‖/s.re) / ‖z‖ := (le_div_iff₀ hz).mpr (by simpa [mul_comm] using h)
      _ = _ := by field_simp [hz.ne', hs.ne']
  have h₁ : ‖s‖ / ‖z‖ ≤ 1 + ‖z‖⁻¹ := by
    apply (div_le_iff₀ hz).mpr
    rw [add_mul, inv_mul_cancel₀ hz.ne', one_mul, add_comm]
    simpa [s] using norm_add_le (1:ℂ) z
  have h₂ : ‖s‖ / s.re ≤ 1+|y| := by
    apply (div_le_iff₀ hs).mpr
    have hnorm := Complex.norm_le_abs_re_add_abs_im s
    rw [hsR, hsI, abs_of_nonneg (by positivity : 0 ≤ 1+δ)] at hnorm
    rw [hsR]
    nlinarith only [hnorm, mul_nonneg hd.le (abs_nonneg y)]
  change ‖riemannZeta s‖ ≤ 2*(1+|y|)+‖z‖⁻¹
  linarith [hterm, h₁, h₂, abs_nonneg y]

private theorem zeta_div_upper (δ y : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    ‖riemannZeta (verticalPoint δ y) / verticalPoint δ y‖ ≤
      2*(1+|y|)+‖verticalPoint δ y‖⁻¹ := by
  let s := verticalPoint δ y
  have hsR : s.re = δ := verticalPoint_re δ y
  have hsI : s.im = y := verticalPoint_im δ y
  have hs : 0 < s.re := hsR ▸ hd
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hnorm1 : 7/8 ≤ ‖s-1‖ := by
    have h := Complex.abs_re_le_norm (s-1)
    rw [sub_re, one_re, hsR, abs_of_nonpos (by linarith : δ-1 ≤ 0)] at h
    linarith
  have hs1 : s ≠ 1 := by intro he; rw [he, sub_self, norm_zero] at hnorm1; norm_num at hnorm1
  let E := riemannZeta s - 1/2 - (s-1)⁻¹ - s/12
  have hE : ‖E‖ ≤ ‖s*(s+1)‖ / (12*(s.re+1)) := by
    simpa [E, zero_cpow (neg_ne_zero.mpr hs0), one_div] using
      (zeta_second_order_remainder_explicit_of_pos hs hs1 (N:=1) (by norm_num))
  have hEd : ‖E/s‖ ≤ ‖s+1‖/12 := by
    have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    rw [norm_div]
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ ‖s‖ * ‖s+1‖ / (12*(s.re+1)) := by simpa [norm_mul] using hE
      _ ≤ ‖s‖ * ‖s+1‖ / 12 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        linarith
      _ = _ := by ring
  have hnorm : ‖s+1‖ ≤ δ+1+|y| := by
    simpa [hsR, hsI, abs_of_nonneg (by positivity : 0 ≤ δ+1)] using
      (Complex.norm_le_abs_re_add_abs_im (s+1))
  have he : riemannZeta s / s = (s-1)⁻¹ - (1/2:ℂ)*s⁻¹ + 1/12 + E/s := by
    dsimp only [E]
    field_simp [hs0, sub_ne_zero.mpr hs1]
    ring
  change ‖riemannZeta s / s‖ ≤ _
  rw [he]
  calc
    _ ≤ (‖(s-1)⁻¹‖ + ‖(1/2:ℂ)*s⁻¹‖) + ‖(1/12:ℂ)‖ + ‖E/s‖ :=
      (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
        (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl))
    _ ≤ (8/7+(1/2)*‖s‖⁻¹)+1/12+(δ+1+|y|)/12 := by
      have hInv : ‖(s-1)⁻¹‖ ≤ 8/7 := by
        rw [norm_inv, ← one_div, show (8/7:ℝ) = 1/(7/8) by norm_num]
        exact one_div_le_one_div_of_le (by norm_num) hnorm1
      have hT := hEd.trans (div_le_div_of_nonneg_right hnorm (by norm_num))
      simpa [norm_mul, norm_div] using
        (add_le_add (add_le_add (add_le_add hInv (le_refl ‖(1/2:ℂ)*s⁻¹‖))
          (le_refl ‖(1/12:ℂ)‖)) hT)
    _ ≤ _ := by linarith [inv_nonneg.mpr (norm_nonneg s), abs_nonneg y]

private theorem zetaPairPointwise (δ y : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    ‖riemannZeta (verticalPoint δ y) * riemannZeta (1+verticalPoint δ y) /
      verticalPoint δ y‖ ≤ 8*(1+|y|)^2 + 2*(δ^2+y^2)⁻¹ := by
  let s := verticalPoint δ y
  have hnorm : ‖s‖^2 = δ^2+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s, pow_two]
  calc
    _ = ‖riemannZeta s / s‖ * ‖riemannZeta (1+s)‖ := by
      rw [← norm_mul, div_mul_eq_mul_div]
    _ ≤ (2*(1+|y|)+‖s‖⁻¹)^2 := by
      rw [pow_two]
      exact mul_le_mul (zeta_div_upper δ y hd hd') (zeta_shift_upper δ y hd)
        (norm_nonneg _) (by positivity)
    _ ≤ 8*(1+|y|)^2 + 2*(‖s‖⁻¹)^2 := by nlinarith only [sq_nonneg (2*(1+|y|)-‖s‖⁻¹)]
    _ = _ := by rw [inv_pow, hnorm]

open Filter MeasureTheory Set

private theorem laplace_moment (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y^k * Real.exp (-θ*y)) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), y^k * Real.exp (-θ*y)) = (k.factorial:ℝ) / θ^(k+1) := by
  constructor
  · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k:ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
      (by norm_num) hθ
    simpa [Real.rpow_one, Real.rpow_natCast] using hi
  · have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (k:ℝ)+1) (by positivity) hθ
    have hp : (1/θ) ^ ((k:ℝ)+1) = (1/θ) ^ (k+1:ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast (1/θ) (k+1)
    rw [hp, Real.Gamma_nat_eq_factorial, one_div_pow, mul_comm (1/θ^(k+1)),
      mul_one_div] at hi
    simpa only [add_sub_cancel_right, Real.rpow_natCast, neg_mul] using hi


private theorem laplace_quadratic (θ : ℝ) (hθ : 0 < θ) :
    Integrable (fun y : ℝ => Real.exp (-θ*|y|)*(1+|y|)^2) ∧
      (∫ y : ℝ, Real.exp (-θ*|y|)*(1+|y|)^2) =
        2*(1/θ+2/θ^2+2/θ^3) := by
  let f (y : ℝ) := Real.exp (-θ*y)*(1+y)^2
  obtain ⟨int0, val0⟩ := laplace_moment θ hθ 0
  obtain ⟨int1, val1⟩ := laplace_moment θ hθ 1
  obtain ⟨int2, val2⟩ := laplace_moment θ hθ 2
  have intConstant : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using int0
  have intLinear : IntegrableOn (fun y : ℝ => y*Real.exp (-θ*y)) (Ioi 0) := by
    simpa only [pow_one] using int1
  have intTwiceLinear : IntegrableOn (fun y : ℝ => 2*(y*Real.exp (-θ*y))) (Ioi 0) :=
    intLinear.const_mul 2
  have intNonconstant :
      IntegrableOn (fun y : ℝ => 2*(y*Real.exp (-θ*y)) + y^2*Real.exp (-θ*y)) (Ioi 0) :=
    intTwiceLinear.add int2
  have valConstant : (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)) = 1/θ := by
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] using val0
  have valLinear : (∫ y in Ioi (0:ℝ), y*Real.exp (-θ*y)) = 1/θ^2 := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using val1
  have valQuadratic : (∫ y in Ioi (0:ℝ), y^2*Real.exp (-θ*y)) = 2/θ^3 := by
    convert val2 using 1
    norm_num [Nat.factorial]
  have hsplit : (∫ y in Ioi (0:ℝ), f y) =
      ∫ y in Ioi (0:ℝ), Real.exp (-θ*y) +
        (2*(y*Real.exp (-θ*y)) + y^2*Real.exp (-θ*y)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp [f]
    ring
  have hvalue : (∫ y, f |y|) = 2*(1/θ+2/θ^2+2/θ^3) := by
    rw [integral_comp_abs (f:=f), hsplit]
    rw [integral_add intConstant intNonconstant, integral_add intTwiceLinear int2]
    rw [integral_const_mul, valConstant, valLinear, valQuadratic]
    ring
  change Integrable (fun y => f |y|) ∧ (∫ y, f |y|) = _
  refine ⟨Integrable.of_integral_ne_zero ?_, hvalue⟩
  rw [hvalue]
  positivity


private theorem cauchy_mass (δ : ℝ) (hd : 0 < δ) :
    Integrable (fun y : ℝ => (δ^2+y^2)⁻¹) ∧ (∫ y : ℝ, (δ^2+y^2)⁻¹) = Real.pi/δ := by
  have hδ : δ ≠ 0 := hd.ne'
  have he (y : ℝ) :
      (δ^2+y^2)⁻¹ = (δ^2)⁻¹ * (1+(δ⁻¹*y)^2)⁻¹ := by
    field_simp [hδ, (by positivity : 0 < δ^2+y^2).ne']
  constructor
  · simp_rw [he]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hδ)).const_mul _
  · simp_rw [he]
    rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
    field_simp [hδ]


private theorem integral_bound (θ δ : ℝ) (hθ : 0 < θ) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (∫ y : ℝ, Real.exp (-θ*|y|) *
      ‖riemannZeta (verticalPoint δ y) * riemannZeta (1+verticalPoint δ y) /
        verticalPoint δ y‖) ≤ 16*(1/θ+2/θ^2+2/θ^3)+2*Real.pi/δ := by
  obtain ⟨hi, hI⟩ := laplace_quadratic θ hθ
  obtain ⟨hj, hJ⟩ := cauchy_mass δ hd
  let A (y : ℝ) := Real.exp (-θ*|y|)*(1+|y|)^2
  let B (y : ℝ) := (δ^2+y^2)⁻¹
  have hpoint (y : ℝ) :
      Real.exp (-θ*|y|) * ‖riemannZeta (verticalPoint δ y) *
          riemannZeta (1+verticalPoint δ y) / verticalPoint δ y‖ ≤ 8*A y + 2*B y := by
    have he : Real.exp (-θ*|y|) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith only [mul_nonneg hθ.le (abs_nonneg y)])
    have hi := mul_le_mul_of_nonneg_left (zetaPairPointwise δ y hd hd') (Real.exp_pos (-θ*|y|)).le
    have hj := mul_le_mul_of_nonneg_right he (show 0 ≤ B y by dsimp [B]; positivity)
    dsimp [A, B] at *
    nlinarith only [hi, hj]
  calc
    _ ≤ ∫ y, 8*A y+2*B y :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => by positivity))
        ((hi.const_mul 8).add (hj.const_mul 2)) (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_add (hi.const_mul 8) (hj.const_mul 2), integral_const_mul, integral_const_mul]
      change 8*(∫ y, A y)+2*(∫ y, B y) = _
      rw [hI, hJ]
      ring

end AlpogeZetaPair


theorem Conjectures.Goldbach.AlpogeRouteParityZetaPairIntegral : (∀ (θ δ : ℝ), 0 < θ → 0 < δ → δ ≤ 1/8 →
  let z : ℝ → ℂ := fun y => (δ : ℂ) + (y : ℂ)*Complex.I
  (∫ y : ℝ,
    Real.exp (-θ*|y|) * ‖riemannZeta (z y) * riemannZeta (1+z y) / (z y)‖) ≤
    16*(1/θ + 2/θ^2 + 2/θ^3) + 2*Real.pi/δ) := by
  intro θ δ hθ hδ hδmax
  exact AlpogeZetaPair.integral_bound θ δ hθ hδ hδmax
