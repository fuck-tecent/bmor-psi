import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRing

/-!
# Unit Group and Fundamental Domain of Z[cbrt 2]

Establishes the real and complex embeddings of `CubicInt = Z[cbrt 2]`, proves the
fundamental unit theorem `IsUnit u <-> exists n : Int, u = +- eps0^n` (where
`eps0 = 1 + theta + theta^2`), and constructs the canonical fundamental domain
representative for every nonzero principal ideal of `Z[cbrt 2]`.
-/

namespace HeathBrown2001

noncomputable section

open scoped Classical

/-- Real cube root of 2. -/
def cbrt2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma cbrt2_pos : 0 < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _

lemma cbrt2_nonneg : 0 ≤ cbrt2 := cbrt2_pos.le

lemma cbrt2_pow_three : cbrt2 ^ 3 = 2 := by
  unfold cbrt2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma cbrt2_pow_four : cbrt2 ^ 4 = 2 * cbrt2 := by
  calc cbrt2 ^ 4 = cbrt2 ^ 3 * cbrt2 := by ring
    _ = 2 * cbrt2 := by rw [cbrt2_pow_three]

lemma cbrt2_pow_six : cbrt2 ^ 6 = 4 := by
  calc cbrt2 ^ 6 = (cbrt2 ^ 3) ^ 2 := by ring
    _ = 4 := by rw [cbrt2_pow_three]; norm_num

lemma cbrt2_gt : (5 / 4 : ℝ) < cbrt2 := by
  by_contra h
  push Not at h
  have h3 : cbrt2 ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ cbrt2_nonneg h 3
  rw [cbrt2_pow_three] at h3
  norm_num at h3

lemma cbrt2_lt : cbrt2 < (63 / 50 : ℝ) := by
  by_contra h
  push Not at h
  have h3 : (63 / 50 : ℝ) ^ 3 ≤ cbrt2 ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  rw [cbrt2_pow_three] at h3
  norm_num at h3

lemma cbrt2_sq_gt : (25 / 16 : ℝ) < cbrt2 ^ 2 := by
  nlinarith [cbrt2_gt]

lemma cbrt2_sq_lt : cbrt2 ^ 2 < (3969 / 2500 : ℝ) := by
  nlinarith [cbrt2_lt, cbrt2_pos]

/-- Real embedding sigmaReal : Z[cbrt 2] -> R, sending theta to 2^(1/3). -/
def sigma0Fun (z : CubicInt) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * cbrt2 + (z.c : ℝ) * cbrt2 ^ 2

def sigmaReal : CubicInt →+* ℝ where
  toFun := sigma0Fun
  map_one' := by simp [sigma0Fun]
  map_mul' x y := by
    simp only [sigma0Fun, CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c]
    push_cast
    have h3 := cbrt2_pow_three
    have h4 := cbrt2_pow_four
    linear_combination
      -((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * h3 -
      ((x.c : ℝ) * (y.c : ℝ)) * h4
  map_zero' := by simp [sigma0Fun]
  map_add' x y := by
    simp only [sigma0Fun, CubicInt.add_a, CubicInt.add_b, CubicInt.add_c]
    push_cast
    ring

@[simp] lemma sigma0_apply (z : CubicInt) :
    sigmaReal z = (z.a : ℝ) + (z.b : ℝ) * cbrt2 + (z.c : ℝ) * cbrt2 ^ 2 := rfl

/-- Real and imaginary parts of the complex embedding sigma1 : Z[cbrt 2] -> C. -/
def sigma1Re (z : CubicInt) : ℝ :=
  (z.a : ℝ) - (1 / 2 : ℝ) * (z.b : ℝ) * cbrt2 - (1 / 2 : ℝ) * (z.c : ℝ) * cbrt2 ^ 2

def sigma1Im (z : CubicInt) : ℝ :=
  (Real.sqrt 3 / 2) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)

def sigma1Fun (z : CubicInt) : ℂ := ⟨sigma1Re z, sigma1Im z⟩

def sigma1 : CubicInt →+* ℂ where
  toFun := sigma1Fun
  map_one' := by
    apply Complex.ext <;> simp [sigma1Fun, sigma1Re, sigma1Im]
  map_mul' x y := by
    have h3 := cbrt2_pow_three
    have h4 := cbrt2_pow_four
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [sigma1Fun, Complex.mul_re, sigma1Re, sigma1Im, CubicInt.mul_a, CubicInt.mul_b,
        CubicInt.mul_c]
      push_cast
      linear_combination
        -((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * h3 +
        ((1 / 2 : ℝ) * (x.c : ℝ) * (y.c : ℝ)) * h4 +
        ((1 / 4 : ℝ) * ((x.b : ℝ) * cbrt2 - (x.c : ℝ) * cbrt2 ^ 2) *
          ((y.b : ℝ) * cbrt2 - (y.c : ℝ) * cbrt2 ^ 2)) * hs
    · simp only [sigma1Fun, Complex.mul_im, sigma1Re, sigma1Im, CubicInt.mul_a, CubicInt.mul_b,
        CubicInt.mul_c]
      push_cast
      linear_combination
        -((Real.sqrt 3 / 2) * (x.c : ℝ) * (y.c : ℝ)) * h4
  map_zero' := by
    apply Complex.ext <;> simp [sigma1Fun, sigma1Re, sigma1Im]
  map_add' x y := by
    apply Complex.ext
    · simp only [sigma1Fun, Complex.add_re, sigma1Re, CubicInt.add_a, CubicInt.add_b,
        CubicInt.add_c]
      push_cast; ring
    · simp only [sigma1Fun, Complex.add_im, sigma1Im, CubicInt.add_b, CubicInt.add_c]
      push_cast; ring

@[simp] lemma sigma1_re (z : CubicInt) : (sigma1 z).re = sigma1Re z := rfl
@[simp] lemma sigma1_im (z : CubicInt) : (sigma1 z).im = sigma1Im z := rfl

/-- Squared modulus of the complex embedding: |sigma1(z)|^2. -/
def sigma1NormSq (z : CubicInt) : ℝ := Complex.normSq (sigma1 z)

lemma sigma1NormSq_eq (z : CubicInt) :
    sigma1NormSq z = (sigma1Re z) ^ 2 + (sigma1Im z) ^ 2 := by
  simp [sigma1NormSq, Complex.normSq_apply, sq]

lemma sigma1NormSq_eq_norm_sq (z : CubicInt) :
    sigma1NormSq z = ‖sigma1 z‖ ^ 2 := by
  rw [sigma1NormSq, Complex.normSq_eq_norm_sq]

lemma sigma1NormSq_nonneg (z : CubicInt) : 0 ≤ sigma1NormSq z :=
  Complex.normSq_nonneg _

lemma sigma1NormSq_mul (x y : CubicInt) :
    sigma1NormSq (x * y) = sigma1NormSq x * sigma1NormSq y := by
  simp [sigma1NormSq]

@[simp] lemma sigma1NormSq_one : sigma1NormSq 1 = 1 := by
  simp [sigma1NormSq]

@[simp] lemma sigma1NormSq_neg (z : CubicInt) : sigma1NormSq (-z) = sigma1NormSq z := by
  simp [sigma1NormSq]

/-- Field norm factorization: N(z) = sigmaReal(z) * |sigma1(z)|^2. -/
theorem norm_eq_sigma0_mul_sigma1NormSq (z : CubicInt) :
    (z.norm : ℝ) = sigmaReal z * sigma1NormSq z := by
  rw [sigma1NormSq_eq, sigma0_apply, sigma1Re, sigma1Im]
  simp only [CubicInt.norm]
  push_cast
  have h3 := cbrt2_pow_three
  have h6 := cbrt2_pow_six
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination
    -((z.b : ℝ) ^ 3 - 3 * (z.a : ℝ) * (z.b : ℝ) * (z.c : ℝ)) * h3 -
    ((z.c : ℝ) ^ 3) * h6 -
    (((z.a : ℝ) + (z.b : ℝ) * cbrt2 + (z.c : ℝ) * cbrt2 ^ 2) *
      (1 / 4 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2) ^ 2) * hs

lemma sigma0_eq_zero_iff (z : CubicInt) : sigmaReal z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hn : (z.norm : ℝ) = 0 := by
      rw [norm_eq_sigma0_mul_sigma1NormSq, h, zero_mul]
    exact (CubicInt.norm_eq_zero_iff z).mp (Int.cast_eq_zero.mp hn)
  · rintro rfl; simp

lemma sigma0_injective : Function.Injective sigmaReal := by
  intro x y h
  have h0 : sigmaReal (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((sigma0_eq_zero_iff _).mp h0)

lemma sigma1NormSq_eq_zero_iff (z : CubicInt) : sigma1NormSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hn : (z.norm : ℝ) = 0 := by
      rw [norm_eq_sigma0_mul_sigma1NormSq, h, mul_zero]
    exact (CubicInt.norm_eq_zero_iff z).mp (Int.cast_eq_zero.mp hn)
  · rintro rfl; simp [sigma1NormSq]

lemma sigma1NormSq_pos_of_ne_zero {z : CubicInt} (hz : z ≠ 0) : 0 < sigma1NormSq z :=
  lt_of_le_of_ne (sigma1NormSq_nonneg z) (Ne.symm (mt (sigma1NormSq_eq_zero_iff z).mp hz))

/-- Inverse formulas expressing (a, b, c) in terms of sigmaReal(z), sigma1Re(z), sigma1Im(z). -/
lemma coord_a_eq (z : CubicInt) :
    (z.a : ℝ) = (sigmaReal z + 2 * sigma1Re z) / 3 := by
  simp only [sigma0_apply, sigma1Re]; ring

lemma coord_b_mul_cbrt2_eq (z : CubicInt) :
    (z.b : ℝ) * cbrt2 = (sigmaReal z - sigma1Re z + Real.sqrt 3 * sigma1Im z) / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sigma0_apply, sigma1Re, sigma1Im]
  linear_combination -((1 / 6 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hs

lemma coord_c_mul_cbrt2_sq_eq (z : CubicInt) :
    (z.c : ℝ) * cbrt2 ^ 2 = (sigmaReal z - sigma1Re z - Real.sqrt 3 * sigma1Im z) / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sigma0_apply, sigma1Re, sigma1Im]
  linear_combination ((1 / 6 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hs

lemma abs_re_le_norm (z : CubicInt) : |sigma1Re z| ≤ ‖sigma1 z‖ := by
  simpa [sigma1_re] using Complex.abs_re_le_norm (sigma1 z)

lemma abs_im_le_norm (z : CubicInt) : |sigma1Im z| ≤ ‖sigma1 z‖ := by
  simpa [sigma1_im] using Complex.abs_im_le_norm (sigma1 z)

/-- Cauchy-Schwarz bound |u| + sqrt 3 * |v| <= 2 * sqrt(u^2 + v^2). -/
lemma abs_sub_add_sqrt3_le (u v : ℝ) :
    |u| + Real.sqrt 3 * |v| ≤ 2 * Real.sqrt (u ^ 2 + v ^ 2) := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : (|u| + Real.sqrt 3 * |v|) ^ 2 ≤ (2 * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
    have h1 : (2 * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = 4 * (u ^ 2 + v ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h1]
    have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdiff : 4 * (u ^ 2 + v ^ 2) - (|u| + Real.sqrt 3 * |v|) ^ 2 =
        (Real.sqrt 3 * |u| - |v|) ^ 2 := by
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith [h2, hu2, hv2]
    nlinarith [sq_nonneg (Real.sqrt 3 * |u| - |v|)]
  have hnn : 0 ≤ 2 * Real.sqrt (u ^ 2 + v ^ 2) := by positivity
  nlinarith [sq_nonneg (|u| + Real.sqrt 3 * |v|)]

lemma abs_coord_a_le (z : CubicInt) :
    |(z.a : ℝ)| ≤ (|sigmaReal z| + 2 * ‖sigma1 z‖) / 3 := by
  rw [coord_a_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 : |sigmaReal z + 2 * sigma1Re z| ≤ |sigmaReal z| + |2 * sigma1Re z| := abs_add_le _ _
  have h2 : |2 * sigma1Re z| = 2 * |sigma1Re z| := by rw [abs_mul, abs_of_pos (by norm_num)]
  linarith [abs_re_le_norm z]

lemma abs_coord_b_le (z : CubicInt) :
    |(z.b : ℝ)| * cbrt2 ≤ (|sigmaReal z| + 2 * ‖sigma1 z‖) / 3 := by
  have h0 : |(z.b : ℝ)| * cbrt2 = |(z.b : ℝ) * cbrt2| := by
    rw [abs_mul, abs_of_pos cbrt2_pos]
  rw [h0, coord_b_mul_cbrt2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |sigmaReal z - sigma1Re z + Real.sqrt 3 * sigma1Im z| ≤
      |sigmaReal z| + (|sigma1Re z| + Real.sqrt 3 * |sigma1Im z|) := by
    have h1 := abs_add_le (sigmaReal z - sigma1Re z) (Real.sqrt 3 * sigma1Im z)
    have h2 := abs_sub (sigmaReal z) (sigma1Re z)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at h1
    linarith
  have hcs := abs_sub_add_sqrt3_le (sigma1Re z) (sigma1Im z)
  have hnorm : Real.sqrt ((sigma1Re z) ^ 2 + (sigma1Im z) ^ 2) = ‖sigma1 z‖ := by
    rw [← sigma1NormSq_eq, sigma1NormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm] at hcs
  linarith

lemma abs_coord_c_le (z : CubicInt) :
    |(z.c : ℝ)| * cbrt2 ^ 2 ≤ (|sigmaReal z| + 2 * ‖sigma1 z‖) / 3 := by
  have h0 : |(z.c : ℝ)| * cbrt2 ^ 2 = |(z.c : ℝ) * cbrt2 ^ 2| := by
    rw [abs_mul, abs_of_pos (pow_pos cbrt2_pos 2)]
  rw [h0, coord_c_mul_cbrt2_sq_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |sigmaReal z - sigma1Re z - Real.sqrt 3 * sigma1Im z| ≤
      |sigmaReal z| + (|sigma1Re z| + Real.sqrt 3 * |sigma1Im z|) := by
    have h1 := abs_sub (sigmaReal z - sigma1Re z) (Real.sqrt 3 * sigma1Im z)
    have h2 := abs_sub (sigmaReal z) (sigma1Re z)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at h1
    linarith
  have hcs := abs_sub_add_sqrt3_le (sigma1Re z) (sigma1Im z)
  have hnorm : Real.sqrt ((sigma1Re z) ^ 2 + (sigma1Im z) ^ 2) = ‖sigma1 z‖ := by
    rw [← sigma1NormSq_eq, sigma1NormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm] at hcs
  linarith

/-- The fundamental unit value eps0 = 1 + 2^(1/3) + 2^(2/3) > 1. -/
def eps0 : ℝ := sigmaReal CubicInt.fundUnit

lemma eps0_eq : eps0 = 1 + cbrt2 + cbrt2 ^ 2 := by
  simp [eps0, CubicInt.fundUnit]

lemma eps0_gt : (7 / 2 : ℝ) < eps0 := by
  rw [eps0_eq]; linarith [cbrt2_gt, cbrt2_sq_gt]

lemma eps0_lt : eps0 < (39 / 10 : ℝ) := by
  rw [eps0_eq]; linarith [cbrt2_lt, cbrt2_sq_lt]

lemma eps0_gt_one : (1 : ℝ) < eps0 := by linarith [eps0_gt]

lemma eps0_pos : (0 : ℝ) < eps0 := by linarith [eps0_gt]

lemma log_eps0_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one

lemma sigma0_fundUnitInv : sigmaReal CubicInt.fundUnitInv = eps0⁻¹ := by
  have h : sigmaReal CubicInt.fundUnit * sigmaReal CubicInt.fundUnitInv = 1 := by
    rw [← map_mul, CubicInt.fundUnit_mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right h

/-- Integer powers of the fundamental unit in CubicInt. -/
def fundUnitZPow (n : ℤ) : CubicInt :=
  match n with
  | Int.ofNat k => CubicInt.fundUnit ^ k
  | Int.negSucc k => CubicInt.fundUnitInv ^ (k + 1)

@[simp] lemma fundUnitZPow_zero : fundUnitZPow 0 = 1 := rfl

lemma fundUnitZPow_ofNat (k : ℕ) : fundUnitZPow (k : ℤ) = CubicInt.fundUnit ^ k := rfl

lemma fundUnitZPow_negSucc (k : ℕ) :
    fundUnitZPow (Int.negSucc k) = CubicInt.fundUnitInv ^ (k + 1) := rfl

lemma fundUnitZPow_neg (n : ℤ) : fundUnitZPow n * fundUnitZPow (-n) = 1 := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp [fundUnitZPow]
    | succ m =>
      change CubicInt.fundUnit ^ (m + 1) * CubicInt.fundUnitInv ^ (m + 1) = 1
      rw [← mul_pow, CubicInt.fundUnit_mul_inv, one_pow]
  | negSucc k =>
    change CubicInt.fundUnitInv ^ (k + 1) * CubicInt.fundUnit ^ (k + 1) = 1
    rw [← mul_pow, CubicInt.inv_mul_fundUnit, one_pow]

lemma isUnit_fundUnitZPow (n : ℤ) : IsUnit (fundUnitZPow n) :=
  isUnit_iff_exists_inv.mpr ⟨fundUnitZPow (-n), fundUnitZPow_neg n⟩

lemma sigma0_fundUnitZPow (n : ℤ) : sigmaReal (fundUnitZPow n) = eps0 ^ n := by
  cases n with
  | ofNat k =>
    simp only [fundUnitZPow, map_pow, Int.ofNat_eq_natCast, zpow_natCast]; rfl
  | negSucc k =>
    rw [fundUnitZPow_negSucc, map_pow, sigma0_fundUnitInv, zpow_negSucc, inv_pow]

lemma norm_fundUnitZPow (n : ℤ) : (fundUnitZPow n).norm = 1 := by
  cases n with
  | ofNat k =>
    simp only [fundUnitZPow]
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, CubicInt.norm_mul, ih, CubicInt.norm_fundUnit, mul_one]
  | negSucc k =>
    rw [fundUnitZPow_negSucc]
    induction k + 1 with
    | zero => simp
    | succ m ih => rw [pow_succ, CubicInt.norm_mul, ih, CubicInt.norm_fundUnitInv, mul_one]

lemma sigma1NormSq_fundUnitZPow (n : ℤ) : sigma1NormSq (fundUnitZPow n) = eps0 ^ (-n) := by
  have h := norm_eq_sigma0_mul_sigma1NormSq (fundUnitZPow n)
  rw [norm_fundUnitZPow, Int.cast_one, sigma0_fundUnitZPow] at h
  have hne : eps0 ^ n ≠ 0 := zpow_ne_zero n eps0_pos.ne'
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_right h.symm

lemma fundUnitZPow_add (m n : ℤ) :
    fundUnitZPow (m + n) = fundUnitZPow m * fundUnitZPow n := by
  apply sigma0_injective
  rw [map_mul, sigma0_fundUnitZPow, sigma0_fundUnitZPow, sigma0_fundUnitZPow,
    zpow_add₀ eps0_pos.ne']

/-- No unit of Z[cbrt 2] has real embedding strictly between 1 and eps0. -/
theorem no_unit_in_open_interval (u : CubicInt) (hu : IsUnit u)
    (h1 : 1 < sigmaReal u) (h2 : sigmaReal u < eps0) : False := by
  have hnorm : |u.norm| = 1 := (CubicInt.isUnit_iff_norm_abs_eq_one u).mp hu
  have hnormR : |(u.norm : ℝ)| = 1 := by exact_mod_cast hnorm
  have hsig1 : sigma1NormSq u < 1 := by
    have hmul := norm_eq_sigma0_mul_sigma1NormSq u
    have hpos : 0 < sigmaReal u := by linarith
    have hnn : 0 ≤ sigma1NormSq u := sigma1NormSq_nonneg u
    have habs : sigmaReal u * sigma1NormSq u = 1 := by
      have : |sigmaReal u * sigma1NormSq u| = 1 := by rwa [← hmul]
      rwa [abs_of_nonneg (mul_nonneg hpos.le hnn)] at this
    nlinarith
  have hnorm1 : ‖sigma1 u‖ < 1 := by
    rw [sigma1NormSq_eq_norm_sq] at hsig1
    nlinarith [norm_nonneg (sigma1 u)]
  have hbound : (|sigmaReal u| + 2 * ‖sigma1 u‖) / 3 < (59 / 30 : ℝ) := by
    rw [abs_of_pos (by linarith : 0 < sigmaReal u)]
    linarith [eps0_lt]
  have ha_abs : |(u.a : ℝ)| < 2 := by
    linarith [abs_coord_a_le u]
  have hb_abs : |(u.b : ℝ)| < 2 := by
    have h := abs_coord_b_le u
    nlinarith [cbrt2_gt]
  have hc_abs : |(u.c : ℝ)| < 2 := by
    have h := abs_coord_c_le u
    nlinarith [cbrt2_sq_gt]
  have ha_int : -2 < u.a ∧ u.a < 2 := abs_lt.mp (by exact_mod_cast ha_abs)
  have hb_int : -2 < u.b ∧ u.b < 2 := abs_lt.mp (by exact_mod_cast hb_abs)
  have hc_int : -2 < u.c ∧ u.c < 2 := abs_lt.mp (by exact_mod_cast hc_abs)
  have ha : u.a = -1 ∨ u.a = 0 ∨ u.a = 1 := by omega
  have hb : u.b = -1 ∨ u.b = 0 ∨ u.b = 1 := by omega
  have hc : u.c = -1 ∨ u.c = 0 ∨ u.c = 1 := by omega
  rcases ha with ha | ha | ha <;>
  rcases hb with hb | hb | hb <;>
  rcases hc with hc | hc | hc <;>
  first
  | (norm_num [CubicInt.norm, ha, hb, hc] at hnorm; done)
  | (simp only [sigma0_apply, eps0_eq, ha, hb, hc] at h1 h2; push_cast at h1 h2;
     linarith [cbrt2_gt, cbrt2_lt, cbrt2_sq_gt, cbrt2_sq_lt])

/-- Fundamental unit theorem for Z[cbrt 2]: every unit is +- eps0^n. -/
theorem isUnit_iff_eq_pm_fundUnitZPow (u : CubicInt) :
    IsUnit u ↔ ∃ n : ℤ, u = fundUnitZPow n ∨ u = -fundUnitZPow n := by
  constructor
  · intro hu
    have hu_ne : u ≠ 0 := hu.ne_zero
    have hsig_ne : sigmaReal u ≠ 0 := mt (sigma0_eq_zero_iff u).mp hu_ne
    suffices hpos : ∀ v : CubicInt, IsUnit v → 0 < sigmaReal v → ∃ n : ℤ, v = fundUnitZPow n by
      rcases lt_or_gt_of_ne hsig_ne with hlt | hgt
      · obtain ⟨n, hn⟩ := hpos (-u) hu.neg (by rw [map_neg]; linarith)
        exact ⟨n, Or.inr (by rw [← hn, neg_neg])⟩
      · obtain ⟨n, hn⟩ := hpos u hu hgt
        exact ⟨n, Or.inl hn⟩
    intro v hv hvsig
    set n : ℤ := ⌊Real.log (sigmaReal v) / Real.log eps0⌋
    set w : CubicInt := v * fundUnitZPow (-n)
    have hw_unit : IsUnit w := hv.mul (isUnit_fundUnitZPow (-n))
    have hlog_pos := log_eps0_pos
    have hlo : (n : ℝ) * Real.log eps0 ≤ Real.log (sigmaReal v) := by
      have := Int.floor_le (Real.log (sigmaReal v) / Real.log eps0)
      exact (le_div_iff₀ hlog_pos).mp this
    have hhi : Real.log (sigmaReal v) < ((n : ℝ) + 1) * Real.log eps0 := by
      have := Int.lt_floor_add_one (Real.log (sigmaReal v) / Real.log eps0)
      exact (div_lt_iff₀ hlog_pos).mp this
    have hsig_w : sigmaReal w = sigmaReal v * eps0 ^ (-n) := by
      rw [map_mul, sigma0_fundUnitZPow]
    have hw_ge1 : 1 ≤ sigmaReal w := by
      rw [hsig_w, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos eps0_pos n)]
      have hexp : Real.exp ((n : ℝ) * Real.log eps0) ≤ Real.exp (Real.log (sigmaReal v)) :=
        Real.exp_le_exp.mpr hlo
      rw [Real.exp_log hvsig] at hexp
      have hzp : Real.exp ((n : ℝ) * Real.log eps0) = eps0 ^ n := by
        rw [mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
      linarith
    have hw_lt : sigmaReal w < eps0 := by
      rw [hsig_w, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos eps0_pos n)]
      have hexp : Real.exp (Real.log (sigmaReal v)) < Real.exp (((n : ℝ) + 1) * Real.log eps0) :=
        Real.exp_lt_exp.mpr hhi
      rw [Real.exp_log hvsig] at hexp
      have hzp : Real.exp (((n : ℝ) + 1) * Real.log eps0) = eps0 * eps0 ^ n := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log eps0_pos, mul_comm (n : ℝ),
          ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast, mul_comm]
      linarith
    rcases eq_or_lt_of_le hw_ge1 with hw1 | hwgt
    · have hw_eq : w = 1 := sigma0_injective (by rw [map_one]; exact hw1.symm)
      refine ⟨n, ?_⟩
      calc v = v * (fundUnitZPow (-n) * fundUnitZPow n) := by
              rw [mul_comm (fundUnitZPow (-n)), fundUnitZPow_neg, mul_one]
        _ = w * fundUnitZPow n := by rw [mul_assoc]
        _ = fundUnitZPow n := by rw [hw_eq, one_mul]
    · exact False.elim (no_unit_in_open_interval w hw_unit hwgt hw_lt)
  · rintro ⟨n, rfl | rfl⟩
    · exact isUnit_fundUnitZPow n
    · exact (isUnit_fundUnitZPow n).neg

/-- Canonical fundamental domain in Z[cbrt 2] selecting a unique generator for every
    nonzero principal ideal: sigmaReal(z) > 0 and |sigma1(z)|^2 <= sigmaReal(z)^2 < eps0^3 * |sigma1(z)|^2. -/
def inFundDomain (z : CubicInt) : Prop :=
  0 < sigmaReal z ∧ sigma1NormSq z ≤ (sigmaReal z) ^ 2 ∧ (sigmaReal z) ^ 2 < eps0 ^ 3 * sigma1NormSq z

lemma ne_zero_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) : z ≠ 0 := by
  intro h; have h1 := hz.1; rw [h, map_zero] at h1; linarith

lemma norm_pos_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) : 0 < z.norm := by
  have hR : (0 : ℝ) < (z.norm : ℝ) := by
    rw [norm_eq_sigma0_mul_sigma1NormSq]
    exact mul_pos hz.1 (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hz))
  exact_mod_cast hR

/-- Every nonzero element of Z[cbrt 2] has a unique associate in the fundamental domain. -/
theorem existsUnique_associated_inFundDomain (z : CubicInt) (hz : z ≠ 0) :
    ∃! w : CubicInt, Associated w z ∧ inFundDomain w := by
  have hsig_ne : sigmaReal z ≠ 0 := mt (sigma0_eq_zero_iff z).mp hz
  set z0 : CubicInt := if 0 < sigmaReal z then z else -z
  have hz0_assoc : Associated z0 z := by
    by_cases h : 0 < sigmaReal z
    · simp only [z0, h, ↓reduceIte]; exact Associated.refl z
    · simp only [z0, h, ↓reduceIte]; exact ⟨-1, by simp⟩
  have hz0_pos : 0 < sigmaReal z0 := by
    by_cases h : 0 < sigmaReal z
    · simp only [z0, if_pos h]; exact h
    · simp only [z0, if_neg h, map_neg]
      linarith [lt_of_le_of_ne (not_lt.mp h) hsig_ne]
  have hz0_ne : z0 ≠ 0 := fun h => by rw [h, map_zero] at hz0_pos; linarith
  have hnsq_pos : 0 < sigma1NormSq z0 := sigma1NormSq_pos_of_ne_zero hz0_ne
  set ratio : ℝ := (sigmaReal z0) ^ 2 / sigma1NormSq z0
  have hratio_pos : 0 < ratio := div_pos (sq_pos_of_pos hz0_pos) hnsq_pos
  have h3log_pos : 0 < 3 * Real.log eps0 := by linarith [log_eps0_pos]
  set n : ℤ := ⌊Real.log ratio / (3 * Real.log eps0)⌋
  set w : CubicInt := z0 * fundUnitZPow (-n)
  have hw_assoc : Associated w z :=
    (Associated.symm ⟨(isUnit_fundUnitZPow (-n)).unit, rfl⟩).trans hz0_assoc
  have hw_sig0 : sigmaReal w = sigmaReal z0 * eps0 ^ (-n) := by
    rw [map_mul, sigma0_fundUnitZPow]
  have hw_sig1 : sigma1NormSq w = sigma1NormSq z0 * eps0 ^ n := by
    rw [sigma1NormSq_mul, sigma1NormSq_fundUnitZPow, neg_neg]
  have hw_pos : 0 < sigmaReal w := by
    rw [hw_sig0]; exact mul_pos hz0_pos (zpow_pos eps0_pos (-n))
  have hlo : (n : ℝ) * (3 * Real.log eps0) ≤ Real.log ratio :=
    (le_div_iff₀ h3log_pos).mp (Int.floor_le _)
  have hhi : Real.log ratio < ((n : ℝ) + 1) * (3 * Real.log eps0) :=
    (div_lt_iff₀ h3log_pos).mp (Int.lt_floor_add_one _)
  have hexp_lo : eps0 ^ (3 * n) ≤ ratio := by
    have h1 := Real.exp_le_exp.mpr hlo
    rw [Real.exp_log hratio_pos] at h1
    have h2 : Real.exp ((n : ℝ) * (3 * Real.log eps0)) = eps0 ^ (3 * n) := by
      have : (n : ℝ) * (3 * Real.log eps0) = ((3 * n : ℤ) : ℝ) * Real.log eps0 := by push_cast; ring
      rw [this, mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
    linarith
  have hexp_hi : ratio < eps0 ^ 3 * eps0 ^ (3 * n) := by
    have h1 := Real.exp_lt_exp.mpr hhi
    rw [Real.exp_log hratio_pos] at h1
    have h2 : Real.exp (((n : ℝ) + 1) * (3 * Real.log eps0)) = eps0 ^ 3 * eps0 ^ (3 * n) := by
      have : ((n : ℝ) + 1) * (3 * Real.log eps0) =
          ((3 : ℕ) : ℝ) * Real.log eps0 + ((3 * n : ℤ) : ℝ) * Real.log eps0 := by push_cast; ring
      rw [this, Real.exp_add, mul_comm ((3 : ℕ) : ℝ), ← Real.rpow_def_of_pos eps0_pos,
        Real.rpow_natCast, mul_comm ((3 * n : ℤ) : ℝ), ← Real.rpow_def_of_pos eps0_pos,
        Real.rpow_intCast]
    linarith
  have hw_ratio : (sigmaReal w) ^ 2 / sigma1NormSq w = ratio / eps0 ^ (3 * n) := by
    rw [hw_sig0, hw_sig1]
    have hne : eps0 ≠ 0 := eps0_pos.ne'
    have hzp : (eps0 ^ (-n)) ^ 2 / eps0 ^ n = (eps0 ^ (3 * n))⁻¹ := by
      rw [← zpow_natCast (eps0 ^ (-n)) 2, ← zpow_mul, ← zpow_sub₀ hne, ← zpow_neg]
      congr 1; ring
    rw [mul_pow, mul_div_mul_comm, hzp, ← div_eq_mul_inv]
  have hw_dom : inFundDomain w := by
    refine ⟨hw_pos, ?_, ?_⟩
    · rw [← one_le_div (sigma1NormSq_pos_of_ne_zero (fun h => by rw [h, map_zero] at hw_pos; linarith)),
        hw_ratio, one_le_div (zpow_pos eps0_pos (3 * n))]
      exact hexp_lo
    · rw [← div_lt_iff₀ (sigma1NormSq_pos_of_ne_zero (fun h => by rw [h, map_zero] at hw_pos; linarith)),
        hw_ratio, div_lt_iff₀ (zpow_pos eps0_pos (3 * n))]
      exact hexp_hi
  refine ⟨w, ⟨hw_assoc, hw_dom⟩, ?_⟩
  intro w' ⟨hw'_assoc, hw'_dom⟩
  have hww' : Associated w' w := hw'_assoc.trans hw_assoc.symm
  obtain ⟨u, hu⟩ := hww'
  obtain ⟨k, hk | hk⟩ := (isUnit_iff_eq_pm_fundUnitZPow u.val).mp u.isUnit
  · have hsig_eq : sigmaReal w = sigmaReal w' * eps0 ^ k := by
      rw [← hu, map_mul, hk, sigma0_fundUnitZPow]
    have hnsq_eq : sigma1NormSq w = sigma1NormSq w' * eps0 ^ (-k) := by
      rw [← hu, sigma1NormSq_mul, hk, sigma1NormSq_fundUnitZPow]
    have hw'_nsq_pos : 0 < sigma1NormSq w' :=
      sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hw'_dom)
    have hrat_eq : (sigmaReal w) ^ 2 / sigma1NormSq w =
        eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w') := by
      rw [hsig_eq, hnsq_eq, mul_pow]
      have hne : eps0 ≠ 0 := eps0_pos.ne'
      have hzp : (eps0 ^ k) ^ 2 / eps0 ^ (-k) = eps0 ^ (3 * k) := by
        rw [← zpow_natCast (eps0 ^ k) 2, ← zpow_mul, ← zpow_sub₀ hne]; congr 1; ring
      rw [mul_div_mul_comm, hzp, mul_comm]
    have hlo_w : 1 ≤ (sigmaReal w) ^ 2 / sigma1NormSq w :=
      (one_le_div (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hw_dom))).mpr hw_dom.2.1
    have hhi_w : (sigmaReal w) ^ 2 / sigma1NormSq w < eps0 ^ 3 :=
      (div_lt_iff₀ (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hw_dom))).mpr hw_dom.2.2
    have hlo_w' : 1 ≤ (sigmaReal w') ^ 2 / sigma1NormSq w' :=
      (one_le_div hw'_nsq_pos).mpr hw'_dom.2.1
    have hhi_w' : (sigmaReal w') ^ 2 / sigma1NormSq w' < eps0 ^ 3 :=
      (div_lt_iff₀ hw'_nsq_pos).mpr hw'_dom.2.2
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : 3 * k ≤ -3 := by omega
        have hzp : eps0 ^ (3 * k) ≤ eps0 ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ eps0_gt_one.le hle
        have hlt1 : eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w') < 1 := by
          calc eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w')
              < eps0 ^ (-3 : ℤ) * eps0 ^ 3 := by
                have hpos := zpow_pos eps0_pos (3 * k)
                have h1 : eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w') <
                    eps0 ^ (3 * k) * eps0 ^ 3 :=
                  mul_lt_mul_of_pos_left hhi_w' hpos
                have h2 : eps0 ^ (3 * k) * eps0 ^ 3 ≤ eps0 ^ (-3 : ℤ) * eps0 ^ 3 :=
                  mul_le_mul_of_nonneg_right hzp (pow_pos eps0_pos 3).le
                linarith
            _ = 1 := by rw [zpow_neg, show (eps0 ^ (3 : ℤ)) = eps0 ^ 3 by norm_cast,
                inv_mul_cancel₀ (pow_pos eps0_pos 3).ne']
        linarith
      · have hge : (3 : ℤ) ≤ 3 * k := by omega
        have hzp : eps0 ^ (3 : ℤ) ≤ eps0 ^ (3 * k) :=
          zpow_le_zpow_right₀ eps0_gt_one.le hge
        have hge3 : eps0 ^ 3 ≤ eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w') := by
          calc eps0 ^ 3 = eps0 ^ (3 : ℤ) * 1 := by norm_cast; ring
            _ ≤ eps0 ^ (3 * k) * ((sigmaReal w') ^ 2 / sigma1NormSq w') :=
              mul_le_mul hzp hlo_w' zero_le_one (zpow_pos eps0_pos (3 * k)).le
        linarith
    rw [hk0, fundUnitZPow_zero] at hk
    rw [← hu, hk, mul_one]
  · have hsig_neg : sigmaReal w < 0 := by
      rw [← hu, map_mul, hk, map_neg, sigma0_fundUnitZPow]
      have hpos := mul_pos hw'_dom.1 (zpow_pos eps0_pos k)
      linarith
    linarith [hw_dom.1]

/-- Coordinate bounds for fundamental domain elements of norm at most X. -/
theorem coord_bound_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) {R : ℝ} (hR : 0 ≤ R)
    (hnorm : (z.norm : ℝ) ≤ R ^ 3) :
    sigmaReal z ≤ eps0 * R ∧ ‖sigma1 z‖ ≤ R ∧
      |(z.a : ℝ)| ≤ 2 * R ∧ |(z.b : ℝ)| ≤ 2 * R ∧ |(z.c : ℝ)| ≤ 2 * R := by
  have hmul := norm_eq_sigma0_mul_sigma1NormSq z
  have hsig0_le : sigmaReal z ≤ eps0 * R := by
    have hcube : (sigmaReal z) ^ 3 ≤ (eps0 * R) ^ 3 := by
      have h1 : (sigmaReal z) ^ 3 ≤ eps0 ^ 3 * (sigmaReal z * sigma1NormSq z) := by
        have := mul_lt_mul_of_pos_left hz.2.2 hz.1
        linarith
      rw [← hmul] at h1
      calc (sigmaReal z) ^ 3 ≤ eps0 ^ 3 * (z.norm : ℝ) := h1
        _ ≤ eps0 ^ 3 * R ^ 3 := mul_le_mul_of_nonneg_left hnorm (pow_pos eps0_pos 3).le
        _ = (eps0 * R) ^ 3 := by ring
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (mul_nonneg eps0_pos.le hR) (by norm_num : 3 ≠ 0)
    linarith
  have hnorm1_le : ‖sigma1 z‖ ≤ R := by
    have hcube : ‖sigma1 z‖ ^ 3 ≤ R ^ 3 := by
      have hle : ‖sigma1 z‖ ≤ sigmaReal z := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hz.1.le]
        exact Real.sqrt_le_sqrt (by rw [← sigma1NormSq_eq_norm_sq]; exact hz.2.1)
      have h1 : ‖sigma1 z‖ ^ 3 = ‖sigma1 z‖ * sigma1NormSq z := by
        rw [sigma1NormSq_eq_norm_sq]; ring
      rw [h1]
      calc ‖sigma1 z‖ * sigma1NormSq z ≤ sigmaReal z * sigma1NormSq z :=
            mul_le_mul_of_nonneg_right hle (sigma1NormSq_nonneg z)
        _ = (z.norm : ℝ) := hmul.symm
        _ ≤ R ^ 3 := hnorm
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hR (by norm_num : 3 ≠ 0)
    linarith
  have hcomb : (|sigmaReal z| + 2 * ‖sigma1 z‖) / 3 ≤ 2 * R := by
    rw [abs_of_pos hz.1]
    nlinarith [eps0_lt]
  refine ⟨hsig0_le, hnorm1_le, ?_, ?_, ?_⟩
  · linarith [abs_coord_a_le z]
  · have h := abs_coord_b_le z
    nlinarith [cbrt2_gt]
  · have h := abs_coord_c_le z
    nlinarith [cbrt2_sq_gt]

/-- Finite set of all fundamental-domain representatives with norm <= X. -/
def fundDomainFinset (X : ℝ) : Finset CubicInt :=
  let M : ℤ := ⌈2 * max 1 (X ^ ((1 : ℝ) / 3))⌉
  let box : Finset CubicInt :=
    ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M) ×ˢ Finset.Icc (-M) M).image
      (fun t => ⟨t.1.1, t.1.2, t.2⟩)
  box.filter (fun z => inFundDomain z ∧ (z.norm : ℝ) ≤ X)

lemma mem_fundDomainFinset {X : ℝ} {z : CubicInt} :
    z ∈ fundDomainFinset X ↔ inFundDomain z ∧ (z.norm : ℝ) ≤ X := by
  unfold fundDomainFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hdom, hnorm⟩
  have hXpos : 0 < X := by
    have : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast norm_pos_of_inFundDomain hdom
    linarith
  set R : ℝ := max 1 (X ^ ((1 : ℝ) / 3))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_nn : 0 ≤ R := by linarith
  have hX_le : X ≤ R ^ 3 := by
    have h1 : X ^ ((1 : ℝ) / 3) ≤ R := le_max_right _ _
    have h2 : (X ^ ((1 : ℝ) / 3)) ^ 3 ≤ R ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hXpos.le _) h1 3
    have h3 : (X ^ ((1 : ℝ) / 3)) ^ 3 = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    linarith
  have ⟨_, _, ha, hb, hc⟩ := coord_bound_of_inFundDomain hdom hR_nn (hnorm.trans hX_le)
  have hM : 2 * R ≤ (⌈2 * R⌉ : ℝ) := Int.le_ceil (2 * R)
  have haI : -⌈2 * R⌉ ≤ z.a ∧ z.a ≤ ⌈2 * R⌉ := by
    have h1 := abs_le.mp (ha.trans hM)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hbI : -⌈2 * R⌉ ≤ z.b ∧ z.b ≤ ⌈2 * R⌉ := by
    have h1 := abs_le.mp (hb.trans hM)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hcI : -⌈2 * R⌉ ≤ z.c ∧ z.c ≤ ⌈2 * R⌉ := by
    have h1 := abs_le.mp (hc.trans hM)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact ⟨((z.a, z.b), z.c), ⟨⟨haI, hbI⟩, hcI⟩, by cases z; rfl⟩

/-- Number of nonzero ideals of Z[cbrt 2] with norm <= X. -/
def idealCount (X : ℝ) : ℕ := (fundDomainFinset X).card

/-- Multiplication by a fixed nonzero element alpha bijects ideals of norm <= X / |N(alpha)|
    onto ideals divisible by alpha with norm <= X. -/
theorem card_ideal_dvd_eq_idealCount {α : CubicInt} (hα : α ≠ 0) (X : ℝ) :
    ((fundDomainFinset X).filter (fun z => α ∣ z)).card =
      idealCount (X / (α.norm.natAbs : ℝ)) := by
  have hN_pos : (0 : ℝ) < (α.norm.natAbs : ℝ) := by
    have : α.norm ≠ 0 := mt (CubicInt.norm_eq_zero_iff α).mp hα
    exact_mod_cast Int.natAbs_pos.mpr this
  let canon : CubicInt → CubicInt := fun w =>
    if h : w = 0 then 0 else Classical.choose (existsUnique_associated_inFundDomain w h)
  have hcanon_spec : ∀ w : CubicInt, w ≠ 0 →
      Associated (canon w) w ∧ inFundDomain (canon w) := fun w hw => by
    simp only [canon, hw, ↓reduceDIte]
    exact (Classical.choose_spec (existsUnique_associated_inFundDomain w hw)).1
  have hcanon_uniq : ∀ {w u : CubicInt}, w ≠ 0 → Associated u w → inFundDomain u →
      u = canon w := fun {w u} hw ha hd => by
    simp only [canon, hw, ↓reduceDIte]
    exact (Classical.choose_spec (existsUnique_associated_inFundDomain w hw)).2 u ⟨ha, hd⟩
  have hnorm_assoc : ∀ {x y : CubicInt}, Associated x y → x.norm.natAbs = y.norm.natAbs := by
    rintro x y ⟨u, rfl⟩
    rw [CubicInt.norm_mul, Int.natAbs_mul]
    have hu : |u.val.norm| = 1 := (CubicInt.isUnit_iff_norm_abs_eq_one u.val).mp u.isUnit
    have hu' : u.val.norm.natAbs = 1 := by
      have : (u.val.norm.natAbs : ℤ) = 1 := by simpa [Int.natCast_natAbs] using hu
      exact_mod_cast this
    rw [hu', mul_one]
  unfold idealCount
  refine Finset.card_bij (fun z hz => canon (Classical.choose (Finset.mem_filter.mp hz).2)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, mem_fundDomainFinset] at hz
    rcases hz with ⟨⟨hzdom, hznorm⟩, hdvd⟩
    set q := Classical.choose hdvd
    have hq_eq : z = α * q := Classical.choose_spec hdvd
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq_eq
      exact ne_zero_of_inFundDomain hzdom hq_eq
    have ⟨hca, hcd⟩ := hcanon_spec q hq_ne
    rw [mem_fundDomainFinset]
    refine ⟨hcd, ?_⟩
    have hq_nat : (canon q).norm.natAbs = q.norm.natAbs := hnorm_assoc hca
    have hz_nat : z.norm.natAbs = α.norm.natAbs * q.norm.natAbs := by
      rw [hq_eq, CubicInt.norm_mul, Int.natAbs_mul]
    have hcn_pos : 0 < (canon q).norm := norm_pos_of_inFundDomain hcd
    have hzn_pos : 0 < z.norm := norm_pos_of_inFundDomain hzdom
    have hcn_eq : ((canon q).norm : ℝ) = ((canon q).norm.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hcn_pos.le]
    have hzn_eq : (z.norm : ℝ) = (z.norm.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hzn_pos.le]
    rw [le_div_iff₀ hN_pos, hcn_eq, hq_nat]
    have hprod : ((q.norm.natAbs : ℝ) * (α.norm.natAbs : ℝ)) = (z.norm : ℝ) := by
      rw [hzn_eq, hz_nat]; push_cast; ring
    linarith
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_filter, mem_fundDomainFinset] at hz₁ hz₂
    set q₁ := Classical.choose hz₁.2
    set q₂ := Classical.choose hz₂.2
    have hq₁ : z₁ = α * q₁ := Classical.choose_spec hz₁.2
    have hq₂ : z₂ = α * q₂ := Classical.choose_spec hz₂.2
    have hq₁_ne : q₁ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hq₁; exact ne_zero_of_inFundDomain hz₁.1.1 hq₁
    have hq₂_ne : q₂ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hq₂; exact ne_zero_of_inFundDomain hz₂.1.1 hq₂
    have ha₁ := (hcanon_spec q₁ hq₁_ne).1
    have ha₂ := (hcanon_spec q₂ hq₂_ne).1
    have hq12 : Associated q₁ q₂ := (ha₁.symm.trans (by rw [heq]; exact ha₂))
    have hz12 : Associated z₁ z₂ := by
      rw [hq₁, hq₂]
      exact hq12.mul_left α
    have h1 := hcanon_uniq (ne_zero_of_inFundDomain hz₂.1.1) hz12 hz₁.1.1
    have h2 := hcanon_uniq (ne_zero_of_inFundDomain hz₂.1.1) (Associated.refl z₂) hz₂.1.1
    exact h1.trans h2.symm
  · intro w hw
    rw [mem_fundDomainFinset] at hw
    have hw_ne : w ≠ 0 := ne_zero_of_inFundDomain hw.1
    have hαw_ne : α * w ≠ 0 := mul_ne_zero hα hw_ne
    refine ⟨canon (α * w), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_fundDomainFinset]
      have ⟨hca, hcd⟩ := hcanon_spec (α * w) hαw_ne
      refine ⟨⟨hcd, ?_⟩, ?_⟩
      · have hcn_pos : 0 < (canon (α * w)).norm := norm_pos_of_inFundDomain hcd
        have hwn_pos : 0 < w.norm := norm_pos_of_inFundDomain hw.1
        have hcn_eq : ((canon (α * w)).norm : ℝ) = ((canon (α * w)).norm.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hcn_pos.le]
        have hwn_eq : (w.norm : ℝ) = (w.norm.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hwn_pos.le]
        rw [hcn_eq, hnorm_assoc hca, CubicInt.norm_mul, Int.natAbs_mul]
        push_cast
        have hle := (le_div_iff₀ hN_pos).mp hw.2
        rw [hwn_eq] at hle
        linarith
      · exact hca.dvd_iff_dvd_right.mpr (dvd_mul_right α w)
    · have hdvd : α ∣ canon (α * w) :=
        (hcanon_spec (α * w) hαw_ne).1.dvd_iff_dvd_right.mpr (dvd_mul_right α w)
      set q := Classical.choose hdvd
      have hq : canon (α * w) = α * q := Classical.choose_spec hdvd
      have hαq_assoc : Associated (α * q) (α * w) := by
        rw [← hq]; exact (hcanon_spec (α * w) hαw_ne).1
      obtain ⟨u, hu⟩ := hαq_assoc
      have hqw : Associated q w := ⟨u, mul_left_cancel₀ hα (by rw [← mul_assoc, hu])⟩
      have hq_ne : q ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hq
        exact ne_zero_of_inFundDomain (hcanon_spec (α * w) hαw_ne).2 hq
      exact (hcanon_uniq hq_ne hqw.symm hw.1).symm

end

end HeathBrown2001
