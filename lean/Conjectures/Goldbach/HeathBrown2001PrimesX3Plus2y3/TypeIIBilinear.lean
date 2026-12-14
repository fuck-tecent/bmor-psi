import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRing

/-!
# Module 5A: Type II Bilinear Sums and 3D Lattice Geometry in Z[cbrt 2]

Establishes the algebraic, geometric, and Cauchy-Schwarz bilinear dispersion machinery
for Heath-Brown (2001) Type II sums over Z[theta] (theta = cbrt 2):

1. Real embedding realEmbed : CubicInt -> R, complex norm form complexNormForm >= 0,
   exact factorization norm z = realEmbed z * complexNormForm z, coordinate recovery
   max(|a|, |b|, |c|) <= (|realEmbed z| + 2 * sqrt(2 * complexNormForm z)) / 3,
   and fundamental-unit associate normalization into the balanced box
   max(|a|, |b|, |c|) <= 4 * |norm z|^(1/3).
2. Exact 3D orthogonality theorem: the binary cubic condition (beta * gamma).c = 0
   is t2Dot3 (beta.a, beta.b, beta.c) (revVec gamma) = 0; when t2Cross3 u v != 0,
   the common orthogonal lattice {beta in Z^3 : t2Dot3 beta u = 0 and t2Dot3 beta v = 0}
   is precisely Z * primVec(t2Cross3 u v).
3. Lattice box counting on 1D lines (<= 2 * floor(B / ||primVec(u x v)||_inf) + 1)
   and 2D planes (<= (2*B + 1)^2) inside [-B, B]^3.
4. Cauchy-Schwarz Type II bilinear dispersion inequality and collinear / non-collinear
   cross-product split over bounded CubicInt boxes.
-/

namespace HeathBrown2001

open Finset

/-! ## Section 1: Real Embedding, Complex Norm Form & Balanced Associate Box -/

/-- The real cube root of 2. -/
noncomputable def thetaR : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma thetaR_pos : 0 < thetaR := by
  unfold thetaR; positivity

lemma thetaR_cube : thetaR ^ 3 = 2 := by
  unfold thetaR
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma thetaR_gt_one : 1 < thetaR := by
  by_contra h
  push Not at h
  have h3 : thetaR ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ thetaR_pos.le h 3
  rw [thetaR_cube] at h3
  norm_num at h3

lemma thetaR_lt_two : thetaR < 2 := by
  by_contra h
  push Not at h
  have h3 : (2 : ℝ) ^ 3 ≤ thetaR ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  rw [thetaR_cube] at h3
  norm_num at h3

/-- The real embedding sigma_0 : Z[cbrt 2] -> R sending a + b*theta + c*theta^2 to R. -/
noncomputable def realEmbed (z : CubicInt) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * thetaR + (z.c : ℝ) * thetaR ^ 2

@[simp] lemma realEmbed_zero : realEmbed 0 = 0 := by
  simp [realEmbed]

@[simp] lemma realEmbed_one : realEmbed 1 = 1 := by
  simp [realEmbed]

lemma realEmbed_neg (z : CubicInt) : realEmbed (-z) = -realEmbed z := by
  simp [realEmbed]; ring

lemma realEmbed_add (x y : CubicInt) : realEmbed (x + y) = realEmbed x + realEmbed y := by
  simp [realEmbed]; ring

lemma realEmbed_mul (x y : CubicInt) : realEmbed (x * y) = realEmbed x * realEmbed y := by
  simp only [realEmbed, CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c]
  push_cast
  have h3 : thetaR ^ 3 = 2 := thetaR_cube
  have h4 : thetaR ^ 4 = 2 * thetaR := by
    calc thetaR ^ 4 = thetaR ^ 3 * thetaR := by ring
      _ = 2 * thetaR := by rw [h3]
  linear_combination
    -((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * h3
    - (x.c : ℝ) * (y.c : ℝ) * h4

lemma realEmbed_fundUnit : realEmbed CubicInt.fundUnit = 1 + thetaR + thetaR ^ 2 := by
  simp [realEmbed, CubicInt.fundUnit]

lemma realEmbed_fundUnit_gt_three : 3 < realEmbed CubicInt.fundUnit := by
  rw [realEmbed_fundUnit]
  have h1 := thetaR_gt_one
  have h2 : 1 < thetaR ^ 2 := by nlinarith
  linarith

lemma realEmbed_fundUnit_lt_seven : realEmbed CubicInt.fundUnit < 7 := by
  rw [realEmbed_fundUnit]
  have h1 := thetaR_lt_two
  have h2 : thetaR ^ 2 < 4 := by nlinarith [thetaR_pos]
  linarith

lemma realEmbed_fundUnitInv_mul :
    realEmbed CubicInt.fundUnitInv * realEmbed CubicInt.fundUnit = 1 := by
  rw [← realEmbed_mul, CubicInt.inv_mul_fundUnit, realEmbed_one]

/-- Positive-definite quadratic form Q(z) = |sigma_1(z)|^2 from the complex conjugate pair. -/
noncomputable def complexNormForm (z : CubicInt) : ℝ :=
  (z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 * thetaR ^ 2 + (z.c : ℝ) ^ 2 * thetaR ^ 4
    - (z.a : ℝ) * (z.b : ℝ) * thetaR
    - (z.a : ℝ) * (z.c : ℝ) * thetaR ^ 2
    - (z.b : ℝ) * (z.c : ℝ) * thetaR ^ 3

lemma complexNormForm_eq_half_sum_sq (z : CubicInt) :
    2 * complexNormForm z =
      ((z.a : ℝ) - (z.b : ℝ) * thetaR) ^ 2 +
      ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) ^ 2 +
      ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) ^ 2 := by
  unfold complexNormForm
  ring

lemma complexNormForm_nonneg (z : CubicInt) : 0 ≤ complexNormForm z := by
  have h := complexNormForm_eq_half_sum_sq z
  have hsq : 0 ≤ ((z.a : ℝ) - (z.b : ℝ) * thetaR) ^ 2 +
      ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) ^ 2 +
      ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) ^ 2 := by positivity
  linarith

/-- Exact algebraic factorization N(z) = realEmbed(z) * complexNormForm(z). -/
lemma norm_eq_realEmbed_mul_complexNormForm (z : CubicInt) :
    (CubicInt.norm z : ℝ) = realEmbed z * complexNormForm z := by
  simp only [CubicInt.norm, realEmbed, complexNormForm]
  push_cast
  have h3 : thetaR ^ 3 = 2 := thetaR_cube
  have h6 : thetaR ^ 6 = 4 := by
    calc thetaR ^ 6 = (thetaR ^ 3) ^ 2 := by ring
      _ = 4 := by rw [h3]; norm_num
  linear_combination
    -(z.b : ℝ) ^ 3 * h3 - (z.c : ℝ) ^ 3 * h6 + 3 * (z.a : ℝ) * (z.b : ℝ) * (z.c : ℝ) * h3

lemma realEmbed_ne_zero_of_ne_zero {z : CubicInt} (hz : z ≠ 0) : realEmbed z ≠ 0 := by
  intro h0
  have hnorm : (CubicInt.norm z : ℝ) = 0 := by
    rw [norm_eq_realEmbed_mul_complexNormForm, h0, zero_mul]
  have hnormZ : CubicInt.norm z = 0 := by exact_mod_cast hnorm
  exact hz ((CubicInt.norm_eq_zero_iff z).mp hnormZ)

/-- Coordinate recovery: |z.a|, |z.b|, |z.c| are controlled by |realEmbed z| and sqrt(complexNormForm z). -/
lemma abs_coords_le_of_embed_and_quad (z : CubicInt) :
    |(z.a : ℝ)| ≤ (|realEmbed z| + 2 * Real.sqrt (2 * complexNormForm z)) / 3 ∧
    |(z.b : ℝ)| ≤ (|realEmbed z| + 2 * Real.sqrt (2 * complexNormForm z)) / 3 ∧
    |(z.c : ℝ)| ≤ (|realEmbed z| + 2 * Real.sqrt (2 * complexNormForm z)) / 3 := by
  set S : ℝ := Real.sqrt (2 * complexNormForm z)
  have h2Q := complexNormForm_eq_half_sum_sq z
  have hd1 : |(z.a : ℝ) - (z.b : ℝ) * thetaR| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) ^ 2 +
        ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) ^ 2 := by positivity
    linarith
  have hd2 : |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ ((z.a : ℝ) - (z.b : ℝ) * thetaR) ^ 2 +
        ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) ^ 2 := by positivity
    linarith
  have hd3 : |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ ((z.a : ℝ) - (z.b : ℝ) * thetaR) ^ 2 +
        ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) ^ 2 := by positivity
    linarith
  have ha : |(z.a : ℝ)| ≤ (|realEmbed z| + 2 * S) / 3 := by
    have h3a : 3 * (z.a : ℝ) =
        realEmbed z + ((z.a : ℝ) - (z.b : ℝ) * thetaR) - ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) := by
      unfold realEmbed; ring
    have htri : |3 * (z.a : ℝ)| ≤
        |realEmbed z| + |(z.a : ℝ) - (z.b : ℝ) * thetaR| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| := by
      rw [h3a]
      calc |realEmbed z + ((z.a : ℝ) - (z.b : ℝ) * thetaR) - ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ))|
          ≤ |realEmbed z + ((z.a : ℝ) - (z.b : ℝ) * thetaR)| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| :=
            abs_sub _ _
        _ ≤ |realEmbed z| + |(z.a : ℝ) - (z.b : ℝ) * thetaR| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| := by
            linarith [abs_add_le (realEmbed z) ((z.a : ℝ) - (z.b : ℝ) * thetaR)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    linarith
  have hb : |(z.b : ℝ)| ≤ (|realEmbed z| + 2 * S) / 3 := by
    have h3b : 3 * ((z.b : ℝ) * thetaR) =
        realEmbed z - ((z.a : ℝ) - (z.b : ℝ) * thetaR) + ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) := by
      unfold realEmbed; ring
    have htri : |3 * ((z.b : ℝ) * thetaR)| ≤
        |realEmbed z| + |(z.a : ℝ) - (z.b : ℝ) * thetaR| + |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| := by
      rw [h3b]
      calc |realEmbed z - ((z.a : ℝ) - (z.b : ℝ) * thetaR) + ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2)|
          ≤ |realEmbed z - ((z.a : ℝ) - (z.b : ℝ) * thetaR)| + |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| :=
            abs_add_le _ _
        _ ≤ |realEmbed z| + |(z.a : ℝ) - (z.b : ℝ) * thetaR| + |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| := by
            linarith [abs_sub (realEmbed z) ((z.a : ℝ) - (z.b : ℝ) * thetaR)]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos thetaR_pos] at htri
    have hge : 3 * |(z.b : ℝ)| ≤ 3 * (|(z.b : ℝ)| * thetaR) := by
      nlinarith [abs_nonneg (z.b : ℝ), thetaR_gt_one]
    linarith
  have hc : |(z.c : ℝ)| ≤ (|realEmbed z| + 2 * S) / 3 := by
    have h3c : 3 * ((z.c : ℝ) * thetaR ^ 2) =
        realEmbed z - ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) + ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)) := by
      unfold realEmbed; ring
    have htri : |3 * ((z.c : ℝ) * thetaR ^ 2)| ≤
        |realEmbed z| + |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| := by
      rw [h3c]
      calc |realEmbed z - ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2) + ((z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ))|
          ≤ |realEmbed z - ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2)| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| :=
            abs_add_le _ _
        _ ≤ |realEmbed z| + |(z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2| + |(z.c : ℝ) * thetaR ^ 2 - (z.a : ℝ)| := by
            linarith [abs_sub (realEmbed z) ((z.b : ℝ) * thetaR - (z.c : ℝ) * thetaR ^ 2)]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (pow_pos thetaR_pos 2)] at htri
    have ht2 : 1 ≤ thetaR ^ 2 := by nlinarith [thetaR_gt_one]
    have hge : 3 * |(z.c : ℝ)| ≤ 3 * (|(z.c : ℝ)| * thetaR ^ 2) := by
      nlinarith [abs_nonneg (z.c : ℝ)]
    linarith
  exact ⟨ha, hb, hc⟩

/-- Integer powers of the fundamental unit eps = 1 + theta + theta^2 in CubicInt. -/
def typeIIFundUnitZPow : ℤ → CubicInt
  | Int.ofNat n => CubicInt.fundUnit ^ n
  | Int.negSucc n => CubicInt.fundUnitInv ^ (n + 1)

lemma norm_pow (z : CubicInt) (n : ℕ) : CubicInt.norm (z ^ n) = (CubicInt.norm z) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, CubicInt.norm_mul, ih, pow_succ]

lemma realEmbed_pow (z : CubicInt) (n : ℕ) : realEmbed (z ^ n) = (realEmbed z) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, realEmbed_mul, ih, pow_succ]

lemma norm_typeIIFundUnitZPow (k : ℤ) : CubicInt.norm (typeIIFundUnitZPow k) = 1 := by
  cases k with
  | ofNat n => simp [typeIIFundUnitZPow, norm_pow, CubicInt.norm_fundUnit]
  | negSucc n => simp [typeIIFundUnitZPow, norm_pow, CubicInt.norm_fundUnitInv]

lemma isUnit_typeIIFundUnitZPow (k : ℤ) : IsUnit (typeIIFundUnitZPow k) := by
  rw [CubicInt.isUnit_iff_norm_abs_eq_one, norm_typeIIFundUnitZPow]
  norm_num

lemma realEmbed_typeIIFundUnitZPow (k : ℤ) :
    realEmbed (typeIIFundUnitZPow k) = (realEmbed CubicInt.fundUnit) ^ k := by
  cases k with
  | ofNat n =>
    simp [typeIIFundUnitZPow, realEmbed_pow]
  | negSucc n =>
    simp only [typeIIFundUnitZPow, realEmbed_pow, zpow_negSucc]
    have hpos : realEmbed CubicInt.fundUnit ≠ 0 := by linarith [realEmbed_fundUnit_gt_three]
    have hinv : realEmbed CubicInt.fundUnitInv = (realEmbed CubicInt.fundUnit)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact realEmbed_fundUnitInv_mul
    rw [hinv, inv_pow]

/-- Fundamental-domain associate normalization: every nonzero z in Z[cbrt 2] has a unit
    associate z' = u * z (with |norm z'| = |norm z|) whose real embedding lies in
    [|N(z)|^(1/3), eps * |N(z)|^(1/3)) and whose three coordinates satisfy
    |a|, |b|, |c| <= 4 * |N(z)|^(1/3). -/
theorem exists_balanced_associate {z : CubicInt} (hz : z ≠ 0) :
    ∃ u : CubicInt, IsUnit u ∧
      let z' := u * z
      |(CubicInt.norm z' : ℝ)| = |(CubicInt.norm z : ℝ)| ∧
      |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) ≤ realEmbed z' ∧
      realEmbed z' < realEmbed CubicInt.fundUnit * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(z'.a : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(z'.b : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(z'.c : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) := by
  have hre_ne : realEmbed z ≠ 0 := realEmbed_ne_zero_of_ne_zero hz
  have hnorm_ne : (CubicInt.norm z : ℝ) ≠ 0 := by
    exact_mod_cast (not_iff_not.mpr (CubicInt.norm_eq_zero_iff z)).mpr hz
  set sgn : CubicInt := if 0 < realEmbed z then 1 else -1
  have hsgn_unit : IsUnit sgn := by
    dsimp [sgn]; split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  have hsgn_pos : 0 < realEmbed (sgn * z) := by
    dsimp [sgn]; split_ifs with h
    · simpa using h
    · rw [neg_mul, one_mul, realEmbed_neg]
      have : realEmbed z < 0 := lt_of_le_of_ne (not_lt.mp h) hre_ne
      linarith
  set Nabs : ℝ := |(CubicInt.norm z : ℝ)|
  have hNabs_pos : 0 < Nabs := abs_pos.mpr hnorm_ne
  set R : ℝ := Nabs ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := by positivity
  set eps : ℝ := realEmbed CubicInt.fundUnit
  have heps_gt1 : 1 < eps := by linarith [realEmbed_fundUnit_gt_three]
  have heps_pos : 0 < eps := by linarith
  have hlog_eps_pos : 0 < Real.log eps := Real.log_pos heps_gt1
  -- Choose k = ceil(log(R / realEmbed(sgn * z)) / log(eps)) so R <= eps^k * realEmbed(sgn * z) < eps * R.
  set t : ℝ := Real.log (R / realEmbed (sgn * z)) / Real.log eps
  set k : ℤ := ⌈t⌉
  have ht_le : t ≤ (k : ℝ) := Int.le_ceil t
  have hk_lt : (k : ℝ) < t + 1 := Int.ceil_lt_add_one t
  set u : CubicInt := typeIIFundUnitZPow k * sgn
  have hu_unit : IsUnit u := (isUnit_typeIIFundUnitZPow k).mul hsgn_unit
  refine ⟨u, hu_unit, ?_⟩
  dsimp only
  set z' : CubicInt := u * z
  have hz'_norm : |(CubicInt.norm z' : ℝ)| = Nabs := by
    have hu_n : |CubicInt.norm u| = 1 := (CubicInt.isUnit_iff_norm_abs_eq_one u).mp hu_unit
    have hu_nR : |(CubicInt.norm u : ℝ)| = 1 := by exact_mod_cast hu_n
    rw [show z' = u * z from rfl, CubicInt.norm_mul, Int.cast_mul, abs_mul, hu_nR, one_mul]
  have hz'_embed : realEmbed z' = eps ^ k * realEmbed (sgn * z) := by
    rw [show z' = typeIIFundUnitZPow k * (sgn * z) by dsimp [z', u]; ring]
    rw [realEmbed_mul, realEmbed_typeIIFundUnitZPow]
  have hlow : R ≤ realEmbed z' := by
    rw [hz'_embed]
    have hlog_le : Real.log (R / realEmbed (sgn * z)) ≤ (k : ℝ) * Real.log eps := by
      have := mul_le_mul_of_nonneg_right ht_le hlog_eps_pos.le
      rwa [div_mul_cancel₀ _ hlog_eps_pos.ne'] at this
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hR_pos hsgn_pos)] at hexp
    have hpow : Real.exp ((k : ℝ) * Real.log eps) = eps ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos heps_pos, Real.rpow_intCast]
    rw [hpow, div_le_iff₀ hsgn_pos] at hexp
    exact hexp
  have hhigh : realEmbed z' < eps * R := by
    rw [hz'_embed]
    have hlog_lt : (k : ℝ) * Real.log eps < Real.log (R / realEmbed (sgn * z)) + Real.log eps := by
      have := mul_lt_mul_of_pos_right hk_lt hlog_eps_pos
      have h1 : (t + 1) * Real.log eps = Real.log (R / realEmbed (sgn * z)) + Real.log eps := by
        dsimp [t]; field_simp [hlog_eps_pos.ne']
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_add, Real.exp_log (div_pos hR_pos hsgn_pos), Real.exp_log heps_pos] at hexp
    have hpow : Real.exp ((k : ℝ) * Real.log eps) = eps ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos heps_pos, Real.rpow_intCast]
    rw [hpow] at hexp
    have hmul := mul_lt_mul_of_pos_right hexp hsgn_pos
    have hrhs : R / realEmbed (sgn * z) * eps * realEmbed (sgn * z) = eps * R := by
      field_simp [hsgn_pos.ne']
    linarith
  have hz'_pos : 0 < realEmbed z' := lt_of_lt_of_le hR_pos hlow
  -- Bound complexNormForm z' = |norm z'| / realEmbed z' <= Nabs / R = R^2.
  have hQ_le : complexNormForm z' ≤ R ^ 2 := by
    have hprod : realEmbed z' * complexNormForm z' = (CubicInt.norm z' : ℝ) :=
      (norm_eq_realEmbed_mul_complexNormForm z').symm
    have habs : realEmbed z' * complexNormForm z' = Nabs := by
      have hnn : 0 ≤ realEmbed z' * complexNormForm z' :=
        mul_nonneg hz'_pos.le (complexNormForm_nonneg z')
      rw [← abs_of_nonneg hnn, hprod, hz'_norm]
    have hR3 : R ^ 3 = Nabs := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNabs_pos.le]
      norm_num
    have hmul : R * complexNormForm z' ≤ R * R ^ 2 := by
      calc R * complexNormForm z'
          ≤ realEmbed z' * complexNormForm z' :=
            mul_le_mul_of_nonneg_right hlow (complexNormForm_nonneg z')
        _ = Nabs := habs
        _ = R * R ^ 2 := by rw [← hR3]; ring
    exact le_of_mul_le_mul_left hmul hR_pos
  have hsqrt_le : Real.sqrt (2 * complexNormForm z') ≤ 2 * R := by
    have h2Q : 2 * complexNormForm z' ≤ (2 * R) ^ 2 := by nlinarith [hQ_le, hR_pos]
    calc Real.sqrt (2 * complexNormForm z')
        ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt h2Q
      _ = 2 * R := Real.sqrt_sq (by positivity)
  have hbound : (|realEmbed z'| + 2 * Real.sqrt (2 * complexNormForm z')) / 3 ≤ 4 * R := by
    rw [abs_of_pos hz'_pos]
    have heps7 : eps < 7 := realEmbed_fundUnit_lt_seven
    have hre7 : realEmbed z' < 7 * R := by nlinarith [hhigh, hR_pos]
    linarith
  obtain ⟨ha, hb, hc⟩ := abs_coords_le_of_embed_and_quad z'
  exact ⟨hz'_norm, hlow, hhigh, le_trans ha hbound, le_trans hb hbound, le_trans hc hbound⟩

/-! ## Section 2: 3D Orthogonality, Primitive Cross Product & Box Lattice Counting -/

/-- Reversed coordinate vector (z.c, z.b, z.a) so (beta * gamma).c = t2Dot3 beta (revVec gamma). -/
def revVec (z : CubicInt) : ℤ × ℤ × ℤ := (z.c, z.b, z.a)

/-- Standard 3D integer dot product. -/
def t2Dot3 (u v : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Coordinate vector of a CubicInt. -/
def toVec3 (z : CubicInt) : ℤ × ℤ × ℤ := (z.a, z.b, z.c)

lemma mul_c_eq_dot3 (β γ : CubicInt) : (β * γ).c = t2Dot3 (toVec3 β) (revVec γ) := by
  simp [CubicInt.mul_c, t2Dot3, toVec3, revVec]

lemma revVec_ne_zero_iff (z : CubicInt) : revVec z ≠ (0, 0, 0) ↔ z ≠ 0 := by
  constructor
  · intro h hz; apply h; subst hz; rfl
  · intro h hz
    apply h
    have h1 : z.c = 0 := congrArg Prod.fst hz
    have h2 : z.b = 0 := congrArg (fun p => p.2.1) hz
    have h3 : z.a = 0 := congrArg (fun p => p.2.2) hz
    exact CubicInt.ext h3 h2 h1

/-- Standard 3D integer cross product. -/
def t2Cross3 (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

lemma t2Dot3_t2Cross3_left (u v : ℤ × ℤ × ℤ) : t2Dot3 (t2Cross3 u v) u = 0 := by
  simp [t2Dot3, t2Cross3]; ring

lemma t2Dot3_t2Cross3_right (u v : ℤ × ℤ × ℤ) : t2Dot3 (t2Cross3 u v) v = 0 := by
  simp [t2Dot3, t2Cross3]; ring

/-- Vector triple product identity: (u x v) x beta = (u . beta) v - (v . beta) u. -/
lemma cross3_orthog_zero {u v β : ℤ × ℤ × ℤ}
    (hu : t2Dot3 β u = 0) (hv : t2Dot3 β v = 0) :
    let w := t2Cross3 u v
    w.1 * β.2.1 = w.2.1 * β.1 ∧
    w.1 * β.2.2 = w.2.2 * β.1 ∧
    w.2.1 * β.2.2 = w.2.2 * β.2.1 := by
  simp only [t2Dot3, t2Cross3] at hu hv ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination v.2.2 * hu - u.2.2 * hv
  · linear_combination -v.2.1 * hu + u.2.1 * hv
  · linear_combination v.1 * hu - u.1 * hv

/-- Greatest common divisor of the three coordinates of an integer 3-vector. -/
def t2Gcd3 (w : ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd w.1.natAbs (Nat.gcd w.2.1.natAbs w.2.2.natAbs)

lemma gcd3_pos_of_ne_zero {w : ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0)) : 0 < t2Gcd3 w := by
  by_contra h
  push Not at h
  have h0 : t2Gcd3 w = 0 := by omega
  unfold t2Gcd3 at h0
  have h1 : w.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
  have h23 : Nat.gcd w.2.1.natAbs w.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
  have h2 : w.2.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).1
  have h3 : w.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).2
  apply hw
  exact Prod.ext (Int.natAbs_eq_zero.mp h1)
    (Prod.ext (Int.natAbs_eq_zero.mp h2) (Int.natAbs_eq_zero.mp h3))

lemma t2Gcd3_dvd_coords (w : ℤ × ℤ × ℤ) :
    ((t2Gcd3 w : ℤ) ∣ w.1) ∧ ((t2Gcd3 w : ℤ) ∣ w.2.1) ∧ ((t2Gcd3 w : ℤ) ∣ w.2.2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  · exact Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  · exact Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

/-- Primitive reduction of a 3D integer vector: w / t2Gcd3(w). -/
def primVec (w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (w.1 / (t2Gcd3 w : ℤ), w.2.1 / (t2Gcd3 w : ℤ), w.2.2 / (t2Gcd3 w : ℤ))

/-- Scalar multiplication on Z^3. -/
def smul3 (t : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t * v.1, t * v.2.1, t * v.2.2)

lemma smul3_primVec (w : ℤ × ℤ × ℤ) : smul3 (t2Gcd3 w : ℤ) (primVec w) = w := by
  obtain ⟨h1, h2, h3⟩ := t2Gcd3_dvd_coords w
  simp only [smul3, primVec]
  exact Prod.ext (Int.mul_ediv_cancel' h1)
    (Prod.ext (Int.mul_ediv_cancel' h2) (Int.mul_ediv_cancel' h3))

/-- Bezout representation for primVec w when w != (0, 0, 0). -/
lemma exists_bezout_primVec {w : ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0)) :
    ∃ c₁ c₂ c₃ : ℤ,
      c₁ * (primVec w).1 + c₂ * (primVec w).2.1 + c₃ * (primVec w).2.2 = 1 := by
  have hg_pos : 0 < t2Gcd3 w := gcd3_pos_of_ne_zero hw
  have hgZ_ne : (t2Gcd3 w : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  -- Express t2Gcd3 w as an integer linear combination of w.1, w.2.1, w.2.2.
  set g23 : ℕ := Nat.gcd w.2.1.natAbs w.2.2.natAbs
  have hbez1 : (t2Gcd3 w : ℤ) =
      (w.1.natAbs : ℤ) * Nat.gcdA w.1.natAbs g23 + (g23 : ℤ) * Nat.gcdB w.1.natAbs g23 :=
    Nat.gcd_eq_gcd_ab w.1.natAbs g23
  have hbez2 : (g23 : ℤ) =
      (w.2.1.natAbs : ℤ) * Nat.gcdA w.2.1.natAbs w.2.2.natAbs +
      (w.2.2.natAbs : ℤ) * Nat.gcdB w.2.1.natAbs w.2.2.natAbs :=
    Nat.gcd_eq_gcd_ab w.2.1.natAbs w.2.2.natAbs
  have hsgn : ∀ x : ℤ, ∃ s : ℤ, s * x = (x.natAbs : ℤ) := fun x => by
    rcases Int.natAbs_eq x with h | h
    · exact ⟨1, by linarith⟩
    · exact ⟨-1, by linarith⟩
  obtain ⟨s₁, hs₁⟩ := hsgn w.1
  obtain ⟨s₂, hs₂⟩ := hsgn w.2.1
  obtain ⟨s₃, hs₃⟩ := hsgn w.2.2
  let c₁ : ℤ := s₁ * Nat.gcdA w.1.natAbs g23
  let c₂ : ℤ := s₂ * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23
  let c₃ : ℤ := s₃ * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23
  have hcomb : c₁ * w.1 + c₂ * w.2.1 + c₃ * w.2.2 = (t2Gcd3 w : ℤ) := by
    dsimp [c₁, c₂, c₃]
    have h1 : s₁ * Nat.gcdA w.1.natAbs g23 * w.1 = (w.1.natAbs : ℤ) * Nat.gcdA w.1.natAbs g23 := by
      calc s₁ * Nat.gcdA w.1.natAbs g23 * w.1 = (s₁ * w.1) * Nat.gcdA w.1.natAbs g23 := by ring
        _ = (w.1.natAbs : ℤ) * Nat.gcdA w.1.natAbs g23 := by rw [hs₁]
    have h2 : s₂ * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 * w.2.1 =
        (w.2.1.natAbs : ℤ) * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by
      calc s₂ * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 * w.2.1
          = (s₂ * w.2.1) * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by ring
        _ = (w.2.1.natAbs : ℤ) * Nat.gcdA w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by
          rw [hs₂]
    have h3 : s₃ * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 * w.2.2 =
        (w.2.2.natAbs : ℤ) * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by
      calc s₃ * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 * w.2.2
          = (s₃ * w.2.2) * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by ring
        _ = (w.2.2.natAbs : ℤ) * Nat.gcdB w.2.1.natAbs w.2.2.natAbs * Nat.gcdB w.1.natAbs g23 := by
          rw [hs₃]
    rw [h1, h2, h3, hbez1, hbez2]
    ring
  refine ⟨c₁, c₂, c₃, ?_⟩
  have hsmul := smul3_primVec w
  have hw1 : (t2Gcd3 w : ℤ) * (primVec w).1 = w.1 := congrArg Prod.fst hsmul
  have hw2 : (t2Gcd3 w : ℤ) * (primVec w).2.1 = w.2.1 := congrArg (fun p => p.2.1) hsmul
  have hw3 : (t2Gcd3 w : ℤ) * (primVec w).2.2 = w.2.2 := congrArg (fun p => p.2.2) hsmul
  have hmul : (t2Gcd3 w : ℤ) * (c₁ * (primVec w).1 + c₂ * (primVec w).2.1 + c₃ * (primVec w).2.2) =
      (t2Gcd3 w : ℤ) * 1 := by
    calc (t2Gcd3 w : ℤ) * (c₁ * (primVec w).1 + c₂ * (primVec w).2.1 + c₃ * (primVec w).2.2)
        = c₁ * ((t2Gcd3 w : ℤ) * (primVec w).1) +
          c₂ * ((t2Gcd3 w : ℤ) * (primVec w).2.1) +
          c₃ * ((t2Gcd3 w : ℤ) * (primVec w).2.2) := by ring
      _ = c₁ * w.1 + c₂ * w.2.1 + c₃ * w.2.2 := by rw [hw1, hw2, hw3]
      _ = (t2Gcd3 w : ℤ) * 1 := by rw [hcomb, mul_one]
  exact mul_left_cancel₀ hgZ_ne hmul

/-- Key 3D orthogonality theorem: if t2Cross3 u v != 0 and beta is orthogonal to both u and v,
    then beta is an integer multiple of primVec (t2Cross3 u v). -/
theorem exists_int_mul_primVec_of_dot3_zero {u v β : ℤ × ℤ × ℤ}
    (hcross : t2Cross3 u v ≠ (0, 0, 0))
    (hu : t2Dot3 β u = 0) (hv : t2Dot3 β v = 0) :
    ∃ t : ℤ, β = smul3 t (primVec (t2Cross3 u v)) := by
  set w := t2Cross3 u v
  set p := primVec w
  have hg_pos : 0 < t2Gcd3 w := gcd3_pos_of_ne_zero hcross
  have hgZ_ne : (t2Gcd3 w : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  obtain ⟨h12, h13, h23⟩ := cross3_orthog_zero hu hv
  have hsmul := smul3_primVec w
  have hw1 : (t2Gcd3 w : ℤ) * p.1 = w.1 := congrArg Prod.fst hsmul
  have hw2 : (t2Gcd3 w : ℤ) * p.2.1 = w.2.1 := congrArg (fun q => q.2.1) hsmul
  have hw3 : (t2Gcd3 w : ℤ) * p.2.2 = w.2.2 := congrArg (fun q => q.2.2) hsmul
  have hp12 : p.1 * β.2.1 = p.2.1 * β.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 w : ℤ) * (p.1 * β.2.1) = ((t2Gcd3 w : ℤ) * p.1) * β.2.1 := by ring
      _ = w.1 * β.2.1 := by rw [hw1]
      _ = w.2.1 * β.1 := h12
      _ = ((t2Gcd3 w : ℤ) * p.2.1) * β.1 := by rw [hw2]
      _ = (t2Gcd3 w : ℤ) * (p.2.1 * β.1) := by ring
  have hp13 : p.1 * β.2.2 = p.2.2 * β.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 w : ℤ) * (p.1 * β.2.2) = ((t2Gcd3 w : ℤ) * p.1) * β.2.2 := by ring
      _ = w.1 * β.2.2 := by rw [hw1]
      _ = w.2.2 * β.1 := h13
      _ = ((t2Gcd3 w : ℤ) * p.2.2) * β.1 := by rw [hw3]
      _ = (t2Gcd3 w : ℤ) * (p.2.2 * β.1) := by ring
  have hp23 : p.2.1 * β.2.2 = p.2.2 * β.2.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 w : ℤ) * (p.2.1 * β.2.2) = ((t2Gcd3 w : ℤ) * p.2.1) * β.2.2 := by ring
      _ = w.2.1 * β.2.2 := by rw [hw2]
      _ = w.2.2 * β.2.1 := h23
      _ = ((t2Gcd3 w : ℤ) * p.2.2) * β.2.1 := by rw [hw3]
      _ = (t2Gcd3 w : ℤ) * (p.2.2 * β.2.1) := by ring
  obtain ⟨c₁, c₂, c₃, hbez⟩ := exists_bezout_primVec hcross
  refine ⟨c₁ * β.1 + c₂ * β.2.1 + c₃ * β.2.2, ?_⟩
  simp only [smul3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination -β.1 * hbez - c₂ * hp12 - c₃ * hp13
  · linear_combination -β.2.1 * hbez + c₁ * hp12 - c₃ * hp23
  · linear_combination -β.2.2 * hbez + c₁ * hp13 + c₂ * hp23

/-- l_infinity norm on Z^3. -/
def infNorm3 (w : ℤ × ℤ × ℤ) : ℕ :=
  max w.1.natAbs (max w.2.1.natAbs w.2.2.natAbs)

lemma infNorm3_pos_of_ne_zero {w : ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0)) : 0 < infNorm3 w := by
  by_contra h
  push Not at h
  have h0 : infNorm3 w = 0 := by omega
  unfold infNorm3 at h0
  have h1 : w.1.natAbs = 0 := by omega
  have h2 : w.2.1.natAbs = 0 := by omega
  have h3 : w.2.2.natAbs = 0 := by omega
  apply hw
  exact Prod.ext (Int.natAbs_eq_zero.mp h1)
    (Prod.ext (Int.natAbs_eq_zero.mp h2) (Int.natAbs_eq_zero.mp h3))

lemma primVec_ne_zero {w : ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0)) : primVec w ≠ (0, 0, 0) := by
  intro hp0
  apply hw
  have h := smul3_primVec w
  rw [hp0] at h
  simp [smul3] at h
  exact h.symm

/-- The 3D integer cube [-B, B]^3. -/
def box3 (B : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  I ×ˢ (I ×ˢ I)

lemma mem_box3_iff {B : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ box3 B ↔ v.1.natAbs ≤ B ∧ v.2.1.natAbs ≤ B ∧ v.2.2.natAbs ≤ B := by
  simp only [box3, Finset.mem_product, Finset.mem_Icc]
  have haux : ∀ x : ℤ, (-(B : ℤ) ≤ x ∧ x ≤ (B : ℤ)) ↔ x.natAbs ≤ B := fun x => by omega
  rw [haux v.1, haux v.2.1, haux v.2.2]

/-- 1D line count inside [-B, B]^3: the common orthogonal set of two non-collinear vectors u, v
    has cardinality at most 2 * floor(B / ||primVec(u x v)||_inf) + 1. -/
theorem card_orthog_two_box3_le (B : ℕ) {u v : ℤ × ℤ × ℤ} (hcross : t2Cross3 u v ≠ (0, 0, 0)) :
    ((box3 B).filter (fun β => t2Dot3 β u = 0 ∧ t2Dot3 β v = 0)).card ≤
      2 * (B / infNorm3 (primVec (t2Cross3 u v))) + 1 := by
  set p := primVec (t2Cross3 u v)
  have hp_ne : p ≠ (0, 0, 0) := primVec_ne_zero hcross
  have hp_pos : 0 < infNorm3 p := infNorm3_pos_of_ne_zero hp_ne
  set K : ℕ := B / infNorm3 p
  let T : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsub : (box3 B).filter (fun β => t2Dot3 β u = 0 ∧ t2Dot3 β v = 0) ⊆
      T.image (fun t => smul3 t p) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    obtain ⟨t, rfl⟩ := exists_int_mul_primVec_of_dot3_zero hcross hβ.2.1 hβ.2.2
    rw [Finset.mem_image]
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_Icc]
    have hbox := mem_box3_iff.mp hβ.1
    simp only [smul3, Int.natAbs_mul] at hbox
    have hmul_le : t.natAbs * infNorm3 p ≤ B := by
      unfold infNorm3
      rcases le_total p.2.1.natAbs p.2.2.natAbs with h23 | h23
      · rw [max_eq_right h23]
        rcases le_total p.1.natAbs p.2.2.natAbs with h13 | h13
        · rw [max_eq_right h13]; exact hbox.2.2
        · rw [max_eq_left h13]; exact hbox.1
      · rw [max_eq_left h23]
        rcases le_total p.1.natAbs p.2.1.natAbs with h12 | h12
        · rw [max_eq_right h12]; exact hbox.2.1
        · rw [max_eq_left h12]; exact hbox.1
    have ht_le : t.natAbs ≤ K := (Nat.le_div_iff_mul_le hp_pos).mpr hmul_le
    omega
  calc ((box3 B).filter (fun β => t2Dot3 β u = 0 ∧ t2Dot3 β v = 0)).card
      ≤ (T.image (fun t => smul3 t p)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = 2 * K + 1 := by dsimp [T]; rw [Int.card_Icc]; omega

/-- 2D plane count inside [-B, B]^3: the orthogonal plane of any nonzero vector u
    has cardinality at most (2 * B + 1)^2. -/
theorem card_orthog_one_box3_le (B : ℕ) {u : ℤ × ℤ × ℤ} (hu : u ≠ (0, 0, 0)) :
    ((box3 B).filter (fun β => t2Dot3 β u = 0)).card ≤ (2 * B + 1) ^ 2 := by
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_card : I.card = 2 * B + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hcoord : u.1 ≠ 0 ∨ u.2.1 ≠ 0 ∨ u.2.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2))
  rcases hcoord with hu1 | hu2 | hu3
  · -- Projection (b1, b2, b3) |-> (b2, b3) is injective on the plane.
    have hinj : Set.InjOn (fun β : ℤ × ℤ × ℤ => (β.2.1, β.2.2))
        (((box3 B).filter (fun β => t2Dot3 β u = 0)) : Set (ℤ × ℤ × ℤ)) := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only [t2Dot3] at hx hy
      rcases Prod.mk.inj heq with ⟨h2, h3⟩
      have h1 : (x.1 - y.1) * u.1 = 0 := by rw [h2, h3] at hx; linear_combination hx.2 - hy.2
      have hx1 : x.1 = y.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hu1)
      exact Prod.ext hx1 (Prod.ext h2 h3)
    have himg : ((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.2.1, β.2.2)) ⊆
        I ×ˢ I := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨β, hβ, rfl⟩
      have hbox := (Finset.mem_filter.mp hβ).1
      simp only [box3, Finset.mem_product] at hbox
      exact Finset.mem_product.mpr hbox.2
    calc ((box3 B).filter (fun β => t2Dot3 β u = 0)).card
        = (((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.2.1, β.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I ×ˢ I).card := Finset.card_le_card himg
      _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]
  · -- Projection (b1, b2, b3) |-> (b1, b3) is injective on the plane.
    have hinj : Set.InjOn (fun β : ℤ × ℤ × ℤ => (β.1, β.2.2))
        (((box3 B).filter (fun β => t2Dot3 β u = 0)) : Set (ℤ × ℤ × ℤ)) := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only [t2Dot3] at hx hy
      rcases Prod.mk.inj heq with ⟨h1, h3⟩
      have h2 : (x.2.1 - y.2.1) * u.2.1 = 0 := by rw [h1, h3] at hx; linear_combination hx.2 - hy.2
      have hx2 : x.2.1 = y.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hu2)
      exact Prod.ext h1 (Prod.ext hx2 h3)
    have himg : ((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.1, β.2.2)) ⊆
        I ×ˢ I := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨β, hβ, rfl⟩
      have hbox := (Finset.mem_filter.mp hβ).1
      simp only [box3, Finset.mem_product] at hbox
      exact Finset.mem_product.mpr ⟨hbox.1, hbox.2.2⟩
    calc ((box3 B).filter (fun β => t2Dot3 β u = 0)).card
        = (((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.1, β.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I ×ˢ I).card := Finset.card_le_card himg
      _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]
  · -- Projection (b1, b2, b3) |-> (b1, b2) is injective on the plane.
    have hinj : Set.InjOn (fun β : ℤ × ℤ × ℤ => (β.1, β.2.1))
        (((box3 B).filter (fun β => t2Dot3 β u = 0)) : Set (ℤ × ℤ × ℤ)) := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only [t2Dot3] at hx hy
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have h3 : (x.2.2 - y.2.2) * u.2.2 = 0 := by rw [h1, h2] at hx; linear_combination hx.2 - hy.2
      have hx3 : x.2.2 = y.2.2 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hu3)
      exact Prod.ext h1 (Prod.ext h2 hx3)
    have himg : ((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.1, β.2.1)) ⊆
        I ×ˢ I := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨β, hβ, rfl⟩
      have hbox := (Finset.mem_filter.mp hβ).1
      simp only [box3, Finset.mem_product] at hbox
      exact Finset.mem_product.mpr ⟨hbox.1, hbox.2.1⟩
    calc ((box3 B).filter (fun β => t2Dot3 β u = 0)).card
        = (((box3 B).filter (fun β => t2Dot3 β u = 0)).image (fun β => (β.1, β.2.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I ×ˢ I).card := Finset.card_le_card himg
      _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]

/-! ## Section 3: Cauchy-Schwarz Type II Bilinear Dispersion Inequality -/

/-- Type II bilinear sum over CubicInt with the binary condition (beta * gamma).c = 0. -/
def typeIISum (Bset Gset : Finset CubicInt) (a b : CubicInt → ℝ) : ℝ :=
  ∑ β ∈ Bset, a β * ∑ γ ∈ Gset.filter (fun γ => (β * γ).c = 0), b γ

/-- Number of beta in Bset simultaneously satisfying (beta * gamma_1).c = 0 and (beta * gamma_2).c = 0. -/
def coOrthogCount (Bset : Finset CubicInt) (γ₁ γ₂ : CubicInt) : ℕ :=
  (Bset.filter (fun β => (β * γ₁).c = 0 ∧ (β * γ₂).c = 0)).card

/-- Cauchy-Schwarz bilinear dispersion inequality for Type II sums over Z[cbrt 2]. -/
theorem typeIISum_sq_le_dispersion (Bset Gset : Finset CubicInt) (a b : CubicInt → ℝ) :
    (typeIISum Bset Gset a b) ^ 2 ≤
      (∑ β ∈ Bset, (a β) ^ 2) *
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, |b γ₁| * |b γ₂| * (coOrthogCount Bset γ₁ γ₂ : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Bset a
    (fun β => ∑ γ ∈ Gset.filter (fun γ => (β * γ).c = 0), b γ)
  have hinner :
      (∑ β ∈ Bset, (∑ γ ∈ Gset.filter (fun γ => (β * γ).c = 0), b γ) ^ 2) ≤
      ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, |b γ₁| * |b γ₂| * (coOrthogCount Bset γ₁ γ₂ : ℝ) := by
    have hstep1 :
        (∑ β ∈ Bset, (∑ γ ∈ Gset.filter (fun γ => (β * γ).c = 0), b γ) ^ 2) =
        ∑ β ∈ Bset, ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if (β * γ₁).c = 0 ∧ (β * γ₂).c = 0 then b γ₁ * b γ₂ else 0 := by
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [sq, Finset.sum_mul]
      have hrewrite1 :
          (∑ γ₁ ∈ Gset.filter (fun γ => (β * γ).c = 0),
            b γ₁ * ∑ γ₂ ∈ Gset.filter (fun γ => (β * γ).c = 0), b γ₂) =
          ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
            if (β * γ₁).c = 0 ∧ (β * γ₂).c = 0 then b γ₁ * b γ₂ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun γ₁ _ => ?_)
        by_cases h1 : (β * γ₁).c = 0
        · simp only [h1, ↓reduceIte, true_and]
          rw [Finset.mul_sum, Finset.sum_filter]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      exact hrewrite1
    rw [hstep1, Finset.sum_comm]
    calc ∑ γ₁ ∈ Gset, ∑ β ∈ Bset, ∑ γ₂ ∈ Gset,
            (if (β * γ₁).c = 0 ∧ (β * γ₂).c = 0 then b γ₁ * b γ₂ else 0)
        = ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, ∑ β ∈ Bset,
            (if (β * γ₁).c = 0 ∧ (β * γ₂).c = 0 then b γ₁ * b γ₂ else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, |b γ₁| * |b γ₂| * (coOrthogCount Bset γ₁ γ₂ : ℝ) := by
          refine Finset.sum_le_sum (fun γ₁ _ => Finset.sum_le_sum (fun γ₂ _ => ?_))
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have habs : b γ₁ * b γ₂ ≤ |b γ₁| * |b γ₂| := by
            rw [← abs_mul]
            exact le_abs_self _
          have hnn : (0 : ℝ) ≤ (coOrthogCount Bset γ₁ γ₂ : ℝ) := Nat.cast_nonneg _
          unfold coOrthogCount
          nlinarith
  exact le_trans hcs (mul_le_mul_of_nonneg_left hinner (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Box-geometry upper bound for coOrthogCount on any bounded Bset subset of box3 B:
    non-collinear pairs (gamma_1, gamma_2) satisfy the 1D primitive cross-product line bound. -/
lemma coOrthogCount_le_of_noncollinear {B : ℕ} {Bset : Finset CubicInt}
    (hB : ∀ β ∈ Bset, toVec3 β ∈ box3 B)
    {γ₁ γ₂ : CubicInt} (hcross : t2Cross3 (revVec γ₁) (revVec γ₂) ≠ (0, 0, 0)) :
    coOrthogCount Bset γ₁ γ₂ ≤
      2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) + 1 := by
  have hinj : Function.Injective toVec3 := by
    intro x y h
    exact CubicInt.ext (congrArg Prod.fst h)
      (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h)
  have himg : (Bset.filter (fun β => (β * γ₁).c = 0 ∧ (β * γ₂).c = 0)).image toVec3 ⊆
      (box3 B).filter (fun v => t2Dot3 v (revVec γ₁) = 0 ∧ t2Dot3 v (revVec γ₂) = 0) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨β, hβ, rfl⟩
    rw [Finset.mem_filter] at hβ ⊢
    exact ⟨hB β hβ.1, by rw [← mul_c_eq_dot3]; exact hβ.2.1, by rw [← mul_c_eq_dot3]; exact hβ.2.2⟩
  calc coOrthogCount Bset γ₁ γ₂
      = ((Bset.filter (fun β => (β * γ₁).c = 0 ∧ (β * γ₂).c = 0)).image toVec3).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((box3 B).filter (fun v => t2Dot3 v (revVec γ₁) = 0 ∧ t2Dot3 v (revVec γ₂) = 0)).card :=
        Finset.card_le_card himg
    _ ≤ 2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) + 1 :=
        card_orthog_two_box3_le B hcross

/-- Box-geometry upper bound for coOrthogCount on any bounded Bset subset of box3 B
    for collinear / diagonal pairs with gamma_1 != 0. -/
lemma coOrthogCount_le_of_ne_zero {B : ℕ} {Bset : Finset CubicInt}
    (hB : ∀ β ∈ Bset, toVec3 β ∈ box3 B)
    {γ₁ γ₂ : CubicInt} (hγ₁ : γ₁ ≠ 0) :
    coOrthogCount Bset γ₁ γ₂ ≤ (2 * B + 1) ^ 2 := by
  have hinj : Function.Injective toVec3 := by
    intro x y h
    exact CubicInt.ext (congrArg Prod.fst h)
      (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h)
  have himg : (Bset.filter (fun β => (β * γ₁).c = 0 ∧ (β * γ₂).c = 0)).image toVec3 ⊆
      (box3 B).filter (fun v => t2Dot3 v (revVec γ₁) = 0) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨β, hβ, rfl⟩
    rw [Finset.mem_filter] at hβ ⊢
    exact ⟨hB β hβ.1, by rw [← mul_c_eq_dot3]; exact hβ.2.1⟩
  calc coOrthogCount Bset γ₁ γ₂
      = ((Bset.filter (fun β => (β * γ₁).c = 0 ∧ (β * γ₂).c = 0)).image toVec3).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((box3 B).filter (fun v => t2Dot3 v (revVec γ₁) = 0)).card := Finset.card_le_card himg
    _ ≤ (2 * B + 1) ^ 2 := card_orthog_one_box3_le B ((revVec_ne_zero_iff γ₁).mpr hγ₁)

/-- Combined Type II geometric dispersion split into collinear (2D plane) and
    non-collinear (1D primitive cross-product line) contributions. -/
theorem typeIISum_sq_le_box3_split {B : ℕ} {Bset Gset : Finset CubicInt}
    (hB : ∀ β ∈ Bset, toVec3 β ∈ box3 B)
    (hG : ∀ γ ∈ Gset, γ ≠ 0)
    (a b : CubicInt → ℝ) :
    (typeIISum Bset Gset a b) ^ 2 ≤
      (∑ β ∈ Bset, (a β) ^ 2) *
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        |b γ₁| * |b γ₂| *
          if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then
            ((2 * B + 1 : ℕ) : ℝ) ^ 2
          else
            (2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) + 1 : ℕ)) := by
  refine le_trans (typeIISum_sq_le_dispersion Bset Gset a b) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum (fun γ₁ hγ₁ => Finset.sum_le_sum (fun γ₂ _ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with hcross
  · exact_mod_cast coOrthogCount_le_of_ne_zero hB (hG γ₁ hγ₁)
  · exact_mod_cast coOrthogCount_le_of_noncollinear hB hcross

end HeathBrown2001
