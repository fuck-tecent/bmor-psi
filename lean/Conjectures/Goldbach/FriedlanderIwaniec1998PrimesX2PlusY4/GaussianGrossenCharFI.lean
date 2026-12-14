import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters

/-!
# Gaussian Hecke Grössencharacters and Partial Sum Cancellation (FI 1998 Stack B)

Defines Gaussian Hecke Grössencharacters `χ(z) * (z / |z|)^m` (in particular the primary-quadrant
angular harmonics `χ(z) * (z / |z|)^{4k}` for even characters `χ mod d`), proves their
multiplicativity, unit-invariance, and proves the uniform truncated sum bound

`‖∑_{z ∈ gPrimaryBall X} χ(z) * (z / |z|)^m‖ ≤ 100 * (|m| + 1) * √(gnorm d * X)`

for all `d ≠ 0`, compatible characters `(χ, m)` with `m ≠ 0` (including `χ = 1` and imprimitive
`χ`), and all `X : ℕ`, via exact rotational vanishing of the disk integral and unit-square
tiling on `gShiftBall`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

open Finset Filter Topology MeasureTheory GaussianChen
open scoped BigOperators Classical

/-! ### Part 1: Unit direction, angular harmonics, and Hecke Grössencharacters -/

/-- The complex angular harmonic `(w / ‖w‖)^m` on `ℂ` (extended by `0` at `0`). -/
def gComplexAngCharM (m : ℤ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (w / (‖w‖ : ℂ)) ^ m

/-- Unit complex direction `z / |z|` for a Gaussian integer `z` (and `0` at `z = 0`). -/
def gUnitDir (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else (z : ℂ) / (‖(z : ℂ)‖ : ℂ)

/-- General angular character `(z / |z|)^m` on `GaussianInt`. -/
def gAngCharM (m : ℤ) (z : GaussianInt) : ℂ :=
  gComplexAngCharM m (z : ℂ)

/-- Primary-quadrant angular harmonic `ξ_{4k}(z) = (z / |z|)^{4k}` on `GaussianInt`. -/
def gAngChar (k : ℤ) (z : GaussianInt) : ℂ :=
  gAngCharM (4 * k) z

/-- Compatibility condition `χ(i) * i^m = 1` making `χ(z) * (z / |z|)^m` unit-invariant
(well-defined on ideals of `ℤ[i]`). When `m = 4k`, this is equivalent to `IsEvenChar χ`. -/
def IsCompatibleGrossenChar {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) : Prop :=
  gCharEval χ gi * Complex.I ^ m = 1

/-- General Gaussian Hecke Grössencharacter `χ(z) * (z / |z|)^m`. -/
def gGrossenCharM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (z : GaussianInt) : ℂ :=
  gCharEval χ z * gAngCharM m z

/-- Primary Gaussian Hecke Grössencharacter `χ(z) * (z / |z|)^{4k}`. -/
def gGrossenChar {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (z : GaussianInt) : ℂ :=
  gGrossenCharM χ (4 * k) z

lemma gaussianInt_toComplex_eq_zero_iff (z : GaussianInt) : ((z : ℂ) = 0) ↔ z = 0 := by
  constructor
  · intro h
    have hnorm : ‖(z : ℂ)‖ = 0 := by rw [h, norm_zero]
    rw [norm_toComplex_eq_sqrt_gnorm] at hnorm
    have hgn : (gnorm z : ℝ) = 0 := by
      have hsq : Real.sqrt (gnorm z : ℝ) ^ 2 = 0 := by rw [hnorm]; norm_num
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact (gnorm_eq_zero_iff z).1 (by exact_mod_cast hgn)
  · intro h; subst h; simp

lemma gaussianInt_toComplex_gi : ((gi : GaussianInt) : ℂ) = Complex.I := by
  apply Complex.ext <;> simp [gi]

lemma gComplexAngCharM_zero_arg (m : ℤ) : gComplexAngCharM m 0 = 0 := by
  simp [gComplexAngCharM]

lemma gComplexAngCharM_zero_freq {w : ℂ} (hw : w ≠ 0) : gComplexAngCharM 0 w = 1 := by
  simp [gComplexAngCharM, hw]

lemma gComplexAngCharM_mul (m : ℤ) (u v : ℂ) :
    gComplexAngCharM m (u * v) = gComplexAngCharM m u * gComplexAngCharM m v := by
  by_cases hu : u = 0
  · subst hu; simp [gComplexAngCharM]
  · by_cases hv : v = 0
    · subst hv; simp [gComplexAngCharM]
    · have huv : u * v ≠ 0 := mul_ne_zero hu hv
      simp only [gComplexAngCharM, hu, hv, huv, ↓reduceIte, norm_mul, Complex.ofReal_mul]
      rw [mul_div_mul_comm, mul_zpow]

lemma norm_gComplexAngCharM {w : ℂ} (hw : w ≠ 0) (m : ℤ) :
    ‖gComplexAngCharM m w‖ = 1 := by
  simp only [gComplexAngCharM, hw, ↓reduceIte, norm_zpow, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
  rw [div_self (norm_ne_zero_iff.2 hw), one_zpow]

lemma norm_gComplexAngCharM_le_one (m : ℤ) (w : ℂ) : ‖gComplexAngCharM m w‖ ≤ 1 := by
  by_cases hw : w = 0
  · subst hw; simp [gComplexAngCharM]
  · rw [norm_gComplexAngCharM hw]

lemma gComplexAngCharM_add_freq (m₁ m₂ : ℤ) (w : ℂ) :
    gComplexAngCharM (m₁ + m₂) w = gComplexAngCharM m₁ w * gComplexAngCharM m₂ w := by
  by_cases hw : w = 0
  · subst hw; simp [gComplexAngCharM]
  · have hne : w / (‖w‖ : ℂ) ≠ 0 := div_ne_zero hw (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
    simp only [gComplexAngCharM, hw, ↓reduceIte]
    exact zpow_add₀ hne m₁ m₂

lemma gComplexAngCharM_neg_freq (m : ℤ) (w : ℂ) :
    gComplexAngCharM (-m) w = starRingEnd ℂ (gComplexAngCharM m w) := by
  by_cases hw : w = 0
  · subst hw; simp [gComplexAngCharM]
  · simp only [gComplexAngCharM, hw, ↓reduceIte, map_zpow₀, zpow_neg]
    have hunit : (w / (‖w‖ : ℂ)) * starRingEnd ℂ (w / (‖w‖ : ℂ)) = 1 := by
      rw [map_div₀, Complex.conj_ofReal, ← mul_div_mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      have hne : (‖w‖ : ℂ) * (‖w‖ : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
      exact div_self hne
    have hinv : (w / (‖w‖ : ℂ))⁻¹ = starRingEnd ℂ (w / (‖w‖ : ℂ)) :=
      inv_eq_of_mul_eq_one_right hunit
    rw [← inv_zpow, hinv]

lemma gComplexAngCharM_eq_exp_arg {w : ℂ} (hw : w ≠ 0) (m : ℤ) :
    gComplexAngCharM m w = Complex.exp ((m : ℂ) * Complex.I * (Complex.arg w : ℂ)) := by
  simp only [gComplexAngCharM, hw, ↓reduceIte]
  have hpolar : w / (‖w‖ : ℂ) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    exact (div_eq_iff hne).2 (by rw [mul_comm, h])
  rw [hpolar, ← Complex.exp_int_mul]
  congr 1; ring

lemma gUnitDir_eq_div {z : GaussianInt} (hz : z ≠ 0) :
    gUnitDir z = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := by
  simp [gUnitDir, hz]

lemma gAngCharM_eq_zpow {z : GaussianInt} (hz : z ≠ 0) (m : ℤ) :
    gAngCharM m z = (gUnitDir z) ^ m := by
  have hzc : (z : ℂ) ≠ 0 := (gaussianInt_toComplex_eq_zero_iff z).not.2 hz
  simp [gAngCharM, gComplexAngCharM, gUnitDir, hz, hzc]

lemma gAngCharM_zero_arg (m : ℤ) : gAngCharM m 0 = 0 := by
  simp [gAngCharM, gComplexAngCharM]

lemma gAngCharM_zero_freq {z : GaussianInt} (hz : z ≠ 0) : gAngCharM 0 z = 1 :=
  gComplexAngCharM_zero_freq ((gaussianInt_toComplex_eq_zero_iff z).not.2 hz)

lemma gAngCharM_one (m : ℤ) : gAngCharM m 1 = 1 := by
  simp [gAngCharM, gComplexAngCharM]

lemma gAngCharM_gi (m : ℤ) : gAngCharM m gi = Complex.I ^ m := by
  simp [gAngCharM, gComplexAngCharM, gaussianInt_toComplex_gi, Complex.I_ne_zero]

lemma gAngCharM_mul (m : ℤ) (x y : GaussianInt) :
    gAngCharM m (x * y) = gAngCharM m x * gAngCharM m y := by
  simp only [gAngCharM, GaussianInt.toComplex_mul]
  exact gComplexAngCharM_mul m (x : ℂ) (y : ℂ)

lemma gAngCharM_add_freq (m₁ m₂ : ℤ) (z : GaussianInt) :
    gAngCharM (m₁ + m₂) z = gAngCharM m₁ z * gAngCharM m₂ z :=
  gComplexAngCharM_add_freq m₁ m₂ (z : ℂ)

lemma gAngCharM_neg_freq (m : ℤ) (z : GaussianInt) :
    gAngCharM (-m) z = starRingEnd ℂ (gAngCharM m z) :=
  gComplexAngCharM_neg_freq m (z : ℂ)

lemma norm_gAngCharM {z : GaussianInt} (hz : z ≠ 0) (m : ℤ) : ‖gAngCharM m z‖ = 1 :=
  norm_gComplexAngCharM ((gaussianInt_toComplex_eq_zero_iff z).not.2 hz) m

lemma norm_gAngCharM_le_one (m : ℤ) (z : GaussianInt) : ‖gAngCharM m z‖ ≤ 1 :=
  norm_gComplexAngCharM_le_one m (z : ℂ)

lemma gAngChar_unit_mul (k : ℤ) {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    gAngChar k (u * z) = gAngChar k z := by
  unfold gAngChar
  rw [gAngCharM_mul]
  have hu_mem : u ∈ gUnits := (mem_gUnits_iff u).2 hu
  have hI4 : (Complex.I : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show (Complex.I : ℂ) ^ (4 : ℤ) = 1 by norm_num, one_zpow]
  have hneg1 : (-1 : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show (-1 : ℂ) ^ (4 : ℤ) = 1 by norm_num, one_zpow]
  have hnegI : (-Complex.I : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show (-Complex.I : ℂ) ^ (4 : ℤ) = 1 by norm_num, one_zpow]
  have hunit : gAngCharM (4 * k) u = 1 := by
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl | rfl | rfl
    · exact gAngCharM_one _
    · simp [gAngCharM, gComplexAngCharM, hneg1]
    · rw [gAngCharM_gi, hI4]
    · have hne : ((-gi : GaussianInt) : ℂ) = -Complex.I := by
        apply Complex.ext <;> simp [gi]
      simp [gAngCharM, gComplexAngCharM, hne, Complex.I_ne_zero, hnegI]
  rw [hunit, one_mul]

lemma gAngChar_primary (k : ℤ) (z : GaussianInt) : gAngChar k (primary z) = gAngChar k z :=
  gAngChar_unit_mul k (primaryUnit_isUnit z) z

lemma gAngChar_eq_exp_arg {z : GaussianInt} (hz : z ≠ 0) (k : ℤ) :
    gAngChar k z = Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg (z : ℂ) : ℂ)) := by
  unfold gAngChar gAngCharM
  rw [gComplexAngCharM_eq_exp_arg ((gaussianInt_toComplex_eq_zero_iff z).not.2 hz)]
  congr 1; push_cast; ring

/-! ### Compatibility and Grössencharacter properties -/

lemma isCompatibleGrossenChar_mul_four_iff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    IsCompatibleGrossenChar χ (4 * k) ↔ IsEvenChar χ := by
  unfold IsCompatibleGrossenChar IsEvenChar
  have hI4 : (Complex.I : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show (Complex.I : ℂ) ^ (4 : ℤ) = 1 by norm_num, one_zpow]
  rw [hI4, mul_one]

lemma isCompatibleGrossenChar_zero_iff {d : GaussianInt} (χ : GaussianChar d) :
    IsCompatibleGrossenChar χ 0 ↔ IsEvenChar χ := by
  simpa using isCompatibleGrossenChar_mul_four_iff χ 0

lemma isCompatibleGrossenChar_one_zero {d : GaussianInt} :
    IsCompatibleGrossenChar (1 : GaussianChar d) 0 :=
  (isCompatibleGrossenChar_zero_iff _).2 isEvenChar_one

lemma isCompatibleGrossenChar_mul {d : GaussianInt} {χ₁ χ₂ : GaussianChar d} {m₁ m₂ : ℤ}
    (h₁ : IsCompatibleGrossenChar χ₁ m₁) (h₂ : IsCompatibleGrossenChar χ₂ m₂) :
    IsCompatibleGrossenChar (χ₁ * χ₂) (m₁ + m₂) := by
  unfold IsCompatibleGrossenChar gCharEval at h₁ h₂ ⊢
  rw [MulChar.mul_apply, zpow_add₀ Complex.I_ne_zero]
  calc χ₁ (gModMk d gi) * χ₂ (gModMk d gi) * (Complex.I ^ m₁ * Complex.I ^ m₂)
      = (χ₁ (gModMk d gi) * Complex.I ^ m₁) * (χ₂ (gModMk d gi) * Complex.I ^ m₂) := by ring
    _ = 1 * 1 := by rw [h₁, h₂]
    _ = 1 := one_mul 1

lemma isCompatibleGrossenChar_sq {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (h : IsCompatibleGrossenChar χ m) :
    IsCompatibleGrossenChar (χ ^ 2) (2 * m) := by
  rw [sq, two_mul]
  exact isCompatibleGrossenChar_mul h h

lemma gGrossenCharM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenCharM χ m 0 = 0 := by
  simp [gGrossenCharM, gAngCharM_zero_arg]

lemma gGrossenCharM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenCharM χ m 1 = 1 := by
  simp [gGrossenCharM, gCharEval_one, gAngCharM_one]

lemma gGrossenCharM_m_zero {d : GaussianInt} (χ : GaussianChar d) {z : GaussianInt} (hz : z ≠ 0) :
    gGrossenCharM χ 0 z = gCharEval χ z := by
  simp [gGrossenCharM, gAngCharM_zero_freq hz]

lemma gGrossenChar_k_zero {d : GaussianInt} (χ : GaussianChar d) {z : GaussianInt} (hz : z ≠ 0) :
    gGrossenChar χ 0 z = gCharEval χ z := by
  simpa [gGrossenChar] using gGrossenCharM_m_zero χ hz

lemma gGrossenCharM_mul {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (x y : GaussianInt) :
    gGrossenCharM χ m (x * y) = gGrossenCharM χ m x * gGrossenCharM χ m y := by
  unfold gGrossenCharM
  rw [gCharEval_mul, gAngCharM_mul]
  ring

lemma gGrossenChar_mul {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (x y : GaussianInt) :
    gGrossenChar χ k (x * y) = gGrossenChar χ k x * gGrossenChar χ k y :=
  gGrossenCharM_mul χ (4 * k) x y

lemma gGrossenCharM_gi {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) : gGrossenCharM χ m gi = 1 := by
  unfold gGrossenCharM
  rw [gAngCharM_gi]
  exact hc

lemma gGrossenCharM_unit {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) {u : GaussianInt} (hu : IsUnit u) :
    gGrossenCharM χ m u = 1 := by
  have hu_mem : u ∈ gUnits := (mem_gUnits_iff u).2 hu
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl
  · exact gGrossenCharM_one χ m
  · have hneg : (-1 : GaussianInt) = gi * gi := gi_sq.symm
    rw [hneg, gGrossenCharM_mul, gGrossenCharM_gi hc, one_mul]
  · exact gGrossenCharM_gi hc
  · have hneggi : (-gi : GaussianInt) = (-1) * gi := by ring
    have hneg1 : gGrossenCharM χ m (-1) = 1 := by
      have hneg : (-1 : GaussianInt) = gi * gi := gi_sq.symm
      rw [hneg, gGrossenCharM_mul, gGrossenCharM_gi hc, one_mul]
    rw [hneggi, gGrossenCharM_mul, hneg1, gGrossenCharM_gi hc, one_mul]

lemma gGrossenCharM_unit_mul {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    gGrossenCharM χ m (u * z) = gGrossenCharM χ m z := by
  rw [gGrossenCharM_mul, gGrossenCharM_unit hc hu, one_mul]

lemma gGrossenCharM_primary {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (z : GaussianInt) :
    gGrossenCharM χ m (primary z) = gGrossenCharM χ m z :=
  gGrossenCharM_unit_mul hc (primaryUnit_isUnit z) z

lemma gGrossenChar_primary {d : GaussianInt} {χ : GaussianChar d} {k : ℤ}
    (he : IsEvenChar χ) (z : GaussianInt) :
    gGrossenChar χ k (primary z) = gGrossenChar χ k z :=
  gGrossenCharM_primary ((isCompatibleGrossenChar_mul_four_iff χ k).2 he) z

lemma norm_gGrossenCharM_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) (z : GaussianInt) : ‖gGrossenCharM χ m z‖ ≤ 1 := by
  unfold gGrossenCharM
  rw [norm_mul]
  calc ‖gCharEval χ z‖ * ‖gAngCharM m z‖
      ≤ 1 * 1 := mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngCharM_le_one m z)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma norm_gGrossenChar_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (k : ℤ) (z : GaussianInt) : ‖gGrossenChar χ k z‖ ≤ 1 :=
  norm_gGrossenCharM_le_one hd χ (4 * k) z

lemma gGrossenCharM_sq {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (z : GaussianInt) :
    gGrossenCharM χ m z ^ 2 = gGrossenCharM (χ ^ 2) (2 * m) z := by
  unfold gGrossenCharM
  rw [mul_pow, show (2 * m : ℤ) = m + m by ring, gAngCharM_add_freq, sq (gAngCharM m z)]
  congr 1
  unfold gCharEval
  rw [sq, sq, MulChar.mul_apply]

lemma gGrossenCharM_conj {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ)
    (z : GaussianInt) :
    starRingEnd ℂ (gGrossenCharM χ m z) = gGrossenCharM χ⁻¹ (-m) z := by
  unfold gGrossenCharM
  rw [map_mul, ← gAngCharM_neg_freq]
  congr 1
  by_cases hcop : IsCoprime z d
  · have hu : IsUnit (gModMk d z) := isUnit_gModMk_iff.2 hcop
    have hmul : gCharEval χ z * gCharEval χ⁻¹ z = 1 := by
      unfold gCharEval
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
    have hnorm : ‖gCharEval χ z‖ = 1 := by
      unfold gCharEval
      rw [norm_gChar_apply hd χ (gModMk d z), ite_eq_left hu]
    have hconj : gCharEval χ z * starRingEnd ℂ (gCharEval χ z) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hne : gCharEval χ z ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_left_cancel₀ hne (hconj.trans hmul.symm)
  · rw [gCharEval_eq_zero_of_not_isCoprime χ hcop, gCharEval_eq_zero_of_not_isCoprime χ⁻¹ hcop,
      map_zero]

/-- Vanishing of rotation-invariant sums on `gBallPos X` twisted by an incompatible
Grössencharacter `(χ, m)`. -/
lemma sum_gBallPos_eq_zero_of_not_compatible {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hnc : ¬ IsCompatibleGrossenChar χ m) (X : ℕ) (f : GaussianInt → ℂ)
    (hinv : ∀ z, f (gi * z) = f z) :
    ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z = 0 := by
  have hrot : (gCharEval χ gi * Complex.I ^ m) * ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z =
      ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun z => gi * z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_gBallPos] at hz ⊢
      have hgi_ne : gi ≠ 0 := by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this
      exact ⟨mul_ne_zero hgi_ne hz.1, by rw [gnorm_mul, gnorm_gi, one_mul]; exact hz.2⟩
    · intro z1 _ z2 _ heq
      have hgi_ne : gi ≠ 0 := by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this
      exact mul_left_cancel₀ hgi_ne heq
    · intro z hz
      rw [Finset.mem_coe, mem_gBallPos] at hz
      have hnegi : -gi ≠ 0 := by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this
      refine ⟨(-gi) * z, Finset.mem_coe.2 (mem_gBallPos.2 ⟨mul_ne_zero hnegi hz.1, ?_⟩), ?_⟩
      · rw [gnorm_mul, gnorm_neg, gnorm_gi, one_mul]; exact hz.2
      · dsimp only
        rw [← mul_assoc, mul_neg, gi_sq, neg_neg, one_mul]
    · intro z _
      rw [hinv z, gGrossenCharM_mul]
      unfold gGrossenCharM
      rw [gAngCharM_gi]
      ring
  exact eq_zero_of_mul_eq_self_left hnc hrot

/-- For compatible `(χ, m)` and unit-invariant weight `f`, the full-disk sum equals `4` times
the primary-quadrant sum. -/
lemma sum_gBallPos_eq_four_mul_gPrimaryBall {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (X : ℕ) (f : GaussianInt → ℂ)
    (hinv : ∀ u : GaussianInt, IsUnit u → ∀ z : GaussianInt, f (u * z) = f z) :
    ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z =
      4 * ∑ z ∈ gPrimaryBall X, f z * gGrossenCharM χ m z := by
  rw [sum_gBallPos_eq_sum_units_primary]
  have hinner : ∀ u ∈ gUnits,
      ∑ z ∈ gPrimaryBall X, f (u * z) * gGrossenCharM χ m (u * z) =
        ∑ z ∈ gPrimaryBall X, f z * gGrossenCharM χ m z := by
    intro u hu
    have hu' := (mem_gUnits_iff u).1 hu
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hinv u hu' z, gGrossenCharM_unit_mul hc hu' z]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_gUnits, nsmul_eq_mul]
  norm_num

/-! ### Part 2: Disk integral vanishing for `gComplexAngCharM m` (`m ≠ 0`) -/

/-- Rotation of `ℂ` by a unit complex number `ζ` as an `ℝ`-linear isometry equivalence. -/
private def complexRot (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := ζ * w
  invFun w := ζ⁻¹ * w
  left_inv w := by
    have hne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  right_inv w := by
    have hne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' r w := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  norm_map' w := by change ‖ζ * w‖ = ‖w‖; rw [norm_mul, hζ, one_mul]

/-- Exact vanishing of `∫_{w ∈ closedBall 0 R} (w / ‖w‖)^m dw` for every nonzero `m : ℤ`,
proved by rotating the disk by `exp (i π / m)`. -/
lemma integral_closedBall_zero_gComplexAngCharM {m : ℤ} (hm : m ≠ 0) (R : ℝ) :
    ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w = 0 := by
  let θ : ℝ := Real.pi / (m : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_ne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
  have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hζm : ζ ^ m = -1 := by
    dsimp only [ζ, θ]
    rw [← Complex.exp_int_mul]
    have harg : (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      field_simp [hm_c]
    rw [harg, Complex.exp_pi_mul_I]
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := complexRot ζ hζ
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) R = Metric.closedBall (0 : ℂ) R := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖ζ * w‖ ≤ R ↔ ‖w‖ ≤ R
    rw [norm_mul, hζ, one_mul]
  have hrot : ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m (ζ * w) =
      ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w := by
    have h := hmp.setIntegral_preimage_emb hemb (gComplexAngCharM m) (Metric.closedBall (0 : ℂ) R)
    rw [hpre] at h
    exact h
  have hneg : ∀ w : ℂ, gComplexAngCharM m (ζ * w) = -gComplexAngCharM m w := by
    intro w
    rw [gComplexAngCharM_mul]
    have h1 : gComplexAngCharM m ζ = -1 := by
      simp only [gComplexAngCharM, hζ_ne, ↓reduceIte, hζ, Complex.ofReal_one, div_one, hζm]
    rw [h1, neg_one_mul]
  have heq : -(∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w) =
      ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w := by
    rw [← integral_neg]
    calc ∫ w in Metric.closedBall (0 : ℂ) R, -gComplexAngCharM m w
        = ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m (ζ * w) := by
          refine setIntegral_congr_fun measurableSet_closedBall fun w _ => (hneg w).symm
      _ = ∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w := hrot
  have h2 : (2 : ℂ) * (∫ w in Metric.closedBall (0 : ℂ) R, gComplexAngCharM m w) = 0 := by
    linear_combination -heq
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Shifted disk integral vanishing: `∫_{w ∈ closedBall c R} gComplexAngCharM m (w - c) = 0`. -/
lemma integral_closedBall_gComplexAngCharM {m : ℤ} (hm : m ≠ 0) (c : ℂ) (R : ℝ) :
    ∫ w in Metric.closedBall c R, gComplexAngCharM m (w - c) = 0 := by
  have hmp : MeasurePreserving (fun w : ℂ => w + c) volume volume :=
    measurePreserving_add_right volume c
  have hemb : MeasurableEmbedding (fun w : ℂ => w + c) :=
    (Homeomorph.addRight c).toMeasurableEquiv.measurableEmbedding
  have hpre : (fun w : ℂ => w + c) ⁻¹' Metric.closedBall c R = Metric.closedBall (0 : ℂ) R := by
    ext w
    simp [Metric.mem_closedBall, dist_eq_norm]
  have h := hmp.setIntegral_preimage_emb hemb (fun w => gComplexAngCharM m (w - c))
    (Metric.closedBall c R)
  rw [hpre] at h
  rw [← h]
  have hsimp : (fun w : ℂ => gComplexAngCharM m (w + c - c)) = gComplexAngCharM m := by
    ext w; simp
  rw [hsimp]
  exact integral_closedBall_zero_gComplexAngCharM hm R

/-! ### Part 3: Oscillation bound and lattice sum cancellation on `gShiftBall c R` -/

lemma measurable_gComplexAngCharM (m : ℤ) : Measurable (gComplexAngCharM m) := by
  unfold gComplexAngCharM
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hdiv : Measurable (fun w : ℂ => w / (‖w‖ : ℂ)) :=
    measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hdiv.pow_const n
  | negSucc n =>
    have heq : (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ Int.negSucc n) =
        fun w : ℂ => ((w / (‖w‖ : ℂ)) ^ (n + 1))⁻¹ := by
      ext w; simp [zpow_negSucc]
    rw [heq]
    exact (hdiv.pow_const (n + 1)).inv

lemma integrableOn_gComplexAngCharM_sub (m : ℤ) (c : ℂ) {s : Set ℂ}
    (hs : volume s ≠ ⊤) :
    IntegrableOn (fun w : ℂ => gComplexAngCharM m (w - c)) s := by
  have hm : Measurable (fun w : ℂ => gComplexAngCharM m (w - c)) :=
    (measurable_gComplexAngCharM m).comp (measurable_id.sub_const c)
  refine (integrableOn_const (C := (1 : ℝ)) (hs := hs)).mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards with w
  exact norm_gComplexAngCharM_le_one m (w - c)

private lemma norm_pow_sub_pow_le_of_norm_eq_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hsplit]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
      _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by rw [ha, hb, one_pow, one_mul, mul_one]
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma norm_zpow_sub_zpow_le_of_norm_eq_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ |(m : ℝ)| * ‖a - b‖ := by
  have ha_ne : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; norm_num at ha
  have hb_ne : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; norm_num at hb
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact norm_pow_sub_pow_le_of_norm_eq_one ha hb n
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hdiff : (a ^ (n + 1))⁻¹ - (b ^ (n + 1))⁻¹ =
        (b ^ (n + 1) - a ^ (n + 1)) * (a ^ (n + 1))⁻¹ * (b ^ (n + 1))⁻¹ := by
      have ha' : a ^ (n + 1) ≠ 0 := pow_ne_zero _ ha_ne
      have hb' : b ^ (n + 1) ≠ 0 := pow_ne_zero _ hb_ne
      field_simp [ha', hb']
    rw [hdiff, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, ha, hb,
      one_pow, inv_one, mul_one, mul_one, norm_sub_rev]
    have habs : |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rw [habs]
    exact norm_pow_sub_pow_le_of_norm_eq_one ha hb (n + 1)

/-- Oscillation bound for `gComplexAngCharM m`: `‖f(u) - f(v)‖ ≤ 2 |m| ‖u - v‖ / ‖u‖`. -/
lemma norm_gComplexAngCharM_sub_le (m : ℤ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖gComplexAngCharM m u - gComplexAngCharM m v‖ ≤ 2 * |(m : ℝ)| * ‖u - v‖ / ‖u‖ := by
  simp only [gComplexAngCharM, hu, hv, ↓reduceIte]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ha : ‖u / (‖u‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos, div_self hu_pos.ne']
  have hb : ‖v / (‖v‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos, div_self hv_pos.ne']
  have hunit_diff : ‖u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ)‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
    have hsplit : u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ) =
        (u - v) / (‖u‖ : ℂ) + (v / (‖v‖ : ℂ)) * (((‖v‖ - ‖u‖ : ℝ) : ℂ) / (‖u‖ : ℂ)) := by
      have hu_c : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu_pos.ne'
      have hv_c : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv_pos.ne'
      push_cast
      field_simp [hu_c, hv_c]
      ring
    rw [hsplit]
    calc ‖(u - v) / (‖u‖ : ℂ) + (v / (‖v‖ : ℂ)) * (((‖v‖ - ‖u‖ : ℝ) : ℂ) / (‖u‖ : ℂ))‖
        ≤ ‖(u - v) / (‖u‖ : ℂ)‖ + ‖(v / (‖v‖ : ℂ)) * (((‖v‖ - ‖u‖ : ℝ) : ℂ) / (‖u‖ : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖u - v‖ / ‖u‖ + |‖v‖ - ‖u‖| / ‖u‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos,
            norm_mul, hb, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu_pos]
      _ ≤ ‖u - v‖ / ‖u‖ + ‖u - v‖ / ‖u‖ := by
          gcongr
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le u v
      _ = 2 * ‖u - v‖ / ‖u‖ := by ring
  calc ‖(u / (‖u‖ : ℂ)) ^ m - (v / (‖v‖ : ℂ)) ^ m‖
      ≤ (|m| : ℝ) * ‖u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ)‖ :=
        norm_zpow_sub_zpow_le_of_norm_eq_one ha hb m
    _ ≤ (|m| : ℝ) * (2 * ‖u - v‖ / ‖u‖) :=
        mul_le_mul_of_nonneg_left hunit_diff (by positivity)
    _ = 2 * (|m| : ℝ) * ‖u - v‖ / ‖u‖ := by ring

/-- Inverse-norm sum over lattice points in `gShiftBall c R` outside radius `3`. -/
private lemma sum_inv_norm_gShiftBall_far_le (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∑ q ∈ (gShiftBall c R).filter (fun q : GaussianInt => (3 : ℝ) < ‖(q : ℂ) - c‖), (‖(q : ℂ) - c‖)⁻¹ ≤
      55 * (R + 1) := by
  let Sfar : Finset GaussianInt := (gShiftBall c R).filter (fun q : GaussianInt => (3 : ℝ) < ‖(q : ℂ) - c‖)
  let N : ℕ := ⌈R⌉₊
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsub : Sfar ⊆ (Finset.Ico 3 (N + 1)).biUnion (fun j =>
      (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))) := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hqR, hq3⟩
    have hnorm_le : ‖(q : ℂ) - c‖ ≤ R := mem_gShiftBall.1 hqR
    let j : ℕ := ⌈‖(q : ℂ) - c‖⌉₊ - 1
    have hj_gt3 : 3 < ⌈‖(q : ℂ) - c‖⌉₊ := by
      have : (3 : ℝ) < (⌈‖(q : ℂ) - c‖⌉₊ : ℝ) := lt_of_lt_of_le hq3 (Nat.le_ceil _)
      exact_mod_cast this
    have hj_ge3 : 3 ≤ j := by omega
    have hj_leN : j < N + 1 := by
      have hceil_le : ⌈‖(q : ℂ) - c‖⌉₊ ≤ N := Nat.ceil_mono hnorm_le
      omega
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Ico.2 ⟨hj_ge3, hj_leN⟩, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
    · rw [mem_gShiftBall]
      have hjeq : j + 1 = ⌈‖(q : ℂ) - c‖⌉₊ := by omega
      rw [hjeq]
      exact Nat.le_ceil _
    · rw [mem_gShiftBall, not_le]
      have hpos : 0 < ⌈‖(q : ℂ) - c‖⌉₊ := by omega
      have h2 : ⌈‖(q : ℂ) - c‖⌉₊ - 1 < ⌈‖(q : ℂ) - c‖⌉₊ := Nat.sub_lt hpos zero_lt_one
      exact (Nat.lt_ceil).1 h2
  have hshell : ∀ j ∈ Finset.Ico 3 (N + 1),
      ∑ q ∈ (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ)),
        (if (3 : ℝ) < ‖(q : ℂ) - c‖ then (‖(q : ℂ) - c‖)⁻¹ else 0) ≤ 55 := by
    intro j hj
    have hj3 : 3 ≤ j := (Finset.mem_Ico.1 hj).1
    have hjR : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
    have hjpos : (0 : ℝ) < (j : ℝ) := by linarith only [hjR]
    have hcard_le : (((gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))).card : ℝ) ≤
        55 * (j : ℝ) := by
      have hsub_ball : gShiftBall c (j : ℝ) ⊆ gShiftBall c ((j + 1 : ℕ) : ℝ) := by
        intro q hq
        rw [mem_gShiftBall] at hq ⊢
        push_cast
        linarith only [hq]
      have hcard_sdiff : (((gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))).card : ℝ) =
          ((gShiftBall c ((j + 1 : ℕ) : ℝ)).card : ℝ) - ((gShiftBall c (j : ℝ)).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub_ball, Nat.cast_sub (Finset.card_le_card hsub_ball)]
      have hup := (abs_le.1 (shifted_disk_card c (Nat.cast_nonneg (j + 1)))).2
      have hlo := (abs_le.1 (shifted_disk_card c (Nat.cast_nonneg j))).1
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      rw [hcard_sdiff]
      have hup' : ((gShiftBall c ((j + 1 : ℕ) : ℝ)).card : ℝ) - Real.pi * ((j : ℝ) + 1) ^ 2 ≤
          10 * ((j : ℝ) + 1) + 29 := by
        simpa only [hj1] using hup
      have hdiff_sq : Real.pi * ((j : ℝ) + 1) ^ 2 - Real.pi * (j : ℝ) ^ 2 =
          Real.pi * (2 * (j : ℝ) + 1) := by ring
      nlinarith only [hup', hlo, hdiff_sq, hpi_lt, hjR, Real.pi_nonneg]
    calc ∑ q ∈ (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ)),
            (if (3 : ℝ) < ‖(q : ℂ) - c‖ then (‖(q : ℂ) - c‖)⁻¹ else 0)
        ≤ ∑ _q ∈ (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ)), (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hgt : (j : ℝ) < ‖(q : ℂ) - c‖ := by
            have hnot := (Finset.mem_sdiff.1 hq).2
            rw [mem_gShiftBall, not_le] at hnot
            exact hnot
          split_ifs
          · exact inv_anti₀ hjpos hgt.le
          · positivity
      _ = (((gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))).card : ℝ) * (j : ℝ)⁻¹ := by
          simp
      _ ≤ (55 * (j : ℝ)) * (j : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 55 := by field_simp [hjpos.ne']
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 3 (N + 1) : Set ℕ)
      (fun j => (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    have h1a := mem_gShiftBall.1 (Finset.mem_sdiff.1 h1).1
    have h1b := not_le.1 (mt mem_gShiftBall.2 (Finset.mem_sdiff.1 h1).2)
    have h2a := mem_gShiftBall.1 (Finset.mem_sdiff.1 h2).1
    have h2b := not_le.1 (mt mem_gShiftBall.2 (Finset.mem_sdiff.1 h2).2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith only [h1a, h2b, this]
    · have : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith only [h2a, h1b, this]
  calc ∑ q ∈ Sfar, (‖(q : ℂ) - c‖)⁻¹
      = ∑ q ∈ Sfar, (if (3 : ℝ) < ‖(q : ℂ) - c‖ then (‖(q : ℂ) - c‖)⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun q hq => by rw [ite_eq_left (Finset.mem_filter.1 hq).2]
    _ ≤ ∑ q ∈ (Finset.Ico 3 (N + 1)).biUnion (fun j =>
            (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ))),
          (if (3 : ℝ) < ‖(q : ℂ) - c‖ then (‖(q : ℂ) - c‖)⁻¹ else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by
          split_ifs <;> positivity
    _ = ∑ j ∈ Finset.Ico 3 (N + 1),
          ∑ q ∈ (gShiftBall c ((j + 1 : ℕ) : ℝ)) \ (gShiftBall c (j : ℝ)),
            (if (3 : ℝ) < ‖(q : ℂ) - c‖ then (‖(q : ℂ) - c‖)⁻¹ else 0) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ _j ∈ Finset.Ico 3 (N + 1), (55 : ℝ) := Finset.sum_le_sum hshell
    _ = ((Finset.Ico 3 (N + 1)).card : ℝ) * 55 := by simp
    _ ≤ (R + 1) * 55 := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have hcard : (Finset.Ico 3 (N + 1)).card ≤ N := by rw [Nat.card_Ico]; omega
        have hN_le : (N : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
        exact le_trans (by exact_mod_cast hcard) hN_le
    _ = 55 * (R + 1) := by ring

/-- Lattice sum cancellation for `gComplexAngCharM m` (`m ≠ 0`) on any shifted disk `gShiftBall c R`. -/
theorem norm_sum_gShiftBall_gComplexAngCharM_le {m : ℤ} (hm : m ≠ 0) (c : ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖∑ q ∈ gShiftBall c R, gComplexAngCharM m ((q : ℂ) - c)‖ ≤
      200 * (|(m : ℝ)| + 1) * (R + 1) := by
  let S : Finset GaussianInt := gShiftBall c R
  let Snear : Finset GaussianInt := S.filter (fun q : GaussianInt => ‖(q : ℂ) - c‖ ≤ 3)
  let Sfar : Finset GaussianInt := S.filter (fun q : GaussianInt => (3 : ℝ) < ‖(q : ℂ) - c‖)
  have hsplit : ∑ q ∈ S, gComplexAngCharM m ((q : ℂ) - c) =
      (∑ q ∈ Snear, gComplexAngCharM m ((q : ℂ) - c)) +
      (∑ q ∈ Sfar, gComplexAngCharM m ((q : ℂ) - c)) := by
    have := Finset.sum_filter_add_sum_filter_not S (fun q : GaussianInt => ‖(q : ℂ) - c‖ ≤ 3)
      (fun q : GaussianInt => gComplexAngCharM m ((q : ℂ) - c))
    simpa only [Snear, Sfar, not_le] using this.symm
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Bound 1: near points (‖q - c‖ ≤ 3)
  have hnear : ‖∑ q ∈ Snear, gComplexAngCharM m ((q : ℂ) - c)‖ ≤ 88 := by
    have hsub3 : Snear ⊆ gShiftBall c 3 := fun q hq =>
      mem_gShiftBall.2 (Finset.mem_filter.1 hq).2
    have hcard3 : ((gShiftBall c 3).card : ℝ) ≤ 88 := by
      have h := (abs_le.1 (shifted_disk_card c (by norm_num : (0 : ℝ) ≤ 3))).2
      nlinarith only [h, hpi_lt]
    calc ‖∑ q ∈ Snear, gComplexAngCharM m ((q : ℂ) - c)‖
        ≤ ∑ q ∈ Snear, ‖gComplexAngCharM m ((q : ℂ) - c)‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Snear, (1 : ℝ) := Finset.sum_le_sum fun q _ => norm_gComplexAngCharM_le_one m _
      _ = (Snear.card : ℝ) := by simp
      _ ≤ ((gShiftBall c 3).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub3
      _ ≤ 88 := hcard3
  -- Bound 2: compare ∑_{q ∈ Sfar} f(q - c) with ∫_{U} f(w - c) where U = ⋃_{q ∈ Sfar} gUnitSquare q
  let U : Set ℂ := ⋃ q ∈ Sfar, gUnitSquare q
  let B : Set ℂ := Metric.closedBall c R
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion Sfar fun q _ => gUnitSquare_measurableSet q
  have hU_vol : volume U = (Sfar.card : ENNReal) := by
    dsimp only [U]
    rw [measure_biUnion_finset]
    · simp [volume_gUnitSquare]
    · intro x _ y _ hxy
      exact gUnitSquare_pairwiseDisjoint (Set.mem_univ x) (Set.mem_univ y) hxy
    · intro x _
      exact gUnitSquare_measurableSet x
  have hU_fin : volume U ≠ ⊤ := by rw [hU_vol]; exact ENNReal.natCast_ne_top _
  have hB_fin : volume B ≠ ⊤ := by
    dsimp only [B]; rw [Complex.volume_closedBall]; exact ENNReal.mul_ne_top (by simp) (by simp)
  have hcell_int : ∑ q ∈ Sfar, ∫ w in gUnitSquare q, gComplexAngCharM m (w - c) =
      ∫ w in U, gComplexAngCharM m (w - c) := by
    dsimp only [U]
    symm
    refine integral_biUnion_finset Sfar (fun q _ => gUnitSquare_measurableSet q) ?_ ?_
    · intro x _ y _ hxy
      exact gUnitSquare_pairwiseDisjoint (Set.mem_univ x) (Set.mem_univ y) hxy
    · intro q _
      exact integrableOn_gComplexAngCharM_sub m c (by rw [volume_gUnitSquare]; exact ENNReal.one_ne_top)
  have hdisc : ‖(∑ q ∈ Sfar, gComplexAngCharM m ((q : ℂ) - c)) -
      ∫ w in U, gComplexAngCharM m (w - c)‖ ≤ 165 * (|m| : ℝ) * (R + 1) := by
    rw [← hcell_int, ← Finset.sum_sub_distrib]
    calc ‖∑ q ∈ Sfar, (gComplexAngCharM m ((q : ℂ) - c) -
            ∫ w in gUnitSquare q, gComplexAngCharM m (w - c))‖
        ≤ ∑ q ∈ Sfar, ‖gComplexAngCharM m ((q : ℂ) - c) -
            ∫ w in gUnitSquare q, gComplexAngCharM m (w - c)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Sfar, 3 * (|m| : ℝ) * (‖(q : ℂ) - c‖)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq3 : (3 : ℝ) < ‖(q : ℂ) - c‖ := (Finset.mem_filter.1 hq).2
          have hqne : (q : ℂ) - c ≠ 0 := norm_pos_iff.1 (by linarith only [hq3])
          have hconst : gComplexAngCharM m ((q : ℂ) - c) =
              ∫ _w in gUnitSquare q, gComplexAngCharM m ((q : ℂ) - c) := by
            rw [setIntegral_const, Measure.real_def, volume_gUnitSquare, ENNReal.toReal_one, one_smul]
          rw [hconst, ← integral_sub
            (integrableOn_const (hs := by rw [volume_gUnitSquare]; exact ENNReal.one_ne_top))
            (integrableOn_gComplexAngCharM_sub m c (by rw [volume_gUnitSquare]; exact ENNReal.one_ne_top))]
          have hconst_le : ∫ _w in gUnitSquare q, (3 * |(m : ℝ)| * (‖(q : ℂ) - c‖)⁻¹) =
              3 * |(m : ℝ)| * (‖(q : ℂ) - c‖)⁻¹ := by
            rw [setIntegral_const, Measure.real_def, volume_gUnitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
          rw [← hconst_le]
          refine norm_integral_le_of_norm_le
            (integrableOn_const (hs := by rw [volume_gUnitSquare]; exact ENNReal.one_ne_top)) ?_
          filter_upwards [ae_restrict_mem (gUnitSquare_measurableSet q)] with w hw
          have hwd : ‖w - (q : ℂ)‖ ≤ Real.sqrt 2 := norm_sub_le_sqrt_two_of_mem_gUnitSquare hw
          have hwne : w - c ≠ 0 := by
            have htri : ‖(q : ℂ) - c‖ ≤ ‖w - c‖ + ‖w - (q : ℂ)‖ := by
              calc ‖(q : ℂ) - c‖ = ‖(w - c) + ((q : ℂ) - w)‖ := by ring_nf
                _ ≤ ‖w - c‖ + ‖(q : ℂ) - w‖ := norm_add_le _ _
                _ = ‖w - c‖ + ‖w - (q : ℂ)‖ := by rw [norm_sub_rev (q : ℂ) w]
            exact norm_pos_iff.1 (by linarith only [hq3, hwd, hsqrt2_lt, htri])
          have hosc := norm_gComplexAngCharM_sub_le m hqne hwne
          have hdiff : ((q : ℂ) - c) - (w - c) = (q : ℂ) - w := by ring
          rw [hdiff, norm_sub_rev (q : ℂ) w] at hosc
          calc ‖gComplexAngCharM m ((q : ℂ) - c) - gComplexAngCharM m (w - c)‖
              ≤ 2 * (|m| : ℝ) * ‖w - (q : ℂ)‖ / ‖(q : ℂ) - c‖ := hosc
            _ ≤ 2 * (|m| : ℝ) * (3 / 2) / ‖(q : ℂ) - c‖ := by
                gcongr; linarith only [hwd, hsqrt2_lt]
            _ = 3 * (|m| : ℝ) * (‖(q : ℂ) - c‖)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ = 3 * (|m| : ℝ) * ∑ q ∈ Sfar, (‖(q : ℂ) - c‖)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 3 * (|m| : ℝ) * (55 * (R + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_norm_gShiftBall_far_le c hR) (by positivity)
      _ = 165 * (|m| : ℝ) * (R + 1) := by ring
  -- Bound 3: compare ∫_U f(w - c) with ∫_B f(w - c) = 0 via symmetric difference
  have hsymm : ‖∫ w in U, gComplexAngCharM m (w - c)‖ ≤ 20 * R + 87 := by
    have hB0 : ∫ w in B, gComplexAngCharM m (w - c) = 0 :=
      integral_closedBall_gComplexAngCharM hm c R
    have hdiff_eq : (∫ w in U, gComplexAngCharM m (w - c)) =
        (∫ w in U \ B, gComplexAngCharM m (w - c)) - (∫ w in B \ U, gComplexAngCharM m (w - c)) := by
      have hU_split : (∫ w in U, gComplexAngCharM m (w - c)) =
          (∫ w in U ∩ B, gComplexAngCharM m (w - c)) + (∫ w in U \ B, gComplexAngCharM m (w - c)) := by
        have hdisj : Disjoint (U ∩ B) (U \ B) := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
        have hunion : (U ∩ B) ∪ (U \ B) = U := Set.inter_union_sdiff U B
        rw [← setIntegral_union hdisj (hU_meas.diff measurableSet_closedBall)
          (integrableOn_gComplexAngCharM_sub m c (ne_top_of_le_ne_top hU_fin (measure_mono Set.inter_subset_left)))
          (integrableOn_gComplexAngCharM_sub m c (ne_top_of_le_ne_top hU_fin (measure_mono Set.sdiff_subset))),
          hunion]
      have hB_split : (∫ w in B, gComplexAngCharM m (w - c)) =
          (∫ w in U ∩ B, gComplexAngCharM m (w - c)) + (∫ w in B \ U, gComplexAngCharM m (w - c)) := by
        have hdisj : Disjoint (U ∩ B) (B \ U) := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.1
        have hunion : (U ∩ B) ∪ (B \ U) = B := by
          rw [Set.inter_comm]; exact Set.inter_union_sdiff B U
        rw [← setIntegral_union hdisj (measurableSet_closedBall.diff hU_meas)
          (integrableOn_gComplexAngCharM_sub m c (ne_top_of_le_ne_top hB_fin (measure_mono Set.inter_subset_right)))
          (integrableOn_gComplexAngCharM_sub m c (ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset))),
          hunion]
      linear_combination hU_split - hB_split + hB0
    have hnorm_set : ∀ (E : Set ℂ), volume E ≠ ⊤ →
        ‖∫ w in E, gComplexAngCharM m (w - c)‖ ≤ (volume E).toReal := by
      intro E hE
      calc ‖∫ w in E, gComplexAngCharM m (w - c)‖
          ≤ ∫ _w in E, (1 : ℝ) := by
            refine norm_integral_le_of_norm_le (integrableOn_const (hs := hE)) ?_
            filter_upwards with w
            exact norm_gComplexAngCharM_le_one m (w - c)
        _ = (volume E).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have hball_vol : ∀ r : ℝ, 0 ≤ r → volume (Metric.closedBall c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
      intro r hr
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    -- Volume of U \ B
    have hUB_sub : U \ B ⊆ Metric.closedBall c (R + Real.sqrt 2) \ B := by
      rintro w ⟨hwU, hwB⟩
      refine ⟨?_, hwB⟩
      simp only [U, Set.mem_iUnion] at hwU
      obtain ⟨q, hq, hwq⟩ := hwU
      have hqR : ‖(q : ℂ) - c‖ ≤ R := mem_gShiftBall.1 (Finset.mem_filter.1 hq).1
      have hwd : ‖w - (q : ℂ)‖ ≤ Real.sqrt 2 := norm_sub_le_sqrt_two_of_mem_gUnitSquare hwq
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - (q : ℂ)) + ((q : ℂ) - c)‖ := by ring_nf
        _ ≤ ‖w - (q : ℂ)‖ + ‖(q : ℂ) - c‖ := norm_add_le _ _
        _ ≤ Real.sqrt 2 + R := add_le_add hwd hqR
        _ = R + Real.sqrt 2 := add_comm _ _
    have hUB_vol : (volume (U \ B)).toReal ≤ 10 * R + 7 := by
      have hle : volume (U \ B) ≤ volume (Metric.closedBall c (R + Real.sqrt 2) \ B) :=
        measure_mono hUB_sub
      have hsubB : B ⊆ Metric.closedBall c (R + Real.sqrt 2) :=
        Metric.closedBall_subset_closedBall (by linarith [Real.sqrt_nonneg 2])
      have hvol_diff : volume (Metric.closedBall c (R + Real.sqrt 2) \ B) =
          ENNReal.ofReal (Real.pi * (R + Real.sqrt 2) ^ 2 - Real.pi * R ^ 2) := by
        rw [measure_sdiff hsubB measurableSet_closedBall.nullMeasurableSet hB_fin,
          hball_vol (R + Real.sqrt 2) (by positivity), hball_vol R hR,
          ← ENNReal.ofReal_sub _ (by positivity)]
      have hfin : volume (Metric.closedBall c (R + Real.sqrt 2) \ B) ≠ ⊤ := by
        rw [hvol_diff]; exact ENNReal.ofReal_ne_top
      have hexp : Real.pi * (R + Real.sqrt 2) ^ 2 - Real.pi * R ^ 2 =
          (2 * Real.pi * Real.sqrt 2) * R + 2 * Real.pi := by
        have : (R + Real.sqrt 2) ^ 2 = R ^ 2 + 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
        rw [this, hsqrt2_sq]; ring
      have htoReal := ENNReal.toReal_mono hfin hle
      rw [hvol_diff, ENNReal.toReal_ofReal (by rw [hexp]; positivity)] at htoReal
      have h2pis : 2 * Real.pi * Real.sqrt 2 ≤ 10 := by
        nlinarith only [hpi_lt, hsqrt2_lt, Real.pi_nonneg, Real.sqrt_nonneg 2]
      nlinarith only [htoReal, hexp, h2pis, hpi_lt, hR]
    -- Volume of B \ U
    have hBU_vol : (volume (B \ U)).toReal ≤ 10 * R + 80 := by
      have hBU_sub : B \ U ⊆ Metric.closedBall c 5 ∪ (B \ Metric.closedBall c (max 0 (R - Real.sqrt 2))) := by
        rintro w ⟨hwB, hwU⟩
        let q : GaussianInt := ⟨Int.floor w.re, Int.floor w.im⟩
        have hwq : w ∈ gUnitSquare q := by
          simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
            Set.mem_prod, Set.mem_Ico, q]
          exact ⟨⟨Int.floor_le w.re, Int.lt_floor_add_one w.re⟩,
                 ⟨Int.floor_le w.im, Int.lt_floor_add_one w.im⟩⟩
        have hwd : ‖w - (q : ℂ)‖ ≤ Real.sqrt 2 := norm_sub_le_sqrt_two_of_mem_gUnitSquare hwq
        have hq_not_far : q ∉ Sfar := fun hq => hwU (Set.mem_biUnion hq hwq)
        by_cases hq3 : ‖(q : ℂ) - c‖ ≤ 3
        · left
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖w - c‖ = ‖(w - (q : ℂ)) + ((q : ℂ) - c)‖ := by ring_nf
            _ ≤ ‖w - (q : ℂ)‖ + ‖(q : ℂ) - c‖ := norm_add_le _ _
            _ ≤ Real.sqrt 2 + 3 := add_le_add hwd hq3
            _ ≤ 5 := by linarith only [hsqrt2_lt]
        · push Not at hq3
          have hqR : R < ‖(q : ℂ) - c‖ := by
            by_contra hle
            push Not at hle
            exact hq_not_far (Finset.mem_filter.2 ⟨mem_gShiftBall.2 hle, hq3⟩)
          by_cases hRlt : R < Real.sqrt 2
          · left
            rw [Metric.mem_closedBall, dist_eq_norm] at hwB ⊢
            linarith only [hwB, hRlt, hsqrt2_lt]
          · push Not at hRlt
            right
            refine ⟨hwB, ?_⟩
            rw [Metric.mem_closedBall, dist_eq_norm, not_le, max_eq_right (by linarith only [hRlt])]
            have htri : ‖(q : ℂ) - c‖ ≤ ‖w - (q : ℂ)‖ + ‖w - c‖ := by
              calc ‖(q : ℂ) - c‖ = ‖((q : ℂ) - w) + (w - c)‖ := by ring_nf
                _ ≤ ‖(q : ℂ) - w‖ + ‖w - c‖ := norm_add_le _ _
                _ = ‖w - (q : ℂ)‖ + ‖w - c‖ := by rw [norm_sub_rev]
            linarith only [hqR, hwd, htri]
      have h5_vol : volume (Metric.closedBall c 5) = ENNReal.ofReal (Real.pi * 25) := by
        simpa [show (5 : ℝ) ^ 2 = 25 by norm_num] using hball_vol 5 (by norm_num)
      have hsub_in : Metric.closedBall c (max 0 (R - Real.sqrt 2)) ⊆ B :=
        Metric.closedBall_subset_closedBall (max_le hR (by linarith [Real.sqrt_nonneg 2]))
      have hann_fin : volume (Metric.closedBall c (max 0 (R - Real.sqrt 2))) ≠ ⊤ := by
        rw [hball_vol _ (le_max_left _ _)]; exact ENNReal.ofReal_ne_top
      have hann_vol : volume (B \ Metric.closedBall c (max 0 (R - Real.sqrt 2))) =
          ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * (max 0 (R - Real.sqrt 2)) ^ 2) := by
        rw [measure_sdiff hsub_in measurableSet_closedBall.nullMeasurableSet hann_fin,
          hball_vol R hR, hball_vol _ (le_max_left _ _), ← ENNReal.ofReal_sub _ (by positivity)]
      have hle_sum : volume (B \ U) ≤ volume (Metric.closedBall c 5) +
          volume (B \ Metric.closedBall c (max 0 (R - Real.sqrt 2))) :=
        (measure_mono hBU_sub).trans (measure_union_le _ _)
      have hfin_rhs : volume (Metric.closedBall c 5) +
          volume (B \ Metric.closedBall c (max 0 (R - Real.sqrt 2))) ≠ ⊤ := by
        rw [h5_vol, hann_vol]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      have htoReal := ENNReal.toReal_mono hfin_rhs hle_sum
      rw [ENNReal.toReal_add (by rw [h5_vol]; exact ENNReal.ofReal_ne_top)
        (by rw [hann_vol]; exact ENNReal.ofReal_ne_top),
        h5_vol, hann_vol, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by
          have h1 : max 0 (R - Real.sqrt 2) ≤ R := max_le hR (by linarith [Real.sqrt_nonneg 2])
          have h2 : (max 0 (R - Real.sqrt 2)) ^ 2 ≤ R ^ 2 :=
            sq_le_sq' (by linarith [le_max_left (0 : ℝ) (R - Real.sqrt 2), hR]) h1
          nlinarith [Real.pi_nonneg])] at htoReal
      have hann_le : Real.pi * R ^ 2 - Real.pi * (max 0 (R - Real.sqrt 2)) ^ 2 ≤ 10 * R := by
        by_cases hRlt : R < Real.sqrt 2
        · have hmax : max 0 (R - Real.sqrt 2) = 0 := max_eq_left (by linarith only [hRlt])
          rw [hmax]; nlinarith only [hR, hRlt, hsqrt2_lt, hpi_lt]
        · push Not at hRlt
          have hmax : max 0 (R - Real.sqrt 2) = R - Real.sqrt 2 := max_eq_right (by linarith only [hRlt])
          rw [hmax]
          have hexp : Real.pi * R ^ 2 - Real.pi * (R - Real.sqrt 2) ^ 2 =
              (2 * Real.pi * Real.sqrt 2) * R - 2 * Real.pi := by
            have : (R - Real.sqrt 2) ^ 2 = R ^ 2 - 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
            rw [this, hsqrt2_sq]; ring
          have h2pis : 2 * Real.pi * Real.sqrt 2 ≤ 10 := by
            nlinarith only [hpi_lt, hsqrt2_lt, Real.pi_nonneg, Real.sqrt_nonneg 2]
          nlinarith only [hexp, h2pis, hR, Real.pi_nonneg]
      nlinarith only [htoReal, hann_le, hpi_lt]
    rw [hdiff_eq]
    calc ‖(∫ w in U \ B, gComplexAngCharM m (w - c)) - (∫ w in B \ U, gComplexAngCharM m (w - c))‖
        ≤ ‖∫ w in U \ B, gComplexAngCharM m (w - c)‖ + ‖∫ w in B \ U, gComplexAngCharM m (w - c)‖ :=
          norm_sub_le _ _
      _ ≤ (volume (U \ B)).toReal + (volume (B \ U)).toReal :=
          (add_le_add (hnorm_set _ (ne_top_of_le_ne_top hU_fin (measure_mono Set.sdiff_subset)))
            (hnorm_set _ (ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset))))
      _ ≤ (10 * R + 7) + (10 * R + 80) := add_le_add hUB_vol hBU_vol
      _ = 20 * R + 87 := by ring
  -- Combine all three bounds
  have hfar : ‖∑ q ∈ Sfar, gComplexAngCharM m ((q : ℂ) - c)‖ ≤
      165 * (|m| : ℝ) * (R + 1) + (20 * R + 87) := by
    have htri := norm_add_le
      ((∑ q ∈ Sfar, gComplexAngCharM m ((q : ℂ) - c)) - ∫ w in U, gComplexAngCharM m (w - c))
      (∫ w in U, gComplexAngCharM m (w - c))
    rw [sub_add_cancel] at htri
    linarith only [htri, hdisc, hsymm]
  rw [hsplit]
  have htri2 := norm_add_le
    (∑ q ∈ Snear, gComplexAngCharM m ((q : ℂ) - c))
    (∑ q ∈ Sfar, gComplexAngCharM m ((q : ℂ) - c))
  have hm_nn : (0 : ℝ) ≤ |(m : ℝ)| := abs_nonneg _
  nlinarith only [htri2, hnear, hfar, hR, hm_nn]

/-! ### Part 4: Uniform truncated sum bound for Gaussian Hecke Grössencharacters -/

/-- Congruence-class angular character sum bound in a disk of radius `√X`:
for `d ≠ 0`, `m ≠ 0`, `a : GaussianInt`, `X : ℕ`:
`‖∑_{z ∈ gBall X, d ∣ z - a} gAngCharM m z‖ ≤ 200 * (|m| + 1) * (√(X / gnorm d) + 1)`. -/
lemma norm_sum_congruence_disk_gAngCharM_le (X : ℕ) {d : GaussianInt} (hd : d ≠ 0)
    (a : GaussianInt) {m : ℤ} (hm : m ≠ 0) :
    ‖∑ z ∈ (gBall X).filter (fun z => d ∣ z - a), gAngCharM m z‖ ≤
      200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1) := by
  let c : ℂ := -(a : ℂ) / (d : ℂ)
  let R : ℝ := Real.sqrt ((X : ℝ) / (gnorm d : ℝ))
  have hd_c : (d : ℂ) ≠ 0 := (gaussianInt_toComplex_eq_zero_iff d).not.2 hd
  have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
  have hsum_eq : ∑ z ∈ (gBall X).filter (fun z => d ∣ z - a), gAngCharM m z =
      gComplexAngCharM m (d : ℂ) * ∑ q ∈ gShiftBall c R, gComplexAngCharM m ((q : ℂ) - c) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun q _ => a + d * q) ?_ ?_ ?_ ?_
    · intro q hq
      rw [mem_gShiftBall] at hq
      have hnorm_d : ‖(d : ℂ)‖ = Real.sqrt (gnorm d : ℝ) := norm_toComplex_eq_sqrt_gnorm d
      have hmul : ‖((a + d * q : GaussianInt) : ℂ)‖ = ‖(d : ℂ)‖ * ‖(q : ℂ) - c‖ := by
        have heq : ((a + d * q : GaussianInt) : ℂ) = (d : ℂ) * ((q : ℂ) - c) := by
          simp only [c, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
          field_simp [hd_c]; ring
        rw [heq, norm_mul]
      have hle_sqrt : Real.sqrt (gnorm (a + d * q) : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← norm_toComplex_eq_sqrt_gnorm, hmul, hnorm_d]
        calc Real.sqrt (gnorm d : ℝ) * ‖(q : ℂ) - c‖
            ≤ Real.sqrt (gnorm d : ℝ) * R := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)
          _ = Real.sqrt ((gnorm d : ℝ) * ((X : ℝ) / (gnorm d : ℝ))) :=
              (Real.sqrt_mul hgn_pos.le _).symm
          _ = Real.sqrt (X : ℝ) := by field_simp [hgn_pos.ne']
      have hgn_le : gnorm (a + d * q) ≤ X := by
        exact_mod_cast (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg X)).1 hle_sqrt
      exact mem_filter.2 ⟨mem_gBall.2 hgn_le, ⟨q, by ring⟩⟩
    · intro q1 _ q2 _ heq
      have h1 : d * q1 = d * q2 := by
        have := congrArg (fun w => w - a) heq
        simpa using this
      exact mul_left_cancel₀ hd h1
    · intro z hz
      rcases mem_filter.1 hz with ⟨hball, q, hq⟩
      have hz_eq : z = a + d * q := by
        have := congrArg (fun w => w + a) hq
        simpa [sub_add_cancel, add_comm] using this
      refine ⟨q, ?_, hz_eq.symm⟩
      rw [mem_gShiftBall]
      have hgn_le : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast mem_gBall.1 hball
      have hnorm_z : ‖(z : ℂ)‖ ≤ Real.sqrt (X : ℝ) := by
        rw [norm_toComplex_eq_sqrt_gnorm]; exact Real.sqrt_le_sqrt hgn_le
      have hnorm_d : ‖(d : ℂ)‖ = Real.sqrt (gnorm d : ℝ) := norm_toComplex_eq_sqrt_gnorm d
      have heq : (q : ℂ) - c = (z : ℂ) / (d : ℂ) := by
        rw [hz_eq]
        simp only [c, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
        field_simp [hd_c]; ring
      dsimp only [R]
      rw [heq, norm_div, hnorm_d, Real.sqrt_div (Nat.cast_nonneg X)]
      exact div_le_div_of_nonneg_right hnorm_z (Real.sqrt_nonneg _)
    · intro q _
      have heq : ((a + d * q : GaussianInt) : ℂ) = (d : ℂ) * ((q : ℂ) - c) := by
        simp only [c, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
        field_simp [hd_c]; ring
      unfold gAngCharM
      rw [heq, gComplexAngCharM_mul]
  rw [hsum_eq, norm_mul, norm_gComplexAngCharM hd_c, one_mul]
  exact norm_sum_gShiftBall_gComplexAngCharM_le hm c (Real.sqrt_nonneg _)

/-- **Uniform truncated sum bound for Gaussian Hecke Grössencharacters with `m ≠ 0`**:
for every `d ≠ 0`, every compatible `(χ, m)` with `m ≠ 0` (including `χ = 1` and imprimitive `χ`),
and every `X : ℕ`,
`‖∑_{z ∈ gPrimaryBall X} χ(z) * (z / |z|)^m‖ ≤ 100 * (|m| + 1) * √(gnorm d * X)`. -/
theorem norm_sum_gPrimaryBall_grossenM_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} {m : ℤ} (hc : IsCompatibleGrossenChar χ m) (hm : m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z‖ ≤
      100 * ((|m| : ℝ) + 1) * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, notMem_empty, iff_false, not_and]
      intro hp hle; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp); omega
    simp [hemp]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  by_cases hsmall : X ≤ gnorm d
  · have hm_nn : (0 : ℝ) ≤ |(m : ℝ)| := abs_nonneg _
    calc ‖∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z‖
        ≤ ∑ z ∈ gPrimaryBall X, ‖gGrossenCharM χ m z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_gGrossenCharM_le_one hd χ m z
      _ = ((gPrimaryBall X).card : ℝ) := by simp
      _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty hX1
      _ = 20 * Real.sqrt ((X : ℝ) * (X : ℝ)) := by rw [Real.sqrt_mul_self (Nat.cast_nonneg X)]
      _ ≤ 20 * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Nat.cast_nonneg X)
      _ ≤ 100 * (|(m : ℝ)| + 1) * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          linarith only [hm_nn]
  · push Not at hsmall
    let _ : Fintype (GMod d) := fintypeGMod hd
    have h4sum : (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z =
        ∑ z ∈ gBall X, gGrossenCharM χ m z := by
      have hpos : ∑ z ∈ gBallPos X, gGrossenCharM χ m z =
          (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z := by
        simpa using sum_gBallPos_eq_four_mul_gPrimaryBall hc X (fun _ => 1) (fun _ _ _ => rfl)
      have h0mem : (0 : GaussianInt) ∈ gBall X := mem_gBall.2 (by simp [gnorm_zero])
      have hball_eq : gBallPos X = (gBall X).erase 0 := by
        ext z; simp [gBallPos, mem_erase, and_comm]
      rw [← hpos, hball_eq, ← Finset.add_sum_erase (gBall X) (fun z => gGrossenCharM χ m z) h0mem,
        gGrossenCharM_zero, zero_add]
    have hfib : ∑ z ∈ gBall X, gGrossenCharM χ m z =
        ∑ a : GMod d, χ a * ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gAngCharM m z := by
      have h1 : ∑ z ∈ gBall X, gGrossenCharM χ m z =
          ∑ a : GMod d, ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gGrossenCharM χ m z := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      unfold gGrossenCharM gCharEval
      rw [(mem_filter.1 hz).2]
    have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
    have hnorm_ball : ‖∑ z ∈ gBall X, gGrossenCharM χ m z‖ ≤
        (gnorm d : ℝ) * (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) := by
      rw [hfib]
      calc ‖∑ a : GMod d, χ a * ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gAngCharM m z‖
          ≤ ∑ a : GMod d, ‖χ a * ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gAngCharM m z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a : GMod d, (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            have h1 : ‖χ a‖ ≤ 1 := norm_gChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := gModMk_surjective d a
            have hfilt : (gBall X).filter (fun z => gModMk d z = gModMk d r) =
                (gBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [gModMk_eq_iff]
            rw [hfilt]
            have h2 := norm_sum_congruence_disk_gAngCharM_le X hd r hm
            calc ‖χ (gModMk d r)‖ * ‖∑ z ∈ (gBall X).filter (fun z => d ∣ z - r), gAngCharM m z‖
                ≤ 1 * (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1) := one_mul _
        _ = (gnorm d : ℝ) * (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, card_gMod hd, nsmul_eq_mul]
    have hmul_sqrt : (gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) =
        Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      calc (gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ))
          = Real.sqrt ((gnorm d : ℝ) ^ 2) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) := by
            rw [Real.sqrt_sq hgn_pos.le]
        _ = Real.sqrt ((gnorm d : ℝ) ^ 2 * ((X : ℝ) / (gnorm d : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by congr 1; field_simp [hgn_pos.ne']
    have hgn_le_sqrt : (gnorm d : ℝ) ≤ Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      have hle : (gnorm d : ℝ) ^ 2 ≤ (gnorm d : ℝ) * (X : ℝ) := by
        have hlt : (gnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
        nlinarith
      calc (gnorm d : ℝ) = Real.sqrt ((gnorm d : ℝ) ^ 2) := (Real.sqrt_sq hgn_pos.le).symm
        _ ≤ Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := Real.sqrt_le_sqrt hle
    have h4norm : 4 * ‖∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z‖ =
        ‖∑ z ∈ gBall X, gGrossenCharM χ m z‖ := by
      rw [← h4sum, norm_mul]; norm_num
    have hcomb : (gnorm d : ℝ) * (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) ≤
        400 * ((|m| : ℝ) + 1) * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      have hexp : (gnorm d : ℝ) * (200 * ((|m| : ℝ) + 1) * (Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 1)) =
          200 * ((|m| : ℝ) + 1) * ((gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + (gnorm d : ℝ)) := by
        ring
      rw [hexp, hmul_sqrt]
      have hm_nn : (0 : ℝ) ≤ |(m : ℝ)| + 1 := by positivity
      nlinarith only [hgn_le_sqrt, hm_nn]
    linarith only [h4norm, hnorm_ball, hcomb]

/-- Unified truncated sum bound for any nontrivial compatible Grössencharacter (`χ ≠ 1 ∨ m ≠ 0`). -/
theorem norm_sum_gPrimaryBall_grossenM_nontrivial_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} {m : ℤ} (hc : IsCompatibleGrossenChar χ m)
    (hnt : χ ≠ 1 ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gGrossenCharM χ m z‖ ≤
      100 * ((|m| : ℝ) + 1) * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    have hχ : χ ≠ 1 := hnt.resolve_right (by simp)
    have he : IsEvenChar χ := (isCompatibleGrossenChar_zero_iff χ).1 hc
    have hcongr : ∑ z ∈ gPrimaryBall X, gGrossenCharM χ 0 z =
        ∑ z ∈ gPrimaryBall X, gCharEval χ z :=
      Finset.sum_congr rfl fun z hz => gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1)
    rw [hcongr]
    have h1 := norm_sum_gPrimaryBall_nonprincipal_le hd hχ he X
    have hsq_nn : 0 ≤ Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := Real.sqrt_nonneg _
    simp only [abs_zero, Int.cast_zero, zero_add, mul_one]
    linarith only [h1, hsq_nn]
  · exact norm_sum_gPrimaryBall_grossenM_le hd hc hm X

/-- Primary-quadrant `4k` truncated sum bound for even `χ` and `k ≠ 0`. -/
theorem norm_sum_gPrimaryBall_grossen_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gGrossenChar χ k z‖ ≤
      400 * ((|k| : ℝ) + 1) * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
  have hc : IsCompatibleGrossenChar χ (4 * k) :=
    (isCompatibleGrossenChar_mul_four_iff χ k).2 he
  have h1 := norm_sum_gPrimaryBall_grossenM_le hd hc (mul_ne_zero (by norm_num) hk) X
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have habs : |((4 * k : ℤ) : ℝ)| = 4 * |(k : ℝ)| := by
    rw [Int.cast_mul, abs_mul]; norm_num
  rw [habs]
  linarith [abs_nonneg (k : ℝ)]

end

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
