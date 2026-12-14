import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFactorizationBridge

/-!
# Module 8A: Norm-Euclidean Structure, UFD/PID, and Lemma 3.1 for CubicInt

Proves that `CubicInt` (= Z[cbrt(2)]) is a norm-Euclidean domain with Euclidean function
`z ↦ z.norm.natAbs`, hence a principal ideal domain and unique factorization domain.
Also establishes Heath-Brown (2001) Lemma 3.1: every irreducible divisor of `x + y * cbrt(2)`
with `Nat.Coprime x y` has rational prime norm (degree-1 prime), no two non-associate
irreducible divisors share the same norm, and every squarefree divisor has squarefree norm.
-/

namespace HeathBrown2001

/-! ## Section 0: Small Algebraic Helpers for CubicInt -/

private lemma cube_le_eighth {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x ^ 3 ≤ 1 / 8 := by
  have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith

private lemma cubicInt_ofInt_eq_intCast (n : ℤ) : CubicInt.ofInt n = (n : CubicInt) := by
  have h1 : CubicInt.ofInt 1 = (1 : CubicInt) := rfl
  have h0 : CubicInt.ofInt 0 = (0 : CubicInt) := rfl
  have hadd : ∀ a b : ℤ, CubicInt.ofInt (a + b) = CubicInt.ofInt a + CubicInt.ofInt b := by
    intro a b; exact CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])
      (by simp [CubicInt.ofInt])
  have hneg : ∀ a : ℤ, CubicInt.ofInt (-a) = -CubicInt.ofInt a := by
    intro a; exact CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])
      (by simp [CubicInt.ofInt])
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ k ih =>
    rw [hadd, ih, h1]; push_cast; ring
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
    rw [hsub, hadd, ih, hneg, h1]; push_cast; ring

private lemma cubicInt_ofInt_mul (m n : ℤ) :
    CubicInt.ofInt (m * n) = CubicInt.ofInt m * CubicInt.ofInt n := by
  rw [cubicInt_ofInt_eq_intCast, cubicInt_ofInt_eq_intCast, cubicInt_ofInt_eq_intCast,
    Int.cast_mul]

private lemma cubicInt_ofInt_add (m n : ℤ) :
    CubicInt.ofInt (m + n) = CubicInt.ofInt m + CubicInt.ofInt n := by
  rw [cubicInt_ofInt_eq_intCast, cubicInt_ofInt_eq_intCast, cubicInt_ofInt_eq_intCast,
    Int.cast_add]

private lemma cubicInt_norm_ne_zero_of_ne_zero {z : CubicInt} (hz : z ≠ 0) : z.norm ≠ 0 :=
  fun h0 => hz ((CubicInt.norm_eq_zero_iff z).mp h0)

private lemma cubicInt_norm_cofactor (z : CubicInt) : z.cofactor.norm = z.norm ^ 2 := by
  unfold CubicInt.norm CubicInt.cofactor
  dsimp only
  ring

/-! ## Section 1: Real Norm Inequality for Norm-Euclidean Division -/

lemma realNorm_neg (x y z : ℝ) :
    CubicInt.realNorm (-x) (-y) (-z) = -CubicInt.realNorm x y z := by
  unfold CubicInt.realNorm
  ring

lemma realNorm_nonneg_of_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ CubicInt.realNorm x y z := by
  set θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ3 : θ ^ 3 = 2 := by
    have h2 : θ ^ 3 = (2 : ℝ) ^ (((1 : ℝ) / 3) * (3 : ℕ)) := by
      rw [← Real.rpow_natCast θ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2]; norm_num
  have hθ6 : (θ ^ 2) ^ 3 = 4 := by
    calc (θ ^ 2) ^ 3 = (θ ^ 3) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hθ3]
      _ = 4 := by norm_num
  set a : ℝ := x
  set b : ℝ := θ * y
  set c : ℝ := θ ^ 2 * z
  have ha : 0 ≤ a := hx
  have hb : 0 ≤ b := mul_nonneg hθ_pos.le hy
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg θ) hz
  have hident : CubicInt.realNorm x y z =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by
    unfold CubicInt.realNorm
    have h1 : b ^ 3 = 2 * y ^ 3 := by
      change (θ * y) ^ 3 = 2 * y ^ 3
      calc (θ * y) ^ 3 = θ ^ 3 * y ^ 3 := by ring
        _ = 2 * y ^ 3 := by rw [hθ3]
    have h2 : c ^ 3 = 4 * z ^ 3 := by
      change (θ ^ 2 * z) ^ 3 = 4 * z ^ 3
      calc (θ ^ 2 * z) ^ 3 = (θ ^ 2) ^ 3 * z ^ 3 := by ring
        _ = 4 * z ^ 3 := by rw [hθ6]
    have h3 : 3 * a * b * c = 6 * x * y * z := by
      change 3 * x * (θ * y) * (θ ^ 2 * z) = 6 * x * y * z
      calc 3 * x * (θ * y) * (θ ^ 2 * z) = 3 * θ ^ 3 * x * y * z := by ring
        _ = 3 * 2 * x * y * z := by rw [hθ3]
        _ = 6 * x * y * z := by ring
    linarith [show a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 by ring]
  rw [hident]
  positivity

private lemma exists_shift_of_box_nonneg_z {x y z : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    ∃ s₀ s₁ s₂ : ℤ, |CubicInt.realNorm (x - s₀) (y - s₁) (z - s₂)| < 1 := by
  have hx' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := abs_le.mp hx
  have hy' : -(1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2 := abs_le.mp hy
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · -- Case 1: x >= 0, y >= 0, z >= 0
      refine ⟨0, 0, 0, ?_⟩
      simp only [Int.cast_zero, sub_zero]
      rw [abs_lt]
      unfold CubicInt.realNorm
      have hx3 : x ^ 3 ≤ 1 / 8 := cube_le_eighth hx0 hx'.2
      have hy3 : y ^ 3 ≤ 1 / 8 := cube_le_eighth hy0 hy'.2
      have hz3 : z ^ 3 ≤ 1 / 8 := cube_le_eighth hz0 hz1
      have hx3_0 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
      have hy3_0 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
      have hz3_0 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
      have hxyz : 0 ≤ x * y * z := by positivity
      have hxyz_le : x * y * z ≤ 1 / 8 := by
        have hxy : x * y ≤ 1 / 4 := by nlinarith
        nlinarith [mul_nonneg hx0 hy0]
      constructor <;> linarith
    · -- Case 4: x >= 0, y < 0, z >= 0
      push Not at hy0
      set v : ℝ := -y
      have hv0 : 0 < v := neg_pos.mpr hy0
      have hv1 : v ≤ 1 / 2 := by linarith
      by_cases hF : CubicInt.realNorm x y z < 1
      · refine ⟨0, 0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_lt]
        refine ⟨?_, hF⟩
        unfold CubicInt.realNorm
        have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
        have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
        have hv3 : v ^ 3 ≤ 1 / 8 := cube_le_eighth hv0.le hv1
        have hxvz : 0 ≤ x * v * z := by positivity
        have hvy : y = -v := by ring
        rw [hvy]; nlinarith
      · push Not at hF
        refine ⟨0, -1, 0, ?_⟩
        simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, sub_neg_eq_add]
        have hy1 : y + 1 = 1 - v := by ring
        rw [hy1]
        have hnonneg : 0 ≤ CubicInt.realNorm x (1 - v) z :=
          realNorm_nonneg_of_nonneg hx0 (by linarith) hz0
        rw [abs_of_nonneg hnonneg]
        unfold CubicInt.realNorm at hF ⊢
        have hx3 : x ^ 3 ≤ 1 / 8 := cube_le_eighth hx0 hx'.2
        have hz3 : z ^ 3 ≤ 1 / 8 := cube_le_eighth hz0 hz1
        have h6 : 3 / 8 + 2 * v ^ 3 ≤ 6 * x * v * z := by
          have hvy : y = -v := by ring
          rw [hvy] at hF
          nlinarith
        have h1v : 0 ≤ 1 - v := by linarith
        have hmul : (1 - v) * (3 / 8 + 2 * v ^ 3) ≤ (1 - v) * (6 * x * v * z) :=
          mul_le_mul_of_nonneg_left h6 h1v
        have hpoly : 0 < 2 * (4 * v - 1) ^ 2 + 1 + 16 * v ^ 2 * (1 - 2 * v) := by
          nlinarith [sq_nonneg (4 * v - 1),
            mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - 2 * v by linarith)]
        have hkey : v * (x ^ 3 + 2 * (1 - v) ^ 3 + 4 * z ^ 3 - 6 * x * (1 - v) * z) < v * 1 := by
          nlinarith
        exact lt_of_mul_lt_mul_left hkey hv0.le
  · push Not at hx0
    set u : ℝ := -x
    have hu0 : 0 < u := neg_pos.mpr hx0
    have hu1 : u ≤ 1 / 2 := by linarith
    by_cases hy0 : 0 ≤ y
    · -- Case 3: x < 0, y >= 0, z >= 0
      by_cases hF : CubicInt.realNorm x y z < 1
      · refine ⟨0, 0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_lt]
        refine ⟨?_, hF⟩
        unfold CubicInt.realNorm
        have hu3 : u ^ 3 ≤ 1 / 8 := cube_le_eighth hu0.le hu1
        have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
        have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
        have huyz : 0 ≤ u * y * z := by positivity
        have hxu : x = -u := by ring
        rw [hxu]; nlinarith
      · push Not at hF
        refine ⟨-1, 0, 0, ?_⟩
        simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, sub_neg_eq_add]
        have hx1 : x + 1 = 1 - u := by ring
        rw [hx1]
        have hnonneg : 0 ≤ CubicInt.realNorm (1 - u) y z :=
          realNorm_nonneg_of_nonneg (by linarith) hy0 hz0
        rw [abs_of_nonneg hnonneg]
        unfold CubicInt.realNorm at hF ⊢
        have hy3 : y ^ 3 ≤ 1 / 8 := cube_le_eighth hy0 hy'.2
        have hz3 : z ^ 3 ≤ 1 / 8 := cube_le_eighth hz0 hz1
        have h6 : 1 / 4 + u ^ 3 ≤ 6 * u * y * z := by
          have hxu : x = -u := by ring
          rw [hxu] at hF
          nlinarith
        have h1u : 0 ≤ 1 - u := by linarith
        have hmul : (1 - u) * (1 / 4 + u ^ 3) ≤ (1 - u) * (6 * u * y * z) :=
          mul_le_mul_of_nonneg_left h6 h1u
        have h1u_pos : 0 < 1 - u := by linarith
        have hpoly : 0 < (1 - 2 * u) ^ 2 + 8 * u ^ 2 * (1 - u) := by
          have hpos : 0 < 8 * u ^ 2 * (1 - u) := by positivity
          nlinarith [sq_nonneg (1 - 2 * u)]
        have hkey : u * ((1 - u) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (1 - u) * y * z) < u * 1 := by
          nlinarith
        exact lt_of_mul_lt_mul_left hkey hu0.le
    · -- Case 2: x < 0, y < 0, z >= 0
      push Not at hy0
      set v : ℝ := -y
      have hv0 : 0 < v := neg_pos.mpr hy0
      have hv1 : v ≤ 1 / 2 := by linarith
      refine ⟨0, 0, 0, ?_⟩
      simp only [Int.cast_zero, sub_zero]
      rw [abs_lt]
      unfold CubicInt.realNorm
      have hu3 : u ^ 3 ≤ 1 / 8 := cube_le_eighth hu0.le hu1
      have hv3 : v ^ 3 ≤ 1 / 8 := cube_le_eighth hv0.le hv1
      have hz3 : z ^ 3 ≤ 1 / 8 := cube_le_eighth hz0 hz1
      have hu3_0 : 0 ≤ u ^ 3 := pow_nonneg hu0.le 3
      have hv3_0 : 0 ≤ v ^ 3 := pow_nonneg hv0.le 3
      have huv : u * v ≤ 1 / 4 := by nlinarith
      have h6uvz : 6 * u * v * z ≤ 3 / 2 * z := by nlinarith
      have h6uvz_0 : 0 ≤ 6 * u * v * z := by positivity
      have hzpoly : 0 < 4 * z * (z - 1 / 2) ^ 2 + 4 * (z - 5 / 16) ^ 2 + 7 / 64 := by
        nlinarith [mul_nonneg hz0 (sq_nonneg (z - 1 / 2)), sq_nonneg (z - 5 / 16)]
      have hxu : x = -u := by ring
      have hyv : y = -v := by ring
      rw [hxu, hyv]
      constructor
      · nlinarith
      · nlinarith

lemma exists_int_shift_abs_realNorm_lt_one (r₀ r₁ r₂ : ℝ) :
    ∃ q₀ q₁ q₂ : ℤ, |CubicInt.realNorm (r₀ - q₀) (r₁ - q₁) (r₂ - q₂)| < 1 := by
  set k₀ : ℤ := round r₀
  set k₁ : ℤ := round r₁
  set k₂ : ℤ := round r₂
  set x : ℝ := r₀ - k₀
  set y : ℝ := r₁ - k₁
  set z : ℝ := r₂ - k₂
  have hx : |x| ≤ 1 / 2 := by
    simpa [x, k₀, abs_sub_comm] using abs_sub_round r₀
  have hy : |y| ≤ 1 / 2 := by
    simpa [y, k₁, abs_sub_comm] using abs_sub_round r₁
  have hz : |z| ≤ 1 / 2 := by
    simpa [z, k₂, abs_sub_comm] using abs_sub_round r₂
  have hz' := abs_le.mp hz
  by_cases hz0 : 0 ≤ z
  · obtain ⟨s₀, s₁, s₂, hlt⟩ := exists_shift_of_box_nonneg_z hx hy hz0 hz'.2
    refine ⟨k₀ + s₀, k₁ + s₁, k₂ + s₂, ?_⟩
    push_cast
    simpa [x, y, z, sub_add_eq_sub_sub] using hlt
  · push Not at hz0
    have hnx : |-x| ≤ 1 / 2 := by rwa [abs_neg]
    have hny : |-y| ≤ 1 / 2 := by rwa [abs_neg]
    have hnz0 : 0 ≤ -z := by linarith
    have hnz1 : -z ≤ 1 / 2 := by linarith
    obtain ⟨s₀, s₁, s₂, hlt⟩ := exists_shift_of_box_nonneg_z hnx hny hnz0 hnz1
    refine ⟨k₀ - s₀, k₁ - s₁, k₂ - s₂, ?_⟩
    have hneg : CubicInt.realNorm (r₀ - ↑(k₀ - s₀)) (r₁ - ↑(k₁ - s₁)) (r₂ - ↑(k₂ - s₂)) =
        -CubicInt.realNorm (-x - ↑s₀) (-y - ↑s₁) (-z - ↑s₂) := by
      rw [← realNorm_neg]
      push_cast
      simp only [x, y, z]
      congr 1 <;> ring
    rw [hneg, abs_neg]
    exact hlt

/-! ## Section 2: Norm-Euclidean Division in CubicInt -/

lemma realNorm_cast (w : CubicInt) :
    CubicInt.realNorm (w.a : ℝ) (w.b : ℝ) (w.c : ℝ) = (w.norm : ℝ) := by
  unfold CubicInt.realNorm CubicInt.norm
  push_cast
  ring

lemma realNorm_scale (t x y z : ℝ) :
    CubicInt.realNorm (t * x) (t * y) (t * z) = t ^ 3 * CubicInt.realNorm x y z := by
  unfold CubicInt.realNorm
  ring

theorem exists_quot_norm_lt (α β : CubicInt) (hβ : β ≠ 0) :
    ∃ q : CubicInt, (α - q * β).norm.natAbs < β.norm.natAbs := by
  have hN : β.norm ≠ 0 := cubicInt_norm_ne_zero_of_ne_zero hβ
  have hNR : (β.norm : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  set w : CubicInt := α * β.cofactor
  obtain ⟨q₀, q₁, q₂, hlt⟩ := exists_int_shift_abs_realNorm_lt_one
    ((w.a : ℝ) / (β.norm : ℝ)) ((w.b : ℝ) / (β.norm : ℝ)) ((w.c : ℝ) / (β.norm : ℝ))
  set q : CubicInt := ⟨q₀, q₁, q₂⟩
  refine ⟨q, ?_⟩
  have hmul : (α - q * β) * β.cofactor = w - q * CubicInt.ofInt β.norm := by
    have hbc : β * β.cofactor = CubicInt.ofInt β.norm := by
      rw [CubicInt.mul_cofactor, cubicInt_ofInt_eq_intCast]
    calc (α - q * β) * β.cofactor = α * β.cofactor - q * (β * β.cofactor) := by ring
      _ = w - q * CubicInt.ofInt β.norm := by rw [hbc]
  have hnorm_lhs : ((α - q * β) * β.cofactor).norm = (α - q * β).norm * β.norm ^ 2 := by
    rw [CubicInt.norm_mul, cubicInt_norm_cofactor]
  have hcoords : (w - q * CubicInt.ofInt β.norm).a = w.a - q₀ * β.norm ∧
      (w - q * CubicInt.ofInt β.norm).b = w.b - q₁ * β.norm ∧
      (w - q * CubicInt.ofInt β.norm).c = w.c - q₂ * β.norm := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [q, CubicInt.ofInt, CubicInt.sub_a, CubicInt.sub_b, CubicInt.sub_c,
        CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c]
  have hreal_eq : ((w - q * CubicInt.ofInt β.norm).norm : ℝ) =
      (β.norm : ℝ) ^ 3 * CubicInt.realNorm
        ((w.a : ℝ) / (β.norm : ℝ) - q₀)
        ((w.b : ℝ) / (β.norm : ℝ) - q₁)
        ((w.c : ℝ) / (β.norm : ℝ) - q₂) := by
    rw [← realNorm_cast, hcoords.1, hcoords.2.1, hcoords.2.2, ← realNorm_scale]
    push_cast
    congr 1 <;> field_simp [hNR]
  have habs_lt : |((w - q * CubicInt.ofInt β.norm).norm : ℝ)| < |(β.norm : ℝ)| ^ 3 := by
    rw [hreal_eq, abs_mul, abs_pow]
    have hpos : 0 < |(β.norm : ℝ)| ^ 3 := pow_pos (abs_pos.mpr hNR) 3
    calc |(β.norm : ℝ)| ^ 3 * |CubicInt.realNorm _ _ _|
        < |(β.norm : ℝ)| ^ 3 * 1 := mul_lt_mul_of_pos_left hlt hpos
      _ = |(β.norm : ℝ)| ^ 3 := mul_one _
  rw [← hmul, hnorm_lhs] at habs_lt
  push_cast at habs_lt
  rw [abs_mul, abs_pow] at habs_lt
  have hsq_pos : 0 < |(β.norm : ℝ)| ^ 2 := sq_pos_of_pos (abs_pos.mpr hNR)
  have hltR : |((α - q * β).norm : ℝ)| < |(β.norm : ℝ)| := by
    have : |((α - q * β).norm : ℝ)| * |(β.norm : ℝ)| ^ 2 <
        |(β.norm : ℝ)| * |(β.norm : ℝ)| ^ 2 := by
      simpa [pow_succ, mul_comm, mul_left_comm] using habs_lt
    exact lt_of_mul_lt_mul_right this hsq_pos.le
  have hltZ : |(α - q * β).norm| < |β.norm| := by
    exact_mod_cast hltR
  have h1 : ((α - q * β).norm.natAbs : ℤ) < (β.norm.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using hltZ
  exact_mod_cast h1

/-- Noncomputable Euclidean quotient in CubicInt. -/
noncomputable def cubicQuot (α β : CubicInt) : CubicInt :=
  if h : β = 0 then 0 else Classical.choose (exists_quot_norm_lt α β h)

/-- Noncomputable Euclidean remainder in CubicInt. -/
noncomputable def cubicRem (α β : CubicInt) : CubicInt :=
  α - cubicQuot α β * β

lemma cubicQuot_mul_add_rem (α β : CubicInt) :
    β * cubicQuot α β + cubicRem α β = α := by
  unfold cubicRem
  ring

lemma cubicRem_norm_lt (α β : CubicInt) (hβ : β ≠ 0) :
    (cubicRem α β).norm.natAbs < β.norm.natAbs := by
  unfold cubicRem cubicQuot
  simp only [hβ, ↓reduceDIte]
  exact Classical.choose_spec (exists_quot_norm_lt α β hβ)

lemma norm_natAbs_le_mul_left (α β : CubicInt) (hβ : β ≠ 0) :
    α.norm.natAbs ≤ (α * β).norm.natAbs := by
  rw [CubicInt.norm_mul, Int.natAbs_mul]
  have hpos : 0 < β.norm.natAbs := Int.natAbs_pos.mpr (cubicInt_norm_ne_zero_of_ne_zero hβ)
  exact Nat.le_mul_of_pos_right _ hpos

noncomputable instance : EuclideanDomain CubicInt where
  quotient := cubicQuot
  quotient_zero a := by unfold cubicQuot; simp
  remainder := cubicRem
  quotient_mul_add_remainder_eq := cubicQuot_mul_add_rem
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : CubicInt => z.norm.natAbs) wellFounded_lt
  remainder_lt := cubicRem_norm_lt
  mul_left_not_lt a b hb := not_lt.mpr (norm_natAbs_le_mul_left a b hb)

/-- CubicInt is a Principal Ideal Domain. -/
instance : IsPrincipalIdealRing CubicInt := inferInstance

/-- CubicInt is a Unique Factorization Domain. -/
instance : UniqueFactorizationMonoid CubicInt := inferInstance

/-! ## Section 3: Units and Norm Characterization -/

theorem isUnit_iff_norm_natAbs_eq_one (z : CubicInt) :
    IsUnit z ↔ z.norm.natAbs = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u.val * u.inv).norm = 1 := by
      rw [u.val_inv, CubicInt.norm_one]
    rw [CubicInt.norm_mul] at h1
    have h2 : u.val.norm.natAbs * u.inv.norm.natAbs = 1 := by
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul] using this
    exact Nat.eq_one_of_mul_eq_one_right h2
  · intro h
    have hnorm : z.norm = 1 ∨ z.norm = -1 := Int.natAbs_eq_iff.mp h
    rcases hnorm with h1 | hm1
    · have hmul : z * z.cofactor = 1 := by
        rw [CubicInt.mul_cofactor, h1]; simp
      exact ⟨⟨z, z.cofactor, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
    · have hmul : z * (-z.cofactor) = 1 := by
        have : z * (-z.cofactor) = -(z * z.cofactor) := by ring
        rw [this, CubicInt.mul_cofactor, hm1]; simp
      exact ⟨⟨z, -z.cofactor, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

lemma cubic_norm_natAbs_eq_of_associated {x y : CubicInt} (h : Associated x y) :
    x.norm.natAbs = y.norm.natAbs := by
  obtain ⟨u, rfl⟩ := h
  rw [CubicInt.norm_mul, Int.natAbs_mul]
  have hu : (u : CubicInt).norm.natAbs = 1 := (isUnit_iff_norm_natAbs_eq_one u).mp u.isUnit
  rw [hu, mul_one]

/-! ## Section 4: Heath-Brown (2001) Lemma 3.1 -/

/-- If `π` is irreducible in `CubicInt`, its norm is divisible by a rational prime `p`
    such that `π ∣ ofInt p`. -/
lemma exists_prime_dvd_norm_of_irreducible {π : CubicInt} (hπ : Irreducible π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ CubicInt.ofInt (p : ℤ) ∧ p ∣ π.norm.natAbs := by
  have hne : π ≠ 0 := hπ.ne_zero
  have hnu : ¬ IsUnit π := hπ.not_isUnit
  have hgt1 : 1 < π.norm.natAbs := by
    have hpos : 0 < π.norm.natAbs := Int.natAbs_pos.mpr (cubicInt_norm_ne_zero_of_ne_zero hne)
    have hne1 : π.norm.natAbs ≠ 1 := fun h => hnu ((isUnit_iff_norm_natAbs_eq_one π).mpr h)
    omega
  have hprime_pi : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  have hdvd_norm : π ∣ CubicInt.ofInt π.norm :=
    ⟨π.cofactor, by rw [CubicInt.mul_cofactor, cubicInt_ofInt_eq_intCast]⟩
  have haux : ∀ n : ℕ, 0 < n → π ∣ CubicInt.ofInt (n : ℤ) →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ π ∣ CubicInt.ofInt (q : ℤ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hdiv
      by_cases hn1 : n = 1
      · subst hn1
        have h1 : CubicInt.ofInt ((1 : ℕ) : ℤ) = (1 : CubicInt) := rfl
        rw [h1] at hdiv
        exact absurd (isUnit_of_dvd_one hdiv) hnu
      · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hqn
        have hmpos : 0 < m := Nat.pos_of_mul_pos_left hn
        have hmul : CubicInt.ofInt ((q * m : ℕ) : ℤ) =
            CubicInt.ofInt (q : ℤ) * CubicInt.ofInt (m : ℤ) := by
          push_cast; exact cubicInt_ofInt_mul (q : ℤ) (m : ℤ)
        rw [hmul] at hdiv
        rcases hprime_pi.dvd_or_dvd hdiv with hqdiv | hmdiv
        · exact ⟨q, hq, dvd_mul_right q m, hqdiv⟩
        · have hmlt : m < q * m := lt_mul_of_one_lt_left hmpos hq.one_lt
          obtain ⟨r, hr, hrm, hrdiv⟩ := ih m hmlt hmpos hmdiv
          exact ⟨r, hr, dvd_trans hrm (dvd_mul_left m q), hrdiv⟩
  have hposN : 0 < π.norm.natAbs := by omega
  have hdvd_abs : π ∣ CubicInt.ofInt (π.norm.natAbs : ℤ) := by
    rcases Int.natAbs_eq π.norm with heq | heq
    · rwa [← heq]
    · have hneg : CubicInt.ofInt (π.norm.natAbs : ℤ) = -CubicInt.ofInt π.norm := by
        rw [heq]; exact CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])
          (by simp [CubicInt.ofInt])
      rw [hneg]
      exact dvd_neg.mpr hdvd_norm
  obtain ⟨q, hq, hqdvd, hqpi⟩ := haux π.norm.natAbs hposN hdvd_abs
  exact ⟨q, hq, hqpi, hqdvd⟩

/-- Key helper: if `π` is non-unit, `π ∣ ofInt p`, and `π ∣ ofPair x y` with `Nat.Coprime x y`,
    then `π ∣ theta - ofInt (-(Nat.gcdA y p * x))`. -/
private lemma exists_theta_sub_dvd_of_dvd_ofPair {x y p : ℕ} (hcop : Nat.Coprime x y)
    (hp : p.Prime) {π : CubicInt} (hnu : ¬ IsUnit π)
    (hπp : π ∣ CubicInt.ofInt (p : ℤ)) (hπxy : π ∣ ofPair x y) :
    π ∣ (CubicInt.theta - CubicInt.ofInt (-(Nat.gcdA y p * (x : ℤ)))) := by
  have hy_ndvd : ¬ (p ∣ y) := by
    intro hpy
    have hpyC : π ∣ CubicInt.ofInt (y : ℤ) :=
      dvd_trans hπp (by
        obtain ⟨k, hk⟩ := hpy
        refine ⟨CubicInt.ofInt (k : ℤ), ?_⟩
        rw [← cubicInt_ofInt_mul]; congr 1; exact_mod_cast hk)
    have hpxC : π ∣ CubicInt.ofInt (x : ℤ) := by
      have hdecomp : ofPair x y = CubicInt.ofInt (x : ℤ) + CubicInt.ofInt (y : ℤ) * CubicInt.theta := by
        exact CubicInt.ext (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_a])
          (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_b])
          (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_c])
      have : CubicInt.ofInt (x : ℤ) = ofPair x y - CubicInt.ofInt (y : ℤ) * CubicInt.theta := by
        rw [hdecomp]; ring
      rw [this]
      exact dvd_sub hπxy (dvd_mul_of_dvd_left hpyC _)
    have hcop_xp : Nat.Coprime x p :=
      (hp.coprime_iff_not_dvd.mpr fun hpx => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx hpy)).symm
    have hbez : (Nat.gcd x p : ℤ) = (x : ℤ) * Nat.gcdA x p + (p : ℤ) * Nat.gcdB x p :=
      Nat.gcd_eq_gcd_ab x p
    rw [hcop_xp.gcd_eq_one] at hbez
    have h1 : (1 : CubicInt) = CubicInt.ofInt (x : ℤ) * CubicInt.ofInt (Nat.gcdA x p) +
        CubicInt.ofInt (p : ℤ) * CubicInt.ofInt (Nat.gcdB x p) := by
      rw [← cubicInt_ofInt_mul, ← cubicInt_ofInt_mul, ← cubicInt_ofInt_add]
      have : (1 : CubicInt) = CubicInt.ofInt 1 := rfl
      rw [this]; congr 1
    have hpi1 : π ∣ (1 : CubicInt) := by
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hpxC _) (dvd_mul_of_dvd_left hπp _)
    exact hnu (isUnit_of_dvd_one hpi1)
  have hcop_yp : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hy_ndvd).symm
  set u : ℤ := Nat.gcdA y p
  set v : ℤ := Nat.gcdB y p
  have hbez : (y : ℤ) * u + (p : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab y p
    rw [hcop_yp.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hdecomp : ofPair x y = CubicInt.ofInt (x : ℤ) + CubicInt.ofInt (y : ℤ) * CubicInt.theta := by
    exact CubicInt.ext (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_a])
      (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_b])
      (by simp [ofPair, CubicInt.ofInt, CubicInt.theta, CubicInt.mul_c])
  have hident : CubicInt.theta - CubicInt.ofInt (-(u * (x : ℤ))) =
      CubicInt.ofInt u * ofPair x y +
        CubicInt.ofInt v * CubicInt.ofInt (p : ℤ) * CubicInt.theta := by
    rw [hdecomp]
    have h1 : CubicInt.ofInt u * CubicInt.ofInt (y : ℤ) +
        CubicInt.ofInt v * CubicInt.ofInt (p : ℤ) = (1 : CubicInt) := by
      rw [← cubicInt_ofInt_mul, ← cubicInt_ofInt_mul, ← cubicInt_ofInt_add]
      have : u * (y : ℤ) + v * (p : ℤ) = 1 := by linarith
      rw [this]; rfl
    have hneg : CubicInt.ofInt (-(u * (x : ℤ))) = -(CubicInt.ofInt u * CubicInt.ofInt (x : ℤ)) := by
      rw [← cubicInt_ofInt_mul]
      exact CubicInt.ext (by simp [CubicInt.ofInt]) (by simp [CubicInt.ofInt])
        (by simp [CubicInt.ofInt])
    rw [hneg]
    calc CubicInt.theta - -(CubicInt.ofInt u * CubicInt.ofInt (x : ℤ))
        = (1 : CubicInt) * CubicInt.theta + CubicInt.ofInt u * CubicInt.ofInt (x : ℤ) := by ring
      _ = (CubicInt.ofInt u * CubicInt.ofInt (y : ℤ) +
            CubicInt.ofInt v * CubicInt.ofInt (p : ℤ)) * CubicInt.theta +
          CubicInt.ofInt u * CubicInt.ofInt (x : ℤ) := by rw [h1]
      _ = CubicInt.ofInt u * (CubicInt.ofInt (x : ℤ) + CubicInt.ofInt (y : ℤ) * CubicInt.theta) +
          CubicInt.ofInt v * CubicInt.ofInt (p : ℤ) * CubicInt.theta := by ring
  rw [hident]
  exact dvd_add (dvd_mul_of_dvd_right hπxy _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπp _) _)

/-- Multiplication matrix of `z : CubicInt` in the basis `(1, θ, θ²)`. -/
private def mulMat (z : CubicInt) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![z.a, 2 * z.c, 2 * z.b;
     z.b, z.a,     2 * z.c;
     z.c, z.b,     z.a]

private lemma det_mulMat (z : CubicInt) : (mulMat z).det = z.norm := by
  unfold mulMat CubicInt.norm
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def kerBasisMat (p : ℕ) (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(p : ℤ), -t, -(t ^ 2);
     0,       1,  0;
     0,       0,  1]

private lemma det_kerBasisMat (p : ℕ) (t : ℤ) : (kerBasisMat p t).det = (p : ℤ) := by
  unfold kerBasisMat
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, sub_zero, add_zero]

/-- Core characterization: if `π` is irreducible, `π ∣ ofInt p`, and `π ∣ theta - ofInt t`,
    then `π ∣ z ↔ (p : ℤ) ∣ (z.a + z.b * t + z.c * t ^ 2)`, and `π.norm.natAbs = p`. -/
theorem dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub {p : ℕ} (hp : p.Prime)
    {t : ℤ} {π : CubicInt} (hπ : Irreducible π)
    (hπp : π ∣ CubicInt.ofInt (p : ℤ))
    (hπt : π ∣ CubicInt.theta - CubicInt.ofInt t) :
    (∀ z : CubicInt, π ∣ z ↔ (p : ℤ) ∣ (z.a + z.b * t + z.c * t ^ 2)) ∧
      π.norm.natAbs = p := by
  have hθ2 : π ∣ CubicInt.thetaSq - CubicInt.ofInt (t ^ 2) := by
    have heq : CubicInt.thetaSq - CubicInt.ofInt (t ^ 2) =
        (CubicInt.theta - CubicInt.ofInt t) * (CubicInt.theta + CubicInt.ofInt t) := by
      exact CubicInt.ext
        (by simp [CubicInt.thetaSq, CubicInt.theta, CubicInt.ofInt, CubicInt.mul_a]; ring)
        (by simp [CubicInt.thetaSq, CubicInt.theta, CubicInt.ofInt, CubicInt.mul_b])
        (by simp [CubicInt.thetaSq, CubicInt.theta, CubicInt.ofInt, CubicInt.mul_c])
    rw [heq]
    exact dvd_mul_of_dvd_left hπt _
  have hrev : ∀ z : CubicInt, (p : ℤ) ∣ (z.a + z.b * t + z.c * t ^ 2) → π ∣ z := by
    intro z ⟨k, hk⟩
    have hz : z = CubicInt.ofInt k * CubicInt.ofInt (p : ℤ) +
        CubicInt.ofInt z.b * (CubicInt.theta - CubicInt.ofInt t) +
        CubicInt.ofInt z.c * (CubicInt.thetaSq - CubicInt.ofInt (t ^ 2)) := by
      exact CubicInt.ext
        (by simp [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_a]; linarith)
        (by simp [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_b])
        (by simp [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_c])
    rw [hz]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hπp _) (dvd_mul_of_dvd_right hπt _))
      (dvd_mul_of_dvd_right hθ2 _)
  have hfwd : ∀ z : CubicInt, π ∣ z → (p : ℤ) ∣ (z.a + z.b * t + z.c * t ^ 2) := by
    intro z hπz
    set r : ℤ := z.a + z.b * t + z.c * t ^ 2
    have hπr : π ∣ CubicInt.ofInt r := by
      have hz : CubicInt.ofInt r = z -
          CubicInt.ofInt z.b * (CubicInt.theta - CubicInt.ofInt t) -
          CubicInt.ofInt z.c * (CubicInt.thetaSq - CubicInt.ofInt (t ^ 2)) := by
        exact CubicInt.ext
          (by simp [r, CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_a])
          (by simp [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_b])
          (by simp [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_c])
      rw [hz]
      exact dvd_sub (dvd_sub hπz (dvd_mul_of_dvd_right hπt _)) (dvd_mul_of_dvd_right hθ2 _)
    by_contra hndvd
    have hcop : IsCoprime (p : ℤ) r := by
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact hpr.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : CubicInt) = CubicInt.ofInt u * CubicInt.ofInt (p : ℤ) +
        CubicInt.ofInt v * CubicInt.ofInt r := by
      rw [← cubicInt_ofInt_mul, ← cubicInt_ofInt_mul, ← cubicInt_ofInt_add, huv]; rfl
    have hpi1 : π ∣ (1 : CubicInt) := by
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hπp _) (dvd_mul_of_dvd_right hπr _)
    exact hπ.not_isUnit (isUnit_of_dvd_one hpi1)
  have hiff : ∀ z : CubicInt, π ∣ z ↔ (p : ℤ) ∣ (z.a + z.b * t + z.c * t ^ 2) :=
    fun z => ⟨hfwd z, hrev z⟩
  refine ⟨hiff, ?_⟩
  obtain ⟨q₀, hq₀⟩ := hπp
  obtain ⟨q₁, hq₁⟩ := hπt
  obtain ⟨q₂, hq₂⟩ := hθ2
  let V : Matrix (Fin 3) (Fin 3) ℤ :=
    !![q₀.a, q₁.a, q₂.a;
       q₀.b, q₁.b, q₂.b;
       q₀.c, q₁.c, q₂.c]
  have hBV : kerBasisMat p t = mulMat π * V := by
    have h0a := congrArg CubicInt.a hq₀; have h0b := congrArg CubicInt.b hq₀
    have h0c := congrArg CubicInt.c hq₀
    have h1a := congrArg CubicInt.a hq₁; have h1b := congrArg CubicInt.b hq₁
    have h1c := congrArg CubicInt.c hq₁
    have h2a := congrArg CubicInt.a hq₂; have h2b := congrArg CubicInt.b hq₂
    have h2c := congrArg CubicInt.c hq₂
    simp only [CubicInt.ofInt, CubicInt.theta, CubicInt.thetaSq, CubicInt.sub_a, CubicInt.sub_b,
      CubicInt.sub_c, CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c] at h0a h0b h0c h1a h1b h1c h2a h2b h2c
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [kerBasisMat, mulMat, V, Matrix.mul_apply, Fin.sum_univ_three]; linarith)
  obtain ⟨k₀, hk₀⟩ := hfwd (π * 1) (dvd_mul_right π 1)
  obtain ⟨k₁, hk₁⟩ := hfwd (π * CubicInt.theta) (dvd_mul_right π _)
  obtain ⟨k₂, hk₂⟩ := hfwd (π * CubicInt.thetaSq) (dvd_mul_right π _)
  let U : Matrix (Fin 3) (Fin 3) ℤ :=
    !![k₀, k₁, k₂; (π * 1).b, (π * CubicInt.theta).b, (π * CubicInt.thetaSq).b; (π * 1).c, (π * CubicInt.theta).c, (π * CubicInt.thetaSq).c]
  have hMU : mulMat π = kerBasisMat p t * U := by
    simp only [mul_one, CubicInt.theta, CubicInt.thetaSq, CubicInt.mul_a, CubicInt.mul_b,
      CubicInt.mul_c] at hk₀ hk₁ hk₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mulMat, kerBasisMat, U, Matrix.mul_apply, Fin.sum_univ_three, CubicInt.theta,
        CubicInt.thetaSq, CubicInt.mul_b, CubicInt.mul_c] <;> linarith
  have hdet1 : (p : ℤ) = π.norm * V.det := by
    have h := congrArg Matrix.det hBV
    rw [det_kerBasisMat, Matrix.det_mul, det_mulMat] at h
    exact h
  have hdet2 : π.norm = (p : ℤ) * U.det := by
    have h := congrArg Matrix.det hMU
    rw [det_mulMat, Matrix.det_mul, det_kerBasisMat] at h
    exact h
  have hdvd1 : π.norm.natAbs ∣ p := by
    have := congrArg Int.natAbs hdet1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact ⟨V.det.natAbs, this⟩
  have hdvd2 : p ∣ π.norm.natAbs := by
    have := congrArg Int.natAbs hdet2
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact ⟨U.det.natAbs, this⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Heath-Brown (2001) Lemma 3.1 (Part 1): Every irreducible divisor of `x + y * cbrt(2)`
    with `Nat.Coprime x y` has rational prime norm (is a degree-1 prime). -/
theorem prime_norm_natAbs_of_irreducible_dvd_ofPair {x y : ℕ} (hcop : Nat.Coprime x y)
    {π : CubicInt} (hπ : Irreducible π) (hπxy : π ∣ ofPair x y) :
    π.norm.natAbs.Prime := by
  obtain ⟨p, hp, hπp, _⟩ := exists_prime_dvd_norm_of_irreducible hπ
  have hπt := exists_theta_sub_dvd_of_dvd_ofPair hcop hp hπ.not_isUnit hπp hπxy
  have hnorm := (dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp hπ hπp hπt).2
  rwa [hnorm]

/-- Heath-Brown (2001) Lemma 3.1 (Part 2): Two irreducible divisors of `x + y * cbrt(2)`
    with `Nat.Coprime x y` and equal norms are associates. -/
theorem associated_of_irreducible_dvd_ofPair_same_norm {x y : ℕ} (hcop : Nat.Coprime x y)
    {π₁ π₂ : CubicInt} (h₁ : Irreducible π₁) (h₂ : Irreducible π₂)
    (hdiv₁ : π₁ ∣ ofPair x y) (hdiv₂ : π₂ ∣ ofPair x y)
    (hnorm : π₁.norm.natAbs = π₂.norm.natAbs) :
    Associated π₁ π₂ := by
  obtain ⟨p₁, hp₁, hπ₁p, _⟩ := exists_prime_dvd_norm_of_irreducible h₁
  have hπ₁t := exists_theta_sub_dvd_of_dvd_ofPair hcop hp₁ h₁.not_isUnit hπ₁p hdiv₁
  obtain ⟨hiff₁, hn₁⟩ := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp₁ h₁ hπ₁p hπ₁t
  obtain ⟨p₂, hp₂, hπ₂p, _⟩ := exists_prime_dvd_norm_of_irreducible h₂
  have hπ₂t := exists_theta_sub_dvd_of_dvd_ofPair hcop hp₂ h₂.not_isUnit hπ₂p hdiv₂
  obtain ⟨hiff₂, hn₂⟩ := dvd_iff_and_norm_eq_of_dvd_ofInt_and_theta_sub hp₂ h₂ hπ₂p hπ₂t
  have hp_eq : p₁ = p₂ := by omega
  subst hp_eq
  have h12 : π₁ ∣ π₂ := (hiff₁ π₂).mpr ((hiff₂ π₂).mp dvd_rfl)
  have h21 : π₂ ∣ π₁ := (hiff₂ π₁).mpr ((hiff₁ π₁).mp dvd_rfl)
  exact associated_of_dvd_dvd h12 h21

/-- Heath-Brown (2001) Lemma 3.1 (Part 3): Any squarefree divisor of `x + y * cbrt(2)`
    with `Nat.Coprime x y` has squarefree norm. -/
theorem squarefree_norm_of_squarefree_dvd_ofPair {x y : ℕ} (hcop : Nat.Coprime x y)
    {δ : CubicInt} (hδ : Squarefree δ) (hdiv : δ ∣ ofPair x y) :
    Squarefree δ.norm.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hδ0 : δ ≠ 0 := by
    intro h0; subst h0
    exact hδ.ne_zero rfl
  let fs : Multiset CubicInt := UniqueFactorizationMonoid.factors δ
  have hprod : Associated fs.prod δ := UniqueFactorizationMonoid.factors_prod hδ0
  have hnorm_prod : δ.norm.natAbs = (fs.map (fun z : CubicInt => z.norm.natAbs)).prod := by
    rw [← cubic_norm_natAbs_eq_of_associated hprod]
    clear hprod hdiv hδ hδ0 hp2
    induction fs using Multiset.induction_on with
    | empty => simp [CubicInt.norm_one]
    | cons a s ih =>
      simp only [Multiset.prod_cons, Multiset.map_cons, CubicInt.norm_mul, Int.natAbs_mul, ih]
  rw [hnorm_prod] at hp2
  have hmem_prime : ∀ z ∈ fs, Irreducible z ∧ z ∣ ofPair x y ∧ z.norm.natAbs.Prime := by
    intro z hz
    have hirr : Irreducible z := UniqueFactorizationMonoid.irreducible_of_factor z hz
    have hzd : z ∣ δ := dvd_trans (Multiset.dvd_prod hz) hprod.dvd
    have hzxy : z ∣ ofPair x y := dvd_trans hzd hdiv
    exact ⟨hirr, hzxy, prime_norm_natAbs_of_irreducible_dvd_ofPair hcop hirr hzxy⟩
  have hp_mem : p ∈ fs.map (fun z : CubicInt => z.norm.natAbs) := by
    have hpd : p ∣ (fs.map (fun z : CubicInt => z.norm.natAbs)).prod :=
      dvd_trans (dvd_mul_right p p) hp2
    obtain ⟨m, hm, hpm⟩ := hp.prime.exists_mem_multiset_dvd hpd
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hm
    have hzp := (hmem_prime z hz).2.2
    have heq : p = z.norm.natAbs := (Nat.prime_dvd_prime_iff_eq hp hzp).mp hpm
    exact heq ▸ hm
  obtain ⟨π₁, hπ₁_mem, hπ₁_norm⟩ := Multiset.mem_map.mp hp_mem
  let fs' : Multiset CubicInt := fs.erase π₁
  have hfs_eq : fs = π₁ ::ₘ fs' := (Multiset.cons_erase hπ₁_mem).symm
  have hp_dvd' : p ∣ (fs'.map (fun z : CubicInt => z.norm.natAbs)).prod := by
    rw [hfs_eq, Multiset.map_cons, Multiset.prod_cons, hπ₁_norm] at hp2
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2
  obtain ⟨m₂, hm₂, hpm₂⟩ := hp.prime.exists_mem_multiset_dvd hp_dvd'
  obtain ⟨π₂, hπ₂_mem', rfl⟩ := Multiset.mem_map.mp hm₂
  have hπ₂_mem : π₂ ∈ fs := Multiset.mem_of_mem_erase hπ₂_mem'
  have hπ₂_prime := (hmem_prime π₂ hπ₂_mem).2.2
  have hπ₂_norm : π₂.norm.natAbs = p := ((Nat.prime_dvd_prime_iff_eq hp hπ₂_prime).mp hpm₂).symm
  have hassoc : Associated π₁ π₂ :=
    associated_of_irreducible_dvd_ofPair_same_norm hcop
      (hmem_prime π₁ hπ₁_mem).1 (hmem_prime π₂ hπ₂_mem).1
      (hmem_prime π₁ hπ₁_mem).2.1 (hmem_prime π₂ hπ₂_mem).2.1
      (hπ₁_norm.trans hπ₂_norm.symm)
  have hprod2 : π₁ * π₂ ∣ δ := by
    have h12 : π₁ * π₂ ∣ fs.prod := by
      rw [hfs_eq, Multiset.prod_cons]
      exact mul_dvd_mul_left π₁ (Multiset.dvd_prod hπ₂_mem')
    exact dvd_trans h12 hprod.dvd
  have hsq : π₁ * π₁ ∣ δ := dvd_trans (mul_dvd_mul_left π₁ hassoc.dvd) hprod2
  exact (hmem_prime π₁ hπ₁_mem).1.not_isUnit (hδ π₁ hsq)

end HeathBrown2001
