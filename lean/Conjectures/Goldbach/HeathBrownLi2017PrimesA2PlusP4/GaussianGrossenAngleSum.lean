import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology Set GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

/-!
# Gaussian Grossencharacter Angle Twists and 2D Character Sum Bounds

Defines the unit-invariant Grossencharacter angle twist `gAngleChar k z = (z / ‖z‖)^(4*k)`
on `ℤ[i]` and proves the uniform 2D lattice truncated-sum bound
`‖∑_{z ∈ gPrimaryBall X} gCharEval χ z * gAngleChar k z‖ ≤ C * (|k| + 1) * gnorm d * √X`
for every `d ≠ 0`, every even character `χ : GaussianChar d`, and every `k : ℤ` with
`χ ≠ 1 ∨ k ≠ 0`.
-/

/-- Canonical ring embedding `GaussianInt → ℂ` (`⟨a, b⟩ ↦ a + b * I`). -/
def gToC (z : GaussianInt) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * Complex.I

lemma gToC_zero : gToC 0 = 0 := by simp [gToC]

lemma gToC_one : gToC 1 = 1 := by simp [gToC]

lemma gToC_gi : gToC gi = Complex.I := by simp [gToC, gi]

lemma gToC_neg (z : GaussianInt) : gToC (-z) = -gToC z := by
  simp [gToC]; ring

lemma gToC_add (x y : GaussianInt) : gToC (x + y) = gToC x + gToC y := by
  simp [gToC]; ring

lemma gToC_mul (x y : GaussianInt) : gToC (x * y) = gToC x * gToC y := by
  simp [gToC]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma gToC_re (z : GaussianInt) : (gToC z).re = (z.re : ℝ) := by simp [gToC]

lemma gToC_im (z : GaussianInt) : (gToC z).im = (z.im : ℝ) := by simp [gToC]

lemma norm_gToC_sq (z : GaussianInt) : ‖gToC z‖ ^ 2 = (gnorm z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gToC_re, gToC_im, gnorm_eq_real]
  ring

lemma norm_gToC_eq_sqrt (z : GaussianInt) : ‖gToC z‖ = Real.sqrt (gnorm z : ℝ) := by
  rw [← norm_gToC_sq, Real.sqrt_sq (norm_nonneg _)]

lemma gToC_eq_zero_iff (z : GaussianInt) : gToC z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : (gnorm z : ℝ) = 0 := by rw [← norm_gToC_sq, h, norm_zero, sq, mul_zero]
    have h2 : gnorm z = 0 := by exact_mod_cast h1
    exact (gnorm_eq_zero_iff z).1 h2
  · rintro rfl; exact gToC_zero

lemma gToC_ne_zero_iff (z : GaussianInt) : gToC z ≠ 0 ↔ z ≠ 0 :=
  not_congr (gToC_eq_zero_iff z)

/-- Unit vector `w / ‖w‖` for `w ∈ ℂ` (and `0` at `0`). -/
def angleUnit (w : ℂ) : ℂ :=
  if w = 0 then 0 else w / (‖w‖ : ℂ)

lemma norm_angleUnit_of_ne_zero {w : ℂ} (hw : w ≠ 0) : ‖angleUnit w‖ = 1 := by
  unfold angleUnit
  rw [if_neg hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
    div_self (norm_ne_zero_iff.2 hw)]

lemma norm_angleUnit_le_one (w : ℂ) : ‖angleUnit w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [angleUnit, hw]
  · rw [norm_angleUnit_of_ne_zero hw]

lemma angleUnit_mul (w₁ w₂ : ℂ) : angleUnit (w₁ * w₂) = angleUnit w₁ * angleUnit w₂ := by
  by_cases h1 : w₁ = 0
  · simp [angleUnit, h1]
  by_cases h2 : w₂ = 0
  · simp [angleUnit, h2]
  have h12 : w₁ * w₂ ≠ 0 := mul_ne_zero h1 h2
  unfold angleUnit
  rw [if_neg h12, if_neg h1, if_neg h2, norm_mul, Complex.ofReal_mul]
  ring

/-- Unit-invariant Grossencharacter angle twist `z ↦ (z / ‖z‖)^(4*k)` on `ℤ[i]`. -/
def gAngleChar (k : ℤ) (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else (angleUnit (gToC z)) ^ (4 * k)

lemma gAngleChar_zero_arg (k : ℤ) : gAngleChar k 0 = 0 := by simp [gAngleChar]

lemma gAngleChar_one (k : ℤ) : gAngleChar k 1 = 1 := by
  unfold gAngleChar angleUnit
  simp [gToC_one]

lemma gAngleChar_zero_freq {z : GaussianInt} (hz : z ≠ 0) : gAngleChar 0 z = 1 := by
  simp [gAngleChar, hz]

lemma gAngleChar_mul (k : ℤ) (x y : GaussianInt) :
    gAngleChar k (x * y) = gAngleChar k x * gAngleChar k y := by
  by_cases hx : x = 0
  · simp [gAngleChar, hx]
  by_cases hy : y = 0
  · simp [gAngleChar, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold gAngleChar
  rw [if_neg hxy, if_neg hx, if_neg hy, gToC_mul, angleUnit_mul, mul_zpow]

lemma gAngleChar_unit (k : ℤ) {u : GaussianInt} (hu : IsUnit u) : gAngleChar k u = 1 := by
  have hmem : u ∈ gUnits := (mem_gUnits_iff u).2 hu
  have hu_ne : u ≠ 0 := hu.ne_zero
  unfold gAngleChar
  rw [if_neg hu_ne]
  have hpow4 : (angleUnit (gToC u)) ^ (4 : ℕ) = 1 := by
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · simp [angleUnit, gToC_one]
    · simp [angleUnit, gToC_neg, gToC_one]; norm_num
    · simp [angleUnit, gToC_gi]
    · simp [angleUnit, gToC_neg, gToC_gi]; ring_nf; norm_num
  rw [zpow_mul, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, hpow4, one_zpow]

lemma gAngleChar_primary (k : ℤ) (z : GaussianInt) : gAngleChar k (primary z) = gAngleChar k z := by
  rw [primary, gAngleChar_mul, gAngleChar_unit k (primaryUnit_isUnit z), one_mul]

lemma norm_gAngleChar_of_ne_zero (k : ℤ) {z : GaussianInt} (hz : z ≠ 0) :
    ‖gAngleChar k z‖ = 1 := by
  unfold gAngleChar
  rw [if_neg hz, norm_zpow, norm_angleUnit_of_ne_zero ((gToC_ne_zero_iff z).2 hz), one_zpow]

lemma norm_gAngleChar_le_one (k : ℤ) (z : GaussianInt) : ‖gAngleChar k z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [gAngleChar, hz]
  · rw [norm_gAngleChar_of_ne_zero k hz]

lemma gAngleChar_sq (k : ℤ) (z : GaussianInt) :
    gAngleChar k z ^ 2 = gAngleChar (2 * k) z := by
  by_cases hz : z = 0
  · simp [gAngleChar, hz]
  · unfold gAngleChar
    rw [if_neg hz, if_neg hz, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring

lemma gAngleChar_add_freq (k₁ k₂ : ℤ) (z : GaussianInt) :
    gAngleChar (k₁ + k₂) z = gAngleChar k₁ z * gAngleChar k₂ z := by
  by_cases hz : z = 0
  · simp [gAngleChar, hz]
  · unfold gAngleChar
    rw [if_neg hz, if_neg hz, if_neg hz]
    have hne : angleUnit (gToC z) ≠ 0 := by
      intro h0
      have := norm_angleUnit_of_ne_zero ((gToC_ne_zero_iff z).2 hz)
      rw [h0, norm_zero] at this
      norm_num at this
    rw [mul_add, zpow_add₀ hne]

/-! ### Lipschitz bounds for `(w / ‖w‖)^(4*k)` -/

lemma angleUnit_lipschitz {w₁ w₂ : ℂ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    ‖angleUnit w₁ - angleUnit w₂‖ ≤ 2 * ‖w₁ - w₂‖ / ‖w₁‖ := by
  unfold angleUnit
  rw [if_neg h1, if_neg h2]
  have hn1 : 0 < ‖w₁‖ := norm_pos_iff.2 h1
  have hn2 : 0 < ‖w₂‖ := norm_pos_iff.2 h2
  have hn1C : (‖w₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn1.ne'
  have hn2C : (‖w₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn2.ne'
  have hrew : w₁ / (‖w₁‖ : ℂ) - w₂ / (‖w₂‖ : ℂ) =
      (w₁ - w₂) / (‖w₁‖ : ℂ) + (w₂ / (‖w₂‖ : ℂ)) * (((‖w₂‖ - ‖w₁‖ : ℝ) : ℂ) / (‖w₁‖ : ℂ)) := by
    push_cast
    field_simp [hn1C, hn2C]
    ring
  rw [hrew]
  calc ‖(w₁ - w₂) / (‖w₁‖ : ℂ) + (w₂ / (‖w₂‖ : ℂ)) * (((‖w₂‖ - ‖w₁‖ : ℝ) : ℂ) / (‖w₁‖ : ℂ))‖
      ≤ ‖(w₁ - w₂) / (‖w₁‖ : ℂ)‖ +
          ‖(w₂ / (‖w₂‖ : ℂ)) * (((‖w₂‖ - ‖w₁‖ : ℝ) : ℂ) / (‖w₁‖ : ℂ))‖ := norm_add_le _ _
    _ = ‖w₁ - w₂‖ / ‖w₁‖ + |‖w₂‖ - ‖w₁‖| / ‖w₁‖ := by
        rw [norm_div, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hn1, abs_of_pos hn2, div_self hn2.ne', one_mul]
    _ ≤ ‖w₁ - w₂‖ / ‖w₁‖ + ‖w₁ - w₂‖ / ‖w₁‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le w₁ w₂
    _ = 2 * ‖w₁ - w₂‖ / ‖w₁‖ := by ring

lemma npow_unit_lipschitz {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrew : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [hrew]
    calc ‖a * (a ^ m - b ^ m) + (a - b) * b ^ m‖
        ≤ ‖a * (a ^ m - b ^ m)‖ + ‖(a - b) * b ^ m‖ := norm_add_le _ _
      _ = ‖a ^ m - b ^ m‖ + ‖a - b‖ := by
          rw [norm_mul, norm_mul, norm_pow, ha, hb, one_pow, one_mul, mul_one]
      _ ≤ (m : ℝ) * ‖a - b‖ + ‖a - b‖ := add_le_add ih le_rfl
      _ = ((m + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

lemma zpow_unit_lipschitz {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ (m.natAbs : ℝ) * ‖a - b‖ := by
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using
      npow_unit_lipschitz ha hb n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Int.natAbs_negSucc]
    have han : a ^ (n + 1) ≠ 0 := pow_ne_zero _ ha0
    have hbn : b ^ (n + 1) ≠ 0 := pow_ne_zero _ hb0
    have hrew : (a ^ (n + 1))⁻¹ - (b ^ (n + 1))⁻¹ =
        (b ^ (n + 1) - a ^ (n + 1)) / (a ^ (n + 1) * b ^ (n + 1)) := by
      field_simp [han, hbn]
    rw [hrew, norm_div, norm_mul, norm_pow, norm_pow, ha, hb, one_pow, mul_one, div_one,
      norm_sub_rev]
    exact npow_unit_lipschitz ha hb (n + 1)

lemma angleChar_lipschitz (k : ℤ) {w₁ w₂ : ℂ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    ‖(angleUnit w₁) ^ (4 * k) - (angleUnit w₂) ^ (4 * k)‖ ≤
      8 * (k.natAbs : ℝ) * ‖w₁ - w₂‖ / ‖w₁‖ := by
  have h := zpow_unit_lipschitz (norm_angleUnit_of_ne_zero h1) (norm_angleUnit_of_ne_zero h2) (4 * k)
  have habs : ((4 * k).natAbs : ℝ) = 4 * (k.natAbs : ℝ) := by
    rw [Int.natAbs_mul]; norm_num
  rw [habs] at h
  calc ‖(angleUnit w₁) ^ (4 * k) - (angleUnit w₂) ^ (4 * k)‖
      ≤ (4 * (k.natAbs : ℝ)) * ‖angleUnit w₁ - angleUnit w₂‖ := h
    _ ≤ (4 * (k.natAbs : ℝ)) * (2 * ‖w₁ - w₂‖ / ‖w₁‖) :=
        mul_le_mul_of_nonneg_left (angleUnit_lipschitz h1 h2) (by positivity)
    _ = 8 * (k.natAbs : ℝ) * ‖w₁ - w₂‖ / ‖w₁‖ := by ring

/-! ### Elementary 2D Lattice Grid Summation Lemmas -/

/-- Sum of `1 / √(u^2 + v^2)` over `(u, v) ∈ ℤ^2` with `1 ≤ max |u| |v| ≤ M` is at most `12 * M`. -/
lemma sum_inv_hypot_grid_le (M : ℕ) :
    ∑ p ∈ ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
        (fun p => p ≠ (0, 0)),
      (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 12 * (M : ℝ) := by
  let S := ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
    (fun p => p ≠ (0, 0))
  have hfib : ∑ p ∈ S, (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
      ∑ m ∈ Finset.Icc 1 M,
        ∑ p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m),
          (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rcases Finset.mem_filter.1 hp with ⟨hprod, hne⟩
    rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
    rcases Finset.mem_Icc.1 h1 with ⟨h1l, h1u⟩
    rcases Finset.mem_Icc.1 h2 with ⟨h2l, h2u⟩
    refine Finset.mem_Icc.2 ⟨?_, max_le (by omega) (by omega)⟩
    by_contra h0
    have h10 : p.1.natAbs = 0 := by omega
    have h20 : p.2.natAbs = 0 := by omega
    exact hne (Prod.ext (Int.natAbs_eq_zero.1 h10) (Int.natAbs_eq_zero.1 h20))
  rw [hfib]
  have hshell : ∀ m ∈ Finset.Icc 1 M,
      ∑ p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m),
        (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 12 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hterm : ∀ p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m),
        (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 1 / (m : ℝ) := by
      intro p hp
      have hmax : max p.1.natAbs p.2.natAbs = m := (Finset.mem_filter.1 hp).2
      have hsq : (m : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have h1 : (p.1.natAbs : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 := by
          have := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq p.1); simpa using this
        have h2 : (p.2.natAbs : ℝ) ^ 2 = (p.2 : ℝ) ^ 2 := by
          have := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq p.2); simpa using this
        rcases le_total p.1.natAbs p.2.natAbs with hle | hle
        · have hm2 : p.2.natAbs = m := by rwa [max_eq_right hle] at hmax
          rw [← hm2, h2]; linarith [sq_nonneg (p.1 : ℝ)]
        · have hm1' : p.1.natAbs = m := by rwa [max_eq_left hle] at hmax
          rw [← hm1', h1]; linarith [sq_nonneg (p.2 : ℝ)]
      have hrt : (m : ℝ) ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq hmpos.le]; exact Real.sqrt_le_sqrt hsq
      exact div_le_div_of_nonneg_left zero_le_one hmpos hrt
    have hcard : (S.filter (fun p => max p.1.natAbs p.2.natAbs = m)).card ≤ 12 * m := by
      let B : Finset (ℤ × ℤ) :=
        (({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)) ∪
        (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ))
      have hsub : S.filter (fun p => max p.1.natAbs p.2.natAbs = m) ⊆ B := by
        intro p hp
        have hmax : max p.1.natAbs p.2.natAbs = m := (Finset.mem_filter.1 hp).2
        have hle1 : p.1.natAbs ≤ m := hmax ▸ le_max_left _ _
        have hle2 : p.2.natAbs ≤ m := hmax ▸ le_max_right _ _
        have hb1 : p.1 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hb2 : p.2 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        rcases le_total p.1.natAbs p.2.natAbs with hle | hle
        · have hm2 : p.2.natAbs = m := by rwa [max_eq_right hle] at hmax
          apply Finset.mem_union_right
          refine Finset.mem_product.2 ⟨hb1, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · have hm1' : p.1.natAbs = m := by rwa [max_eq_left hle] at hmax
          apply Finset.mem_union_left
          refine Finset.mem_product.2 ⟨?_, hb2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hB : B.card ≤ 12 * m := by
        have hc2 : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 := by
          exact le_trans (Finset.card_insert_le _ _) (by simp)
        have hcI : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
          rw [Int.card_Icc]; omega
        calc B.card ≤ (({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).card +
              (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)).card :=
              Finset.card_union_le _ _
          _ = ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card * (2 * m + 1) +
              (2 * m + 1) * ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card := by
              rw [Finset.card_product, Finset.card_product, hcI]
          _ ≤ 2 * (2 * m + 1) + (2 * m + 1) * 2 := by nlinarith
          _ ≤ 12 * m := by omega
      exact (Finset.card_le_card hsub).trans hB
    calc ∑ p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m),
            (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
        ≤ ∑ _p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m), (1 / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((S.filter (fun p => max p.1.natAbs p.2.natAbs = m)).card : ℝ) * (1 / (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (m : ℝ)) * (1 / (m : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 12 := by field_simp [hmpos.ne']
  calc ∑ m ∈ Finset.Icc 1 M,
          ∑ p ∈ S.filter (fun p => max p.1.natAbs p.2.natAbs = m),
            (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
      ≤ ∑ _m ∈ Finset.Icc 1 M, (12 : ℝ) := Finset.sum_le_sum hshell
    _ = ((Finset.Icc 1 M).card : ℝ) * 12 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 12 * (M : ℝ) := by rw [Nat.card_Icc]; simp; ring

/-- Lattice point count in an annulus `A < gnorm z ≤ B` via `congruence_disk_card`. -/
lemma card_gBall_annulus_le (A B : ℕ) (hAB : A ≤ B) :
    (((gBall B).filter (fun z => A < gnorm z)).card : ℝ) ≤
      Real.pi * ((B : ℝ) - (A : ℝ)) + 20 * Real.sqrt (B : ℝ) + 58 := by
  have hsub : gBall A ⊆ gBall B := fun z hz => mem_gBall.2 ((mem_gBall.1 hz).trans hAB)
  have hfilt : (gBall B).filter (fun z => A < gnorm z) = gBall B \ gBall A := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gBall]
    omega
  rw [hfilt, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have h1 : |((gBall B).card : ℝ) - Real.pi * (B : ℝ)| ≤ 10 * Real.sqrt (B : ℝ) + 29 := by
    have hc := congruence_disk_card B (one_ne_zero : (1 : GaussianInt) ≠ 0) 0
    have hfilt1 : (gBall B).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall B := by
      ext z; simp
    rw [hfilt1, gnorm_one, Nat.cast_one, div_one, div_one] at hc
    exact hc
  have h2 : |((gBall A).card : ℝ) - Real.pi * (A : ℝ)| ≤ 10 * Real.sqrt (A : ℝ) + 29 := by
    have hc := congruence_disk_card A (one_ne_zero : (1 : GaussianInt) ≠ 0) 0
    have hfilt1 : (gBall A).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall A := by
      ext z; simp
    rw [hfilt1, gnorm_one, Nat.cast_one, div_one, div_one] at hc
    exact hc
  have hrt : Real.sqrt (A : ℝ) ≤ Real.sqrt (B : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hAB)
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, hrt]

/-! ### Part 1: Nonprincipal Characters `χ ≠ 1` (Any `k : ℤ`) via `D × D` Square Tiling -/

/-- `d ∣ (gnorm d : GaussianInt)` because `d * star d = gnorm d`. -/
lemma dvd_gnorm_gaussianInt (d : GaussianInt) : d ∣ ((gnorm d : ℕ) : GaussianInt) := by
  refine ⟨star d, ?_⟩
  apply Zsqrtd.ext
  · simp [gnorm_eq_int]; ring
  · simp; ring

/-- Periodicity of `gCharEval χ` by multiples of `gnorm d` in both coordinates. -/
lemma gCharEval_periodic_gnorm {d : GaussianInt} (χ : GaussianChar d) (z : GaussianInt) (u v : ℤ) :
    gCharEval χ ⟨z.re + u * (gnorm d : ℤ), z.im + v * (gnorm d : ℤ)⟩ = gCharEval χ z := by
  unfold gCharEval
  congr 1
  rw [gModMk_eq_iff]
  have hsub : (⟨z.re + u * (gnorm d : ℤ), z.im + v * (gnorm d : ℤ)⟩ : GaussianInt) - z =
      ((gnorm d : ℕ) : GaussianInt) * ⟨u, v⟩ := by
    apply Zsqrtd.ext <;> simp <;> ring
  rw [hsub]
  exact dvd_mul_of_dvd_left (dvd_gnorm_gaussianInt d) _

/-- Sum of a nonprincipal character `χ ≠ 1` over a complete `D × D` square (`D = gnorm d`) is `0`. -/
lemma sum_gCharEval_square_eq_zero {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (hχ : χ ≠ 1) (u v : ℤ) :
    ∑ a ∈ Finset.range (gnorm d), ∑ b ∈ Finset.range (gnorm d),
      gCharEval χ ⟨u * (gnorm d : ℤ) + (a : ℤ), v * (gnorm d : ℤ) + (b : ℤ)⟩ = 0 := by
  let D : ℕ := gnorm d
  have hDpos : 0 < D := (gnorm_pos_iff d).2 hd
  haveI : NeZero D := ⟨hDpos.ne'⟩
  let _ : Fintype (GMod d) := fintypeGMod hd
  -- Shift to [0, D) × [0, D) by periodicity
  have hshift : ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
        gCharEval χ ⟨u * (D : ℤ) + (a : ℤ), v * (D : ℤ) + (b : ℤ)⟩ =
      ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D, gCharEval χ ⟨(a : ℤ), (b : ℤ)⟩ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h := gCharEval_periodic_gnorm χ ⟨(a : ℤ), (b : ℤ)⟩ u v
    simpa only [add_comm] using h
  rw [hshift]
  -- Map ZMod D × ZMod D →+ GMod d
  let φ : ZMod D × ZMod D →+ GMod d :=
    { toFun := fun p => gModMk d ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩
      map_zero' := by
        show gModMk d ⟨((0 : ZMod D).val : ℤ), ((0 : ZMod D).val : ℤ)⟩ = 0
        simp only [ZMod.val_zero, Nat.cast_zero]
        exact map_zero (gModMk d)
      map_add' := fun p q => by
        rw [← map_add]
        rw [gModMk_eq_iff]
        have h1 : ((p.1 + q.1).val : ℤ) - ((p.1.val : ℤ) + (q.1.val : ℤ)) =
            -(((p.1.val + q.1.val) / D : ℕ) : ℤ) * (D : ℤ) := by
          have hv : (p.1 + q.1).val = (p.1.val + q.1.val) % D := ZMod.val_add p.1 q.1
          have hdm := Nat.div_add_mod (p.1.val + q.1.val) D
          have : ((p.1 + q.1).val : ℤ) + (D : ℤ) * (((p.1.val + q.1.val) / D : ℕ) : ℤ) =
              (p.1.val : ℤ) + (q.1.val : ℤ) := by exact_mod_cast (by omega)
          linarith
        have h2 : ((p.2 + q.2).val : ℤ) - ((p.2.val : ℤ) + (q.2.val : ℤ)) =
            -(((p.2.val + q.2.val) / D : ℕ) : ℤ) * (D : ℤ) := by
          have hv : (p.2 + q.2).val = (p.2.val + q.2.val) % D := ZMod.val_add p.2 q.2
          have hdm := Nat.div_add_mod (p.2.val + q.2.val) D
          have : ((p.2 + q.2).val : ℤ) + (D : ℤ) * (((p.2.val + q.2.val) / D : ℕ) : ℤ) =
              (p.2.val : ℤ) + (q.2.val : ℤ) := by exact_mod_cast (by omega)
          linarith
        have hsub : (⟨((p.1 + q.1).val : ℤ), ((p.2 + q.2).val : ℤ)⟩ : GaussianInt) -
            (⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ + ⟨(q.1.val : ℤ), (q.2.val : ℤ)⟩) =
            ((D : ℕ) : GaussianInt) *
              ⟨-(((p.1.val + q.1.val) / D : ℕ) : ℤ), -(((p.2.val + q.2.val) / D : ℕ) : ℤ)⟩ := by
          apply Zsqrtd.ext
          · change ((p.1 + q.1).val : ℤ) - ((p.1.val : ℤ) + (q.1.val : ℤ)) =
              (D : ℤ) * (-(((p.1.val + q.1.val) / D : ℕ) : ℤ)) + (-1) * 0 * (-(((p.2.val + q.2.val) / D : ℕ) : ℤ))
            linarith
          · change ((p.2 + q.2).val : ℤ) - ((p.2.val : ℤ) + (q.2.val : ℤ)) =
              (D : ℤ) * (-(((p.2.val + q.2.val) / D : ℕ) : ℤ)) + 0 * (-(((p.1.val + q.1.val) / D : ℕ) : ℤ))
            linarith
        change d ∣ (⟨((p.1 + q.1).val : ℤ), ((p.2 + q.2).val : ℤ)⟩ : GaussianInt) -
          (⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ + ⟨(q.1.val : ℤ), (q.2.val : ℤ)⟩)
        rw [hsub]
        exact dvd_mul_of_dvd_left (dvd_gnorm_gaussianInt d) _ }
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨z, rfl⟩ := gModMk_surjective d c
    refine ⟨((z.re : ZMod D), (z.im : ZMod D)), ?_⟩
    show gModMk d ⟨((z.re : ZMod D).val : ℤ), ((z.im : ZMod D).val : ℤ)⟩ = gModMk d z
    rw [gModMk_eq_iff]
    have h1 : (D : ℤ) ∣ (((z.re : ZMod D).val : ℤ) - z.re) := by
      have : ((((z.re : ZMod D).val : ℤ) - z.re : ℤ) : ZMod D) = 0 := by simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).1 this
    have h2 : (D : ℤ) ∣ (((z.im : ZMod D).val : ℤ) - z.im) := by
      have : ((((z.im : ZMod D).val : ℤ) - z.im : ℤ) : ZMod D) = 0 := by simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).1 this
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    have hsub : (⟨((z.re : ZMod D).val : ℤ), ((z.im : ZMod D).val : ℤ)⟩ : GaussianInt) - z =
        ((D : ℕ) : GaussianInt) * ⟨k1, k2⟩ := by
      apply Zsqrtd.ext
      · change ((z.re : ZMod D).val : ℤ) - z.re = (D : ℤ) * k1 + (-1) * 0 * k2
        linarith
      · change ((z.im : ZMod D).val : ℤ) - z.im = (D : ℤ) * k2 + 0 * k1
        linarith
    rw [hsub]
    exact dvd_mul_of_dvd_left (dvd_gnorm_gaussianInt d) _
  -- Rewrite sum over Finset.range D × Finset.range D as sum over ZMod D × ZMod D
  have hsum_zmod : ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D, gCharEval χ ⟨(a : ℤ), (b : ℤ)⟩ =
      ∑ p : ZMod D × ZMod D, χ (φ p) := by
    rw [Fintype.sum_prod_type]
    have hbij : ∀ f : ZMod D → ℂ, ∑ x : ZMod D, f x = ∑ a ∈ Finset.range D, f (a : ZMod D) := by
      intro f
      symm
      refine Finset.sum_nbij (fun a : ℕ => (a : ZMod D)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb heq
        have ha' : a < D := Finset.mem_range.1 ha
        have hb' : b < D := Finset.mem_range.1 hb
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro x _
        exact ⟨x.val, Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩
    rw [hbij]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hbij]
    refine Finset.sum_congr rfl fun b hb => ?_
    show gCharEval χ ⟨(a : ℤ), (b : ℤ)⟩ = χ (gModMk d ⟨((a : ZMod D).val : ℤ), ((b : ZMod D).val : ℤ)⟩)
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)]
    rfl
  rw [hsum_zmod]
  -- Group by fibers of φ; every fiber has size |(univ.filter (fun p => φ p = 0))|
  have hfib : ∑ p : ZMod D × ZMod D, χ (φ p) =
      ∑ c : GMod d, ∑ p ∈ Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = c), χ (φ p) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfib]
  let K0 := Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = 0)
  have hcard_eq : ∀ c : GMod d,
      (Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = c)).card = K0.card := by
    intro c
    obtain ⟨p0, rfl⟩ := hφ_surj c
    refine Finset.card_bij (fun p _ => p - p0) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_sub, hp', sub_self]⟩
    · intro p1 _ p2 _ heq; exact sub_left_inj.1 heq
    · intro q hq
      have hq' := (Finset.mem_filter.1 hq).2
      exact ⟨q + p0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_add, hq', zero_add]⟩, by simp⟩
  have hrew : ∑ c : GMod d, ∑ p ∈ Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = c), χ (φ p) =
      (K0.card : ℂ) * ∑ c : GMod d, χ c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : ∑ p ∈ Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = c), χ (φ p) =
        ∑ _p ∈ Finset.univ.filter (fun p : ZMod D × ZMod D => φ p = c), χ c :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard_eq c]
  rw [hrew, sum_gChar_apply_eq_zero_of_ne_one hd hχ, mul_zero]

set_option maxHeartbeats 800000 in
/-- 2D character sum bound for nonprincipal even `χ ≠ 1` and ANY angle frequency `k : ℤ`. -/
theorem norm_sum_gPrimaryBall_nonprincipal_angle_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (hχ : χ ≠ 1) (heven : IsEvenChar χ) (k : ℤ) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z‖ ≤
      1000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by
  let D : ℕ := gnorm d
  have hDpos : 0 < D := (gnorm_pos_iff d).2 hd
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false, not_and]
      intro hp hle; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp); omega
    simp [hemp]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hrtX : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hXR
  -- Small X ≤ 64 * D^2: trivial bound |gPrimaryBall X| ≤ 20 * X ≤ 160 * D * √X
  by_cases hsmall : (X : ℝ) ≤ (8 * (D : ℝ)) ^ 2
  · have htriv : ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z‖ ≤ 20 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul]
            exact mul_le_one₀ (norm_gCharEval_le_one hd χ z) (norm_nonneg _)
              (norm_gAngleChar_le_one k z)
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty hX1
    have hrt : Real.sqrt (X : ℝ) ≤ 8 * (D : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (D : ℝ))]
      exact Real.sqrt_le_sqrt hsmall
    have hXle : (X : ℝ) ≤ 8 * (D : ℝ) * Real.sqrt (X : ℝ) := by
      calc (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt hXR.le).symm
        _ ≤ (8 * (D : ℝ)) * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_right hrt hrtX.le
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
    calc ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z‖
        ≤ 20 * (X : ℝ) := htriv
      _ ≤ 20 * (8 * (D : ℝ) * Real.sqrt (X : ℝ)) := mul_le_mul_of_nonneg_left hXle (by norm_num)
      _ = 160 * (D : ℝ) * Real.sqrt (X : ℝ) := by ring
      _ ≤ 1000 * ((k.natAbs : ℝ) + 1) * (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith
  -- Main regime: 8 * D < √X
  push_neg at hsmall
  have h8D : 8 * (D : ℝ) < Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (D : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) hsmall
  -- Pass from gPrimaryBall X to gBallPos X (factor of 4)
  have h4eq : (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z =
      ∑ z ∈ gBallPos X, gCharEval χ z * gAngleChar k z := by
    symm
    rw [sum_gBallPos_eq_sum_units_primary]
    have hinner : ∀ u ∈ gUnits,
        ∑ a ∈ gPrimaryBall X, gCharEval χ (u * a) * gAngleChar k (u * a) =
        ∑ a ∈ gPrimaryBall X, gCharEval χ a * gAngleChar k a := by
      intro u hu
      have hu' := (mem_gUnits_iff u).1 hu
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [gCharEval_mul, isEvenChar_unit heven hu', one_mul,
        gAngleChar_mul, gAngleChar_unit k hu', one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_gUnits, nsmul_eq_mul]
    norm_num
  -- Partition gBallPos X by D × D grid squares (u, v) = (z.re / D, z.im / D)
  let R : ℝ := Real.sqrt (X : ℝ) / (D : ℝ)
  have hR8 : 8 < R := (lt_div_iff₀ hDR).2 h8D
  let M : ℕ := ⌊R⌋₊ + 1
  have hRM : R ≤ (M : ℝ) := by
    dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one R]
  have hMle : (M : ℝ) ≤ 2 * R := by
    dsimp [M]; push_cast
    have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
    linarith
  let Grid : Finset (ℤ × ℤ) :=
    Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  -- Interior grid squares: 2 ≤ √(u^2+v^2) and √(u^2+v^2) + 2 ≤ R
  let IntGrid : Finset (ℤ × ℤ) :=
    Grid.filter (fun p => 4 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (R - 2) ^ 2)
  let sqOf (p : ℤ × ℤ) : Finset GaussianInt :=
    (Finset.range D ×ˢ Finset.range D).image
      (fun ab => (⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩ : GaussianInt))
  have hsq_disj : Set.PairwiseDisjoint (IntGrid : Set (ℤ × ℤ)) sqOf := by
    intro p1 _ p2 _ hne
    change Disjoint (sqOf p1) (sqOf p2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.1 hz1 with ⟨ab1, hab1, heq1⟩
    rcases Finset.mem_image.1 hz2 with ⟨ab2, hab2, heq2⟩
    have h1 := Finset.mem_product.1 hab1
    have h2 := Finset.mem_product.1 hab2
    have ha1 : ab1.1 < D := Finset.mem_range.1 h1.1
    have hb1 : ab1.2 < D := Finset.mem_range.1 h1.2
    have ha2 : ab2.1 < D := Finset.mem_range.1 h2.1
    have hb2 : ab2.2 < D := Finset.mem_range.1 h2.2
    have hre : p1.1 * (D : ℤ) + (ab1.1 : ℤ) = p2.1 * (D : ℤ) + (ab2.1 : ℤ) := by
      have := congrArg Zsqrtd.re (heq1.trans heq2.symm); simpa using this
    have him : p1.2 * (D : ℤ) + (ab1.2 : ℤ) = p2.2 * (D : ℤ) + (ab2.2 : ℤ) := by
      have := congrArg Zsqrtd.im (heq1.trans heq2.symm); simpa using this
    have hp1 : p1.1 = p2.1 := by nlinarith
    have hp2 : p1.2 = p2.2 := by nlinarith
    exact hne (Prod.ext hp1 hp2)
  let IntPts : Finset GaussianInt := IntGrid.biUnion sqOf
  have hInt_sub : IntPts ⊆ gBallPos X := by
    intro z hz
    rcases Finset.mem_biUnion.1 hz with ⟨p, hp, hzp⟩
    rcases Finset.mem_filter.1 hp with ⟨_, hlo, hhi⟩
    rcases Finset.mem_image.1 hzp with ⟨ab, hab, rfl⟩
    have ha : (ab.1 : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 (Finset.mem_product.1 hab).1
    have hb : (ab.2 : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 (Finset.mem_product.1 hab).2
    let z0 : GaussianInt := ⟨p.1 * (D : ℤ), p.2 * (D : ℤ)⟩
    let z1 : GaussianInt := ⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩
    have hdiff_norm : ‖gToC z1 - gToC z0‖ ≤ Real.sqrt 2 * (D : ℝ) := by
      have hsq : ‖gToC z1 - gToC z0‖ ^ 2 ≤ (Real.sqrt 2 * (D : ℝ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im, z1, z0]
        push_cast
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have ha0 : (0 : ℝ) ≤ (ab.1 : ℝ) := Nat.cast_nonneg _
        have hb0 : (0 : ℝ) ≤ (ab.2 : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hz0_norm : ‖gToC z0‖ = (D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [norm_gToC_eq_sqrt]
      have hgn : (gnorm z0 : ℝ) = (D : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        rw [gnorm_eq_real]; dsimp [z0]; push_cast; ring
      rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
    have hlo_r : 2 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      have h4 : (2 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast hlo
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt h4
    have hhi_r : Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ R - 2 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R - 2)]
      exact Real.sqrt_le_sqrt hhi
    have hrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hne : z1 ≠ 0 := by
      intro h0
      have htri := norm_add_le (gToC z0 - gToC z1) (gToC z1)
      rw [sub_add_cancel, norm_sub_rev] at htri
      have hgz1 : ‖gToC z1‖ = 0 := by rw [h0, gToC_zero, norm_zero]
      rw [hgz1, add_zero] at htri
      have : 2 * (D : ℝ) ≤ Real.sqrt 2 * (D : ℝ) := by
        calc 2 * (D : ℝ) ≤ ‖gToC z0‖ := by rw [hz0_norm]; nlinarith
          _ ≤ ‖gToC z1 - gToC z0‖ := htri
          _ ≤ Real.sqrt 2 * (D : ℝ) := hdiff_norm
      nlinarith
    have hleX : gnorm z1 ≤ X := by
      have htri : ‖gToC z1‖ ≤ Real.sqrt (X : ℝ) := by
        calc ‖gToC z1‖ = ‖(gToC z1 - gToC z0) + gToC z0‖ := by ring_nf
          _ ≤ ‖gToC z1 - gToC z0‖ + ‖gToC z0‖ := norm_add_le _ _
          _ ≤ Real.sqrt 2 * (D : ℝ) + (D : ℝ) * (R - 2) := by
              rw [hz0_norm]; linarith [mul_le_mul_of_nonneg_left hhi_r hDR.le]
          _ ≤ 2 * (D : ℝ) + (D : ℝ) * (R - 2) := by nlinarith
          _ = (D : ℝ) * R := by ring
          _ = Real.sqrt (X : ℝ) := mul_div_cancel₀ _ hDR.ne'
      have hsq : (gnorm z1 : ℝ) ≤ (X : ℝ) := by
        rw [← norm_gToC_sq, ← Real.sq_sqrt hXR.le]
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact_mod_cast hsq
    exact mem_gBallPos.2 ⟨hne, hleX⟩
  -- Split sum over gBallPos X into IntPts + (gBallPos X \ IntPts)
  have hsplit : ∑ z ∈ gBallPos X, gCharEval χ z * gAngleChar k z =
      (∑ z ∈ IntPts, gCharEval χ z * gAngleChar k z) +
      (∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleChar k z) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hInt_sub]
  -- Bound 1: Interior squares via cancellation + Lipschitz
  have hInt_bd' : ‖∑ z ∈ IntPts, gCharEval χ z * gAngleChar k z‖ ≤
      400 * (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by
    rw [Finset.sum_biUnion hsq_disj]
    have hper_sq : ∀ p ∈ IntGrid,
        ‖∑ z ∈ sqOf p, gCharEval χ z * gAngleChar k z‖ ≤
          16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2 / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨_, hlo, _⟩
      let z0 : GaussianInt := ⟨p.1 * (D : ℤ), p.2 * (D : ℤ)⟩
      have hz0_ne : z0 ≠ 0 := by
        intro h0
        have h1 : p.1 * (D : ℤ) = 0 := congrArg Zsqrtd.re h0
        have h2 : p.2 * (D : ℤ) = 0 := congrArg Zsqrtd.im h0
        have hDne : (D : ℤ) ≠ 0 := by exact_mod_cast hDpos.ne'
        have hp1 : p.1 = 0 := (mul_eq_zero.1 h1).resolve_right hDne
        have hp2 : p.2 = 0 := (mul_eq_zero.1 h2).resolve_right hDne
        rw [hp1, hp2] at hlo; norm_num at hlo
      have hz0_norm : ‖gToC z0‖ = (D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        rw [norm_gToC_eq_sqrt]
        have hgn : (gnorm z0 : ℝ) = (D : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
          rw [gnorm_eq_real]; dsimp [z0]; push_cast; ring
        rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
      have hsq_sum : ∑ z ∈ sqOf p, gCharEval χ z * gAngleChar k z =
          ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
            gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
              (gAngleChar k ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ -
                gAngleChar k z0) := by
        have hinj : Set.InjOn
            (fun ab : ℕ × ℕ => (⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩ : GaussianInt))
            ((Finset.range D ×ˢ Finset.range D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro ab1 _ ab2 _ heq
          have h1 := congrArg Zsqrtd.re heq
          have h2 := congrArg Zsqrtd.im heq
          dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
        rw [Finset.sum_image hinj, Finset.sum_product]
        have hzero : ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
            gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ * gAngleChar k z0 = 0 := by
          simp_rw [← Finset.sum_mul]
          rw [sum_gCharEval_square_eq_zero hd hχ p.1 p.2, zero_mul]
        rw [← sub_zero (∑ a ∈ Finset.range D, _), ← hzero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsq_sum]
      calc ‖∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
              gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
                (gAngleChar k ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ -
                  gAngleChar k z0)‖
          ≤ ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
              ‖gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
                (gAngleChar k ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ -
                  gAngleChar k z0)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _a ∈ Finset.range D, ∑ _b ∈ Finset.range D,
              (16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            let z1 : GaussianInt := ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩
            have hz1_mem : z1 ∈ IntPts :=
              Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨(a, b),
                Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩⟩
            have hz1_ne : z1 ≠ 0 := (mem_gBallPos.1 (hInt_sub hz1_mem)).1
            rw [norm_mul]
            have hch : ‖gCharEval χ z1‖ ≤ 1 := norm_gCharEval_le_one hd χ z1
            have hdiff_norm : ‖gToC z0 - gToC z1‖ ≤ 2 * (D : ℝ) := by
              have ha' : (a : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 ha
              have hb' : (b : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 hb
              have hsq : ‖gToC z0 - gToC z1‖ ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im, z1, z0]
                push_cast
                have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
                have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
                nlinarith
              exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
            have hlip : ‖gAngleChar k z1 - gAngleChar k z0‖ ≤
                16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
              rw [norm_sub_rev]
              unfold gAngleChar
              rw [if_neg hz0_ne, if_neg hz1_ne]
              have h1 := angleChar_lipschitz k ((gToC_ne_zero_iff z0).2 hz0_ne)
                ((gToC_ne_zero_iff z1).2 hz1_ne)
              calc ‖(angleUnit (gToC z0)) ^ (4 * k) - (angleUnit (gToC z1)) ^ (4 * k)‖
                  ≤ 8 * (k.natAbs : ℝ) * ‖gToC z0 - gToC z1‖ / ‖gToC z0‖ := h1
                _ ≤ 8 * (k.natAbs : ℝ) * (2 * (D : ℝ)) /
                      ((D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
                    rw [hz0_norm]
                    exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)) (by positivity)
                _ = 16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
                    field_simp [hDR.ne']; ring
            exact (mul_le_of_le_one_left (norm_nonneg _) hch).trans hlip
        _ = (D : ℝ) ^ 2 * (16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = 16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2 / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by ring
    have hInt_sub_nz : IntGrid ⊆ Grid.filter (fun p => p ≠ (0, 0)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hG, hlo, _⟩
      refine Finset.mem_filter.2 ⟨hG, ?_⟩
      intro h0; rw [h0] at hlo; norm_num at hlo
    calc ‖∑ p ∈ IntGrid, ∑ z ∈ sqOf p, gCharEval χ z * gAngleChar k z‖
        ≤ ∑ p ∈ IntGrid, ‖∑ z ∈ sqOf p, gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ IntGrid,
            (16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2) *
              ((1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simpa [div_eq_mul_inv] using hper_sq p hp
      _ = (16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2) *
            ∑ p ∈ IntGrid, (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2) * (12 * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hInt_sub_nz (fun _ _ _ => by positivity)).trans
            (sum_inv_hypot_grid_le M)
      _ ≤ (16 * (k.natAbs : ℝ) * (D : ℝ) ^ 2) * (12 * (2 * R)) := by gcongr
      _ = 384 * (k.natAbs : ℝ) * (D : ℝ) * ((D : ℝ) * R) := by ring
      _ = 384 * (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by rw [mul_div_cancel₀ _ hDR.ne']
      _ ≤ 400 * (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by
          nlinarith [show 0 ≤ (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) by positivity]
  -- Bound 2: Remaining points gBallPos X \ IntPts lie in {gnorm ≤ (4*D)^2} ∪ {(√X - 4*D)^2 < gnorm ≤ X}
  let A_in : ℕ := 16 * D ^ 2
  let A_out : ℕ := ⌊(Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2⌋₊
  have hrem_sub : gBallPos X \ IntPts ⊆
      gBall A_in ∪ (gBall X).filter (fun z => A_out < gnorm z) := by
    intro z hz
    rcases Finset.mem_sdiff.1 hz with ⟨hzB, hzNot⟩
    have hzgn : gnorm z ≤ X := (mem_gBallPos.1 hzB).2
    by_cases hin : gnorm z ≤ A_in
    · exact Finset.mem_union_left _ (mem_gBall.2 hin)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.2 ⟨mem_gBall.2 hzgn, ?_⟩
      -- Show z's grid cell p = (z.re / D, z.im / D) fails IntGrid, hence ‖z‖ > √X - 4 D
      let u : ℤ := z.re / (D : ℤ)
      let v : ℤ := z.im / (D : ℤ)
      let a : ℕ := (z.re % (D : ℤ)).toNat
      let b : ℕ := (z.im % (D : ℤ)).toNat
      have hDz : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
      have ha_lt : a < D := by
        have h1 := Int.emod_lt_of_pos z.re hDz
        have h2 := Int.emod_nonneg z.re hDz.ne'
        omega
      have hb_lt : b < D := by
        have h1 := Int.emod_lt_of_pos z.im hDz
        have h2 := Int.emod_nonneg z.im hDz.ne'
        omega
      have hz_eq : z = ⟨u * (D : ℤ) + (a : ℤ), v * (D : ℤ) + (b : ℤ)⟩ := by
        have h1 := Int.emod_nonneg z.re hDz.ne'
        have h2 := Int.emod_nonneg z.im hDz.ne'
        have hr := Int.ediv_mul_add_emod z.re (D : ℤ)
        have hi := Int.ediv_mul_add_emod z.im (D : ℤ)
        apply Zsqrtd.ext
        · dsimp [u, a]; omega
        · dsimp [v, b]; omega
      have hnorm_z0_diff : ‖gToC z - gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩‖ ≤ 2 * (D : ℝ) := by
        have ha' : (a : ℝ) < (D : ℝ) := by exact_mod_cast ha_lt
        have hb' : (b : ℝ) < (D : ℝ) := by exact_mod_cast hb_lt
        have hsq : ‖gToC z - gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩‖ ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          conv_lhs => rw [hz_eq]
          simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im]
          push_cast
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      have hz_gt4D : 4 * (D : ℝ) < ‖gToC z‖ := by
        have h1 : (16 * (D : ℝ) ^ 2) < (gnorm z : ℝ) := by exact_mod_cast (show A_in < gnorm z by omega)
        rw [norm_gToC_eq_sqrt, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ))]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hz0_norm : ‖gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩‖ =
          (D : ℝ) * Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
        rw [norm_gToC_eq_sqrt]
        have hgn : (gnorm ⟨u * (D : ℤ), v * (D : ℤ)⟩ : ℝ) =
            (D : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
          rw [gnorm_eq_real]; push_cast; ring
        rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
      have hlo_uv : 4 ≤ u ^ 2 + v ^ 2 := by
        have htri := norm_add_le (gToC z - gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩)
          (gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩)
        rw [sub_add_cancel] at htri
        have hge2D : 2 * (D : ℝ) < (D : ℝ) * Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
          linarith [hnorm_z0_diff, hz_gt4D, hz0_norm]
        have hrt2 : (2 : ℝ) < Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by nlinarith
        have hsq : (4 : ℝ) < (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hrt2 (by norm_num) (by norm_num : 2 ≠ 0)
          rw [Real.sq_sqrt (by positivity)] at this
          linarith
        have h4 : (4 : ℤ) < u ^ 2 + v ^ 2 := by exact_mod_cast hsq
        omega
      have huM : -(M : ℤ) ≤ u ∧ u ≤ (M : ℤ) := by
        have h1 : (z.re : ℝ) ^ 2 ≤ (X : ℝ) := by
          have hgn : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at hgn; linarith [sq_nonneg (z.im : ℝ)]
        have habs : |(z.re : ℝ)| ≤ Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have hdiv_le : |(u : ℝ)| ≤ R + 1 := by
          have hzre : (z.re : ℝ) = (u : ℝ) * (D : ℝ) + (a : ℝ) := by
            have := congrArg Zsqrtd.re hz_eq; dsimp at this; exact_mod_cast this
          have ha' : (0 : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) < (D : ℝ) :=
            ⟨Nat.cast_nonneg _, by exact_mod_cast ha_lt⟩
          rw [abs_le] at habs ⊢
          constructor <;> nlinarith [mul_div_cancel₀ (Real.sqrt (X : ℝ)) hDR.ne']
        have hM1 : R + 1 ≤ (M : ℝ) + 1 := by linarith [hRM]
        -- Actually check u ≤ M directly: z.re / D ≤ ⌊√X / D⌋ ≤ M
        have hle1 : (u : ℝ) * (D : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hzre : (z.re : ℝ) = (u : ℝ) * (D : ℝ) + (a : ℝ) := by
            have := congrArg Zsqrtd.re hz_eq; dsimp at this; exact_mod_cast this
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          linarith [(abs_le.1 habs).2]
        have hle2 : -Real.sqrt (X : ℝ) - (D : ℝ) < (u : ℝ) * (D : ℝ) := by
          have hzre : (z.re : ℝ) = (u : ℝ) * (D : ℝ) + (a : ℝ) := by
            have := congrArg Zsqrtd.re hz_eq; dsimp at this; exact_mod_cast this
          have ha' : (a : ℝ) < (D : ℝ) := by exact_mod_cast ha_lt
          linarith [(abs_le.1 habs).1]
        have hu_le : (u : ℝ) ≤ R := (le_div_iff₀ hDR).2 hle1
        have hu_ge : -(R + 1) < (u : ℝ) := by
          have : -(R + 1) * (D : ℝ) = -Real.sqrt (X : ℝ) - (D : ℝ) := by
            dsimp [R]; field_simp [hDR.ne']; ring
          nlinarith
        have hM_def : (M : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by dsimp [M]; push_cast; rfl
        have hu_lt_M : (u : ℝ) ≤ (M : ℝ) := hu_le.trans hRM
        have hu_gt_M : -((M : ℝ) + 1) < (u : ℝ) := by linarith [hRM]
        have hu_ge_M : -(M : ℤ) ≤ u := by
          by_contra hlt; push_neg at hlt
          have h1' : (u : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast (show u ≤ -(M : ℤ) - 1 by omega)
          have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
          have hfl2 : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
          linarith
        exact ⟨hu_ge_M, by exact_mod_cast hu_lt_M⟩
      have hvM : -(M : ℤ) ≤ v ∧ v ≤ (M : ℤ) := by
        have h1 : (z.im : ℝ) ^ 2 ≤ (X : ℝ) := by
          have hgn : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at hgn; linarith [sq_nonneg (z.re : ℝ)]
        have habs : |(z.im : ℝ)| ≤ Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have hzim : (z.im : ℝ) = (v : ℝ) * (D : ℝ) + (b : ℝ) := by
          have := congrArg Zsqrtd.im hz_eq; dsimp at this; exact_mod_cast this
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
        have hb' : (b : ℝ) < (D : ℝ) := by exact_mod_cast hb_lt
        have hle1 : (v : ℝ) * (D : ℝ) ≤ Real.sqrt (X : ℝ) := by linarith [(abs_le.1 habs).2]
        have hle2 : -Real.sqrt (X : ℝ) - (D : ℝ) < (v : ℝ) * (D : ℝ) := by linarith [(abs_le.1 habs).1]
        have hv_le : (v : ℝ) ≤ R := (le_div_iff₀ hDR).2 hle1
        have hv_ge : -(R + 1) < (v : ℝ) := by
          have : -(R + 1) * (D : ℝ) = -Real.sqrt (X : ℝ) - (D : ℝ) := by
            dsimp [R]; field_simp [hDR.ne']; ring
          nlinarith
        have hM_def : (M : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by dsimp [M]; push_cast; rfl
        have hv_ge_M : -(M : ℤ) ≤ v := by
          by_contra hlt; push_neg at hlt
          have h1' : (v : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast (show v ≤ -(M : ℤ) - 1 by omega)
          have hfl2 : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
          linarith
        exact ⟨hv_ge_M, by exact_mod_cast (hv_le.trans hRM)⟩
      have hpG : (u, v) ∈ Grid :=
        Finset.mem_product.2 ⟨Finset.mem_Icc.2 huM, Finset.mem_Icc.2 hvM⟩
      have hp_not_Int : (u, v) ∉ IntGrid := by
        intro hpI
        apply hzNot
        refine Finset.mem_biUnion.2 ⟨(u, v), hpI, Finset.mem_image.2 ⟨(a, b),
          Finset.mem_product.2 ⟨Finset.mem_range.2 ha_lt, Finset.mem_range.2 hb_lt⟩, hz_eq.symm⟩⟩
      have hgt_uv : (R - 2) ^ 2 < (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
        by_contra hle; push_neg at hle
        exact hp_not_Int (Finset.mem_filter.2 ⟨hpG, hlo_uv, hle⟩)
      have hrt_uv : R - 2 < Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R - 2)]
        exact Real.sqrt_lt_sqrt (by positivity) hgt_uv
      have hz_gt : Real.sqrt (X : ℝ) - 4 * (D : ℝ) < ‖gToC z‖ := by
        have htri := norm_add_le (gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩ - gToC z) (gToC z)
        rw [sub_add_cancel, norm_sub_rev] at htri
        have h1 : (D : ℝ) * (R - 2) < ‖gToC ⟨u * (D : ℤ), v * (D : ℤ)⟩‖ := by
          rw [hz0_norm]; exact mul_lt_mul_of_pos_left hrt_uv hDR
        have h2 : (D : ℝ) * (R - 2) = Real.sqrt (X : ℝ) - 2 * (D : ℝ) := by
          dsimp [R]; field_simp [hDR.ne']
        linarith
      have hsq_z : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 < (gnorm z : ℝ) := by
        rw [← norm_gToC_sq z]
        exact pow_lt_pow_left₀ hz_gt (by linarith) (by norm_num : (2 : ℕ) ≠ 0)
      have hfl : (A_out : ℝ) ≤ (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 :=
        Nat.floor_le (sq_nonneg _)
      exact_mod_cast (lt_of_le_of_lt hfl hsq_z)
  have hRem_bd : ‖∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleChar k z‖ ≤
      1200 * (D : ℝ) * Real.sqrt (X : ℝ) := by
    have htriv : ‖∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleChar k z‖ ≤
        ((gBallPos X \ IntPts).card : ℝ) := by
      calc ‖∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleChar k z‖
          ≤ ∑ z ∈ gBallPos X \ IntPts, ‖gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gBallPos X \ IntPts, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul]
            exact mul_le_one₀ (norm_gCharEval_le_one hd χ z) (norm_nonneg _)
              (norm_gAngleChar_le_one k z)
        _ = ((gBallPos X \ IntPts).card : ℝ) := by simp
    have hcard_le : ((gBallPos X \ IntPts).card : ℝ) ≤
        ((gBall A_in).card : ℝ) + (((gBall X).filter (fun z => A_out < gnorm z)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hrem_sub).trans (Finset.card_union_le _ _)
    have hball_in : ((gBall A_in).card : ℝ) ≤ 110 * (D : ℝ) ^ 2 + 29 := by
      have hc := congruence_disk_card A_in (one_ne_zero : (1 : GaussianInt) ≠ 0) 0
      have hfilt1 : (gBall A_in).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall A_in := by
        ext z; simp
      rw [hfilt1, gnorm_one, Nat.cast_one, div_one, div_one] at hc
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hrt : Real.sqrt (A_in : ℝ) = 4 * (D : ℝ) := by
        have : (A_in : ℝ) = (4 * (D : ℝ)) ^ 2 := by dsimp [A_in]; push_cast; ring
        rw [this, Real.sqrt_sq (by positivity)]
      have h1 := (abs_le.1 hc).2
      rw [hrt] at h1
      have hAin : (A_in : ℝ) = 16 * (D : ℝ) ^ 2 := by dsimp [A_in]; push_cast; ring
      rw [hAin] at h1
      nlinarith [hD1]
    have hAout_le : A_out ≤ X := by
      have hle : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 ≤ (X : ℝ) := by
        nlinarith [Real.mul_self_sqrt hXR.le]
      exact Nat.floor_le_of_le (by exact_mod_cast hle)
    have hann := card_gBall_annulus_le A_out X hAout_le
    have hXAout : (X : ℝ) - (A_out : ℝ) ≤ 8 * (D : ℝ) * Real.sqrt (X : ℝ) + 1 := by
      have hfl : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 - 1 < (A_out : ℝ) := by
        linarith [Nat.lt_floor_add_one ((Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2)]
      nlinarith [Real.mul_self_sqrt hXR.le, sq_nonneg (4 * (D : ℝ))]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hXA_nn : (0 : ℝ) ≤ (X : ℝ) - (A_out : ℝ) := by
      have : (A_out : ℝ) ≤ (X : ℝ) := by exact_mod_cast hAout_le
      linarith
    have hDsq : (D : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith
    have h1le : (1 : ℝ) ≤ (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith
    have hrtX_le : Real.sqrt (X : ℝ) ≤ (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith
    nlinarith [htriv, hcard_le, hball_in, hann, hXAout, hDsq, h1le, hrtX_le, hpi, hpi0, hXA_nn]
  -- Combine both parts and divide by 4
  have h4norm : 4 * ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleChar k z‖ =
      ‖∑ z ∈ gBallPos X, gCharEval χ z * gAngleChar k z‖ := by
    rw [← h4eq, norm_mul]; norm_num
  have htot : ‖∑ z ∈ gBallPos X, gCharEval χ z * gAngleChar k z‖ ≤
      400 * (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) + 1200 * (D : ℝ) * Real.sqrt (X : ℝ) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hInt_bd' hRem_bd)
  nlinarith [show 0 ≤ (D : ℝ) * Real.sqrt (X : ℝ) by positivity,
    show 0 ≤ (k.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) by positivity]

/-! ### Part 2: Principal Character `χ = 1`, Nonzero Frequency `k ≠ 0` -/

/-- Rotation of `ℂ` by angle `θ` as a linear isometry equivalence. -/
def rotEquiv (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := Complex.exp ((θ : ℂ) * Complex.I) * w
  map_add' x y := mul_add _ x y
  map_smul' r x := by simp [Complex.real_smul]; ring
  invFun w := Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) * w
  left_inv w := by simp [← mul_assoc, ← Complex.exp_add]
  right_inv w := by simp [← mul_assoc, ← Complex.exp_add]
  norm_map' w := by dsimp; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Integral of `(w / ‖w‖)^(4*k)` over any origin-centered annulus `r₁ ≤ ‖w‖ ≤ r₂` vanishes for `k ≠ 0`. -/
lemma integral_angleChar_annulus_eq_zero {k : ℤ} (hk : k ≠ 0) {r₁ r₂ : ℝ} :
    ∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}, (angleUnit w) ^ (4 * k) = 0 := by
  let A : Set ℂ := {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}
  let θ : ℝ := Real.pi / (4 * (k : ℝ))
  let T : ℂ ≃ₗᵢ[ℝ] ℂ := rotEquiv θ
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hpre : T ⁻¹' A = A := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, T.norm_map]
  have hT_eq : ∀ w : ℂ, (angleUnit (T w)) ^ (4 * k) = -(angleUnit w) ^ (4 * k) := by
    intro w
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hTw : T w = ζ * w := rfl
    have hζ_unit : angleUnit ζ = ζ := by
      unfold angleUnit; rw [ite_eq_right hζ_ne, hζ_norm, Complex.ofReal_one, div_one]
    have hζ_pow : ζ ^ (4 * k) = -1 := by
      dsimp [ζ, θ]
      rw [← Complex.exp_int_mul]
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
      have harg : ((4 * k : ℤ) : ℂ) * (((Real.pi / (4 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp [hkC]
      rw [harg, Complex.exp_pi_mul_I]
    rw [hTw, angleUnit_mul, hζ_unit, mul_zpow, hζ_pow, neg_one_mul]
  have hI_eq : (∫ w in A, (angleUnit w) ^ (4 * k)) = -(∫ w in A, (angleUnit w) ^ (4 * k)) := by
    have h1 : ∫ w in T ⁻¹' A, (angleUnit (T w)) ^ (4 * k) = ∫ w in A, (angleUnit w) ^ (4 * k) :=
      hmp.setIntegral_preimage_emb T.toHomeomorph.isOpenEmbedding.measurableEmbedding
        (fun w => (angleUnit w) ^ (4 * k)) A
    rw [hpre] at h1
    calc ∫ w in A, (angleUnit w) ^ (4 * k)
        = ∫ w in A, (angleUnit (T w)) ^ (4 * k) := h1.symm
      _ = ∫ w in A, -(angleUnit w) ^ (4 * k) := by simp_rw [hT_eq]
      _ = -(∫ w in A, (angleUnit w) ^ (4 * k)) := integral_neg _
  have h2 : (2 : ℂ) * (∫ w in A, (angleUnit w) ^ (4 * k)) = 0 := by
    linear_combination hI_eq
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Unit square `[u, u+1) × [v, v+1)` in `ℂ`. -/
def unitSquareC (p : ℤ × ℤ) : Set ℂ :=
  Complex.equivRealProdLm.symm '' (Set.Ico (p.1 : ℝ) ((p.1 : ℝ) + 1) ×ˢ
    Set.Ico (p.2 : ℝ) ((p.2 : ℝ) + 1))

lemma mem_unitSquareC {p : ℤ × ℤ} {w : ℂ} :
    w ∈ unitSquareC p ↔
      (p.1 : ℝ) ≤ w.re ∧ w.re < (p.1 : ℝ) + 1 ∧ (p.2 : ℝ) ≤ w.im ∧ w.im < (p.2 : ℝ) + 1 := by
  unfold unitSquareC
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [Complex.equivRealProdLm_symm_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(w.re, w.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
    apply Complex.ext <;> simp

lemma measurableSet_unitSquareC (p : ℤ × ℤ) : MeasurableSet (unitSquareC p) := by
  have heq : unitSquareC p =
      Complex.equivRealProdCLM ⁻¹' (Set.Ico (p.1 : ℝ) ((p.1 : ℝ) + 1) ×ˢ
        Set.Ico (p.2 : ℝ) ((p.2 : ℝ) + 1)) := by
    ext w
    simp only [mem_unitSquareC, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
      Complex.equivRealProdCLM_apply]
    tauto
  rw [heq]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.equivRealProdCLM.continuous.measurable

lemma volume_unitSquareC (p : ℤ × ℤ) : volume (unitSquareC p) = 1 := by
  have heq : unitSquareC p =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ico (p.1 : ℝ) ((p.1 : ℝ) + 1) ×ˢ
        Set.Ico (p.2 : ℝ) ((p.2 : ℝ) + 1)) := by
    ext w
    simp only [mem_unitSquareC, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
      Complex.measurableEquivRealProd_apply]
    tauto
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

lemma pairwiseDisjoint_unitSquareC : Pairwise (Function.onFun Disjoint unitSquareC) := by
  intro p1 p2 hne
  change Disjoint (unitSquareC p1) (unitSquareC p2)
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rcases mem_unitSquareC.1 hw1 with ⟨h1l, h1u, h2l, h2u⟩
  rcases mem_unitSquareC.1 hw2 with ⟨h3l, h3u, h4l, h4u⟩
  have hp1 : p1.1 = p2.1 := by
    have : (p1.1 : ℤ) < p2.1 + 1 := by exact_mod_cast (show (p1.1 : ℝ) < (p2.1 : ℝ) + 1 by linarith)
    have : (p2.1 : ℤ) < p1.1 + 1 := by exact_mod_cast (show (p2.1 : ℝ) < (p1.1 : ℝ) + 1 by linarith)
    omega
  have hp2 : p1.2 = p2.2 := by
    have : (p1.2 : ℤ) < p2.2 + 1 := by exact_mod_cast (show (p1.2 : ℝ) < (p2.2 : ℝ) + 1 by linarith)
    have : (p2.2 : ℤ) < p1.2 + 1 := by exact_mod_cast (show (p2.2 : ℝ) < (p1.2 : ℝ) + 1 by linarith)
    omega
  exact hne (Prod.ext hp1 hp2)

set_option maxHeartbeats 800000 in
/-- 2D sum of `gAngleChar k z` over `gPrimaryBall X` (`d = 1`, `k ≠ 0`). -/
theorem norm_sum_gPrimaryBall_angle_le {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gAngleChar k z‖ ≤ 200 * ((k.natAbs : ℝ) + 1) * Real.sqrt (X : ℝ) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false, not_and]
      intro hp hle; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp); omega
    simp [hemp]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hrtX : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hXR
  by_cases hsmall : X ≤ 64
  · have htriv : ‖∑ z ∈ gPrimaryBall X, gAngleChar k z‖ ≤ 20 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, gAngleChar k z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖gAngleChar k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_gAngleChar_le_one k z
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty hX1
    have hrt : Real.sqrt (X : ℝ) ≤ 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall)
    have hXle : (X : ℝ) ≤ 8 * Real.sqrt (X : ℝ) := by
      calc (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt hXR.le).symm
        _ ≤ 8 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_right hrt hrtX.le
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
    nlinarith
  push_neg at hsmall
  have h8lt : (8 : ℝ) < Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hsmall)
  -- Pass to gBallPos X (factor 4)
  have h4eq : (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gAngleChar k z =
      ∑ z ∈ gBallPos X, gAngleChar k z := by
    symm
    rw [sum_gBallPos_eq_sum_units_primary]
    have hinner : ∀ u ∈ gUnits,
        ∑ a ∈ gPrimaryBall X, gAngleChar k (u * a) = ∑ a ∈ gPrimaryBall X, gAngleChar k a := by
      intro u hu
      refine Finset.sum_congr rfl fun a _ => by
        rw [gAngleChar_mul, gAngleChar_unit k ((mem_gUnits_iff u).1 hu), one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_gUnits, nsmul_eq_mul]
    norm_num
  let R : ℝ := Real.sqrt (X : ℝ)
  let M : ℕ := ⌊R⌋₊ + 1
  have hRM : R ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one R]
  have hMle : (M : ℝ) ≤ 2 * R := by
    dsimp [M]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ R)]
  let Grid : Finset (ℤ × ℤ) :=
    Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let IntGrid : Finset (ℤ × ℤ) :=
    Grid.filter (fun p => 4 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (R - 2) ^ 2)
  let IntPts : Finset GaussianInt := IntGrid.image (fun p => (⟨p.1, p.2⟩ : GaussianInt))
  let A : Set ℂ := {w : ℂ | (1 / 2 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  let U : Set ℂ := ⋃ p ∈ IntGrid, unitSquareC p
  let f : ℂ → ℂ := fun w => (angleUnit w) ^ (4 * k)
  have hmeas_U : MeasurableSet U :=
    Finset.measurableSet_biUnion IntGrid fun p _ => measurableSet_unitSquareC p
  have hmeas_A : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hf_meas : Measurable f := by
    have ha : Measurable angleUnit := by
      unfold angleUnit
      refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
      exact measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
    exact ha.pow_const (4 * k)
  have hf_norm_le : ∀ w : ℂ, ‖f w‖ ≤ 1 := fun w => by
    dsimp [f]
    by_cases hw : w = 0
    · simp only [angleUnit, if_pos hw, zero_zpow _ (by omega : 4 * k ≠ 0), norm_zero]; norm_num
    · rw [norm_zpow, norm_angleUnit_of_ne_zero hw, one_zpow]
  have hvol_A_lt : volume A < ⊤ := by
    have hsub : A ⊆ Metric.closedBall (0 : ℂ) R := fun w hw => by
      simp only [Metric.mem_closedBall, dist_zero_right]; exact hw.2
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have hf_int_A : IntegrableOn f A := by
    refine IntegrableOn.of_bound hvol_A_lt hf_meas.aestronglyMeasurable.restrict 1 ?_
    filter_upwards with w; exact hf_norm_le w
  have hU_sub_A : U ⊆ A := by
    intro w hw
    rcases Set.mem_iUnion₂.1 hw with ⟨p, hp, hwp⟩
    rcases Finset.mem_filter.1 hp with ⟨_, hlo, hhi⟩
    rcases mem_unitSquareC.1 hwp with ⟨h1l, h1u, h2l, h2u⟩
    let w0 : ℂ := gToC ⟨p.1, p.2⟩
    have hdiff : ‖w - w0‖ ≤ Real.sqrt 2 := by
      have hsq : ‖w - w0‖ ^ 2 ≤ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, w0, gToC_re, gToC_im]
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    have hw0_norm : ‖w0‖ = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      dsimp [w0]; rw [norm_gToC_eq_sqrt, gnorm_eq_real]
    have hlo_r : 2 ≤ ‖w0‖ := by
      rw [hw0_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
    have hhi_r : ‖w0‖ ≤ R - 2 := by
      rw [hw0_norm, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R - 2)]
      exact Real.sqrt_le_sqrt hhi
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have htri1 := norm_add_le (w0 - w) w
    rw [sub_add_cancel, norm_sub_rev] at htri1
    have htri2 := norm_add_le (w - w0) w0
    rw [sub_add_cancel] at htri2
    exact ⟨by linarith, by linarith⟩
  -- Integral over U equals - Integral over A \ U (since Integral over A = 0)
  have hint_A_zero : ∫ w in A, f w = 0 := integral_angleChar_annulus_eq_zero hk
  have hint_U_eq : ∫ w in U, f w = -(∫ w in A \ U, f w) := by
    have hsplit : ∫ w in A, f w = (∫ w in U, f w) + (∫ w in A \ U, f w) := by
      have hUeq : U ∪ (A \ U) = A := Set.union_sdiff_cancel hU_sub_A
      conv_lhs => rw [← hUeq]
      exact setIntegral_union disjoint_sdiff_self_right (hmeas_A.diff hmeas_U)
        (hf_int_A.mono_set hU_sub_A) (hf_int_A.mono_set Set.sdiff_subset)
    linear_combination hsplit.symm.trans hint_A_zero
  -- Bound volume (A \ U) via covering by bad unit squares
  let A_out : ℕ := ⌊(R - 2) ^ 2⌋₊
  let B_out : ℕ := ⌈(R + 3) ^ 2⌉₊
  let BadPts : Finset GaussianInt :=
    gBall 16 ∪ (gBall B_out).filter (fun z => A_out < gnorm z)
  have hAU_cover : A \ U ⊆ ⋃ z ∈ BadPts, unitSquareC (z.re, z.im) := by
    intro w hw
    rcases hw with ⟨hwA, hwNotU⟩
    let u : ℤ := ⌊w.re⌋
    let v : ℤ := ⌊w.im⌋
    have hwu : w ∈ unitSquareC (u, v) := by
      rw [mem_unitSquareC]
      exact ⟨Int.floor_le w.re, Int.lt_floor_add_one w.re,
        Int.floor_le w.im, Int.lt_floor_add_one w.im⟩
    let z : GaussianInt := ⟨u, v⟩
    have hdiff : ‖gToC z - w‖ ≤ 2 := by
      have h1 := Int.floor_le w.re
      have h2 := Int.lt_floor_add_one w.re
      have h3 := Int.floor_le w.im
      have h4 := Int.lt_floor_add_one w.im
      have hsq : ‖gToC z - w‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, z, gToC_re, gToC_im]
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) hsq
    have hz_norm_le : ‖gToC z‖ ≤ R + 2 := by
      have htri := norm_add_le (gToC z - w) w
      rw [sub_add_cancel] at htri
      linarith [hwA.2]
    have hz_gn_le : gnorm z ≤ B_out := by
      have h1 : (gnorm z : ℝ) ≤ (R + 3) ^ 2 := by
        rw [← norm_gToC_sq]
        have : ‖gToC z‖ ≤ R + 3 := by linarith
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have h2 : (gnorm z : ℝ) ≤ (B_out : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hBad : z ∈ BadPts := by
      by_cases hlo : u ^ 2 + v ^ 2 < 4
      · apply Finset.mem_union_left
        rw [mem_gBall]
        have hgn : (gnorm z : ℤ) = u ^ 2 + v ^ 2 := gnorm_eq_int z
        omega
      · push_neg at hlo
        apply Finset.mem_union_right
        refine Finset.mem_filter.2 ⟨mem_gBall.2 hz_gn_le, ?_⟩
        -- Since w ∉ U, (u, v) ∉ IntGrid; check (u, v) ∈ Grid so (R - 2)^2 < u^2 + v^2
        have huv_grid : (u, v) ∈ Grid := by
          have hwre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hwA.2
          have hwim : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hwA.2
          have hu_le : (u : ℝ) ≤ R := (Int.floor_le w.re).trans (abs_le.1 hwre).2
          have hu_ge : -(R + 1) < (u : ℝ) := by linarith [(abs_le.1 hwre).1, Int.lt_floor_add_one w.re]
          have hv_le : (v : ℝ) ≤ R := (Int.floor_le w.im).trans (abs_le.1 hwim).2
          have hv_ge : -(R + 1) < (v : ℝ) := by linarith [(abs_le.1 hwim).1, Int.lt_floor_add_one w.im]
          have hM_def : (M : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by dsimp [M]; push_cast; rfl
          have hfl2 : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
          have hu_geM : -(M : ℤ) ≤ u := by
            by_contra hlt; push_neg at hlt
            have : (u : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast (show u ≤ -(M : ℤ) - 1 by omega)
            linarith
          have hv_geM : -(M : ℤ) ≤ v := by
            by_contra hlt; push_neg at hlt
            have : (v : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast (show v ≤ -(M : ℤ) - 1 by omega)
            linarith
          exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hu_geM, by exact_mod_cast (hu_le.trans hRM)⟩,
            Finset.mem_Icc.2 ⟨hv_geM, by exact_mod_cast (hv_le.trans hRM)⟩⟩
        have hnotInt : (u, v) ∉ IntGrid := fun hmem =>
          hwNotU (Set.mem_iUnion₂.2 ⟨(u, v), hmem, hwu⟩)
        have hgt : (R - 2) ^ 2 < (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
          by_contra hle; push_neg at hle
          exact hnotInt (Finset.mem_filter.2 ⟨huv_grid, hlo, hle⟩)
        have hfl : (A_out : ℝ) ≤ (R - 2) ^ 2 := Nat.floor_le (sq_nonneg _)
        have hgn : (gnorm z : ℝ) = (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := gnorm_eq_real z
        exact_mod_cast (lt_of_le_of_lt hfl (hgn.symm ▸ hgt))
    exact Set.mem_iUnion₂.2 ⟨z, hBad, hwu⟩
  have hBad_card : (BadPts.card : ℝ) ≤ 100 * R := by
    have hcard_u : (BadPts.card : ℝ) ≤
        ((gBall 16).card : ℝ) + (((gBall B_out).filter (fun z => A_out < gnorm z)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hball16 : ((gBall 16).card : ℝ) ≤ 133 := by
      have hc := congruence_disk_card 16 (one_ne_zero : (1 : GaussianInt) ≠ 0) 0
      have hfilt1 : (gBall 16).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall 16 := by
        ext z; simp
      rw [hfilt1, gnorm_one, Nat.cast_one, div_one, div_one] at hc
      have hrt : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 := (abs_le.1 hc).2
      rw [show ((16 : ℕ) : ℝ) = 16 by norm_num, hrt] at h1
      linarith [Real.pi_lt_four]
    have hAB : A_out ≤ B_out := by
      have h1 : (A_out : ℝ) ≤ (R - 2) ^ 2 := Nat.floor_le (sq_nonneg _)
      have h2 : (R - 2) ^ 2 ≤ (R + 3) ^ 2 := by nlinarith
      have h3 : (R + 3) ^ 2 ≤ (B_out : ℝ) := Nat.le_ceil _
      exact_mod_cast (h1.trans (h2.trans h3))
    have hann := card_gBall_annulus_le A_out B_out hAB
    have hdiff_BA : (B_out : ℝ) - (A_out : ℝ) ≤ 10 * R + 7 := by
      have h1 : (B_out : ℝ) < (R + 3) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      have h2 : (R - 2) ^ 2 - 1 < (A_out : ℝ) := by linarith [Nat.lt_floor_add_one ((R - 2) ^ 2)]
      nlinarith
    have hrt_B : Real.sqrt (B_out : ℝ) ≤ R + 4 := by
      have h1 : (B_out : ℝ) ≤ (R + 4) ^ 2 := by
        have := Nat.ceil_lt_add_one (sq_nonneg (R + 3))
        nlinarith
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R + 4)]
      exact Real.sqrt_le_sqrt h1
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hBA_nn : (0 : ℝ) ≤ (B_out : ℝ) - (A_out : ℝ) := by
      have : (A_out : ℝ) ≤ (B_out : ℝ) := by exact_mod_cast hAB
      linarith
    nlinarith [h8lt, hpi, hpi0, hBA_nn]
  have hint_U_bd : ‖∫ w in U, f w‖ ≤ 100 * R := by
    rw [hint_U_eq, norm_neg]
    have hvol_AU : volume (A \ U) ≤ ENNReal.ofReal (BadPts.card : ℝ) := by
      calc volume (A \ U)
          ≤ volume (⋃ z ∈ BadPts, unitSquareC (z.re, z.im)) := measure_mono hAU_cover
        _ ≤ ∑ z ∈ BadPts, volume (unitSquareC (z.re, z.im)) := measure_biUnion_finset_le _ _
        _ = ∑ _z ∈ BadPts, (1 : ENNReal) := by
            refine Finset.sum_congr rfl fun z _ => volume_unitSquareC (z.re, z.im)
        _ = (BadPts.card : ENNReal) := by simp
        _ = ENNReal.ofReal (BadPts.card : ℝ) := (ENNReal.ofReal_natCast _).symm
    have hbd : ‖∫ w in A \ U, f w‖ ≤ 1 * (volume (A \ U)).toReal := by
      have h := norm_setIntegral_le_of_norm_le_const (hs := lt_of_le_of_lt (measure_mono (show A \ U ⊆ A from Set.sdiff_subset)) hvol_A_lt)
        (C := 1) (f := f) (fun w _ => hf_norm_le w)
      rw [Measure.real_def] at h
      simpa [mul_comm] using h
    have htr : (volume (A \ U)).toReal ≤ (BadPts.card : ℝ) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_AU
      rwa [ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at h
    linarith
  -- Compare discrete sum over IntPts with ∫ w in U, f w
  have hint_U_sum : ∫ w in U, f w = ∑ p ∈ IntGrid, ∫ w in unitSquareC p, f w := by
    refine integral_biUnion_finset IntGrid (fun p _ => measurableSet_unitSquareC p)
      (fun p1 _ p2 _ hne => pairwiseDisjoint_unitSquareC hne)
      (fun p hp => hf_int_A.mono_set (fun w hw => hU_sub_A (Set.mem_iUnion₂.2 ⟨p, hp, hw⟩)))
  have hInt_sub : IntPts ⊆ gBallPos X := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨_, hlo, hhi⟩
    have hne : (⟨p.1, p.2⟩ : GaussianInt) ≠ 0 := by
      intro h0
      have h1 : p.1 = 0 := congrArg Zsqrtd.re h0
      have h2 : p.2 = 0 := congrArg Zsqrtd.im h0
      rw [h1, h2] at hlo; norm_num at hlo
    have hle : gnorm ⟨p.1, p.2⟩ ≤ X := by
      have h1 : (gnorm ⟨p.1, p.2⟩ : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := gnorm_eq_real _
      have h2 : (R - 2) ^ 2 ≤ (X : ℝ) := by
        have : R ^ 2 = (X : ℝ) := Real.sq_sqrt hXR.le
        nlinarith
      exact_mod_cast (h1.symm ▸ hhi.trans h2)
    exact mem_gBallPos.2 ⟨hne, hle⟩
  have hInt_sum_eq : ∑ z ∈ IntPts, gAngleChar k z =
      ∑ p ∈ IntGrid, gAngleChar k ⟨p.1, p.2⟩ := by
    refine Finset.sum_image fun p1 _ p2 _ heq => ?_
    exact Prod.ext (congrArg Zsqrtd.re heq) (congrArg Zsqrtd.im heq)
  have hdiff_Int : ‖(∑ z ∈ IntPts, gAngleChar k z) - ∫ w in U, f w‖ ≤
      384 * (k.natAbs : ℝ) * R := by
    rw [hInt_sum_eq, hint_U_sum, ← Finset.sum_sub_distrib]
    have hper : ∀ p ∈ IntGrid,
        ‖gAngleChar k ⟨p.1, p.2⟩ - ∫ w in unitSquareC p, f w‖ ≤
          16 * (k.natAbs : ℝ) * ((1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨_, hlo, _⟩
      let z0 : GaussianInt := ⟨p.1, p.2⟩
      have hz0_ne : z0 ≠ 0 := by
        intro h0
        have h1 : p.1 = 0 := congrArg Zsqrtd.re h0
        have h2 : p.2 = 0 := congrArg Zsqrtd.im h0
        rw [h1, h2] at hlo; norm_num at hlo
      have hconst : ∫ _w in unitSquareC p, gAngleChar k z0 = gAngleChar k z0 := by
        rw [setIntegral_const, Measure.real_def, volume_unitSquareC p, ENNReal.toReal_one, one_smul]
      have hsub_eq : gAngleChar k z0 - ∫ w in unitSquareC p, f w =
          ∫ w in unitSquareC p, (gAngleChar k z0 - f w) := by
        conv_lhs => rw [← hconst]
        rw [← integral_sub (integrableOn_const (hs := by rw [volume_unitSquareC]; exact ENNReal.one_ne_top))
          (hf_int_A.mono_set (fun w hw => hU_sub_A (Set.mem_iUnion₂.2 ⟨p, hp, hw⟩)))]
      rw [hsub_eq]
      have hpt : ∀ w ∈ unitSquareC p,
          ‖gAngleChar k z0 - f w‖ ≤ 16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        intro w hw
        have hwA : w ∈ A := hU_sub_A (Set.mem_iUnion₂.2 ⟨p, hp, hw⟩)
        have hw_ne : w ≠ 0 := norm_pos_iff.1 (by linarith [hwA.1])
        rcases mem_unitSquareC.1 hw with ⟨h1l, h1u, h2l, h2u⟩
        have hdiff_w : ‖gToC z0 - w‖ ≤ 2 := by
          have hsq : ‖gToC z0 - w‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, z0, gToC_re, gToC_im]
            nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) hsq
        have hw0_norm : ‖gToC z0‖ = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
          rw [norm_gToC_eq_sqrt, gnorm_eq_real]
        unfold gAngleChar
        rw [if_neg hz0_ne]
        have hlip := angleChar_lipschitz k ((gToC_ne_zero_iff z0).2 hz0_ne) hw_ne
        calc ‖(angleUnit (gToC z0)) ^ (4 * k) - f w‖
            ≤ 8 * (k.natAbs : ℝ) * ‖gToC z0 - w‖ / ‖gToC z0‖ := hlip
          _ ≤ 8 * (k.natAbs : ℝ) * 2 / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
              rw [hw0_norm]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiff_w (by positivity)) (Real.sqrt_nonneg _)
          _ = 16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by ring
      have hbd := norm_setIntegral_le_of_norm_le_const
        (hs := by rw [volume_unitSquareC]; exact ENNReal.one_lt_top)
        (C := 16 * (k.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) hpt
      rw [Measure.real_def, volume_unitSquareC p, ENNReal.toReal_one, mul_one] at hbd
      simpa [div_eq_mul_inv] using hbd
    have hInt_sub_nz : IntGrid ⊆ Grid.filter (fun p => p ≠ (0, 0)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hG, hlo, _⟩
      refine Finset.mem_filter.2 ⟨hG, ?_⟩
      intro h0; rw [h0] at hlo; norm_num at hlo
    calc ‖∑ p ∈ IntGrid, (gAngleChar k ⟨p.1, p.2⟩ - ∫ w in unitSquareC p, f w)‖
        ≤ ∑ p ∈ IntGrid, ‖gAngleChar k ⟨p.1, p.2⟩ - ∫ w in unitSquareC p, f w‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ IntGrid,
            16 * (k.natAbs : ℝ) * ((1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
          Finset.sum_le_sum hper
      _ = 16 * (k.natAbs : ℝ) *
            ∑ p ∈ IntGrid, (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 16 * (k.natAbs : ℝ) * (12 * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hInt_sub_nz (fun _ _ _ => by positivity)).trans
            (sum_inv_hypot_grid_le M)
      _ ≤ 16 * (k.natAbs : ℝ) * (12 * (2 * R)) := by gcongr
      _ = 384 * (k.natAbs : ℝ) * R := by ring
  -- Remaining discrete points gBallPos X \ IntPts ⊆ BadPts
  have hrem_sub : gBallPos X \ IntPts ⊆ BadPts := by
    intro z hz
    rcases Finset.mem_sdiff.1 hz with ⟨hzB, hzNot⟩
    have hzgn : gnorm z ≤ X := (mem_gBallPos.1 hzB).2
    have hz_B : gnorm z ≤ B_out := by
      have h1 : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
      have h2 : (X : ℝ) ≤ (R + 3) ^ 2 := by
        have : R ^ 2 = (X : ℝ) := Real.sq_sqrt hXR.le; nlinarith
      exact_mod_cast (h1.trans (h2.trans (Nat.le_ceil _)))
    by_cases hlo : z.re ^ 2 + z.im ^ 2 < 4
    · apply Finset.mem_union_left
      rw [mem_gBall]; have := gnorm_eq_int z; omega
    · push_neg at hlo
      apply Finset.mem_union_right
      refine Finset.mem_filter.2 ⟨mem_gBall.2 hz_B, ?_⟩
      have hz_grid : (z.re, z.im) ∈ Grid := by
        have h1 : (z.re : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at this; linarith [sq_nonneg (z.im : ℝ)]
        have h2 : (z.im : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at this; linarith [sq_nonneg (z.re : ℝ)]
        have hre : |(z.re : ℝ)| ≤ R := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have him : |(z.im : ℝ)| ≤ R := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
        refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
        · exact_mod_cast (show -(M : ℝ) ≤ (z.re : ℝ) by linarith [(abs_le.1 hre).1, hRM])
        · exact_mod_cast (show (z.re : ℝ) ≤ (M : ℝ) by linarith [(abs_le.1 hre).2, hRM])
        · exact_mod_cast (show -(M : ℝ) ≤ (z.im : ℝ) by linarith [(abs_le.1 him).1, hRM])
        · exact_mod_cast (show (z.im : ℝ) ≤ (M : ℝ) by linarith [(abs_le.1 him).2, hRM])
      have hnotInt : (z.re, z.im) ∉ IntGrid := fun hmem =>
        hzNot (Finset.mem_image.2 ⟨(z.re, z.im), hmem, rfl⟩)
      have hgt : (R - 2) ^ 2 < (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
        by_contra hle; push_neg at hle
        exact hnotInt (Finset.mem_filter.2 ⟨hz_grid, hlo, hle⟩)
      have hfl : (A_out : ℝ) ≤ (R - 2) ^ 2 := Nat.floor_le (sq_nonneg _)
      have hgn : (gnorm z : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := gnorm_eq_real z
      exact_mod_cast (lt_of_le_of_lt hfl (hgn.symm ▸ hgt))
  have hRem_bd : ‖∑ z ∈ gBallPos X \ IntPts, gAngleChar k z‖ ≤ 100 * R := by
    calc ‖∑ z ∈ gBallPos X \ IntPts, gAngleChar k z‖
        ≤ ∑ z ∈ gBallPos X \ IntPts, ‖gAngleChar k z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ gBallPos X \ IntPts, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_gAngleChar_le_one k z
      _ = ((gBallPos X \ IntPts).card : ℝ) := by simp
      _ ≤ (BadPts.card : ℝ) := by exact_mod_cast Finset.card_le_card hrem_sub
      _ ≤ 100 * R := hBad_card
  -- Combine everything and divide by 4
  have hsplit : ∑ z ∈ gBallPos X, gAngleChar k z =
      ((∑ z ∈ IntPts, gAngleChar k z) - ∫ w in U, f w) +
      (∫ w in U, f w) +
      (∑ z ∈ gBallPos X \ IntPts, gAngleChar k z) := by
    have h1 : ∑ z ∈ gBallPos X, gAngleChar k z =
        (∑ z ∈ IntPts, gAngleChar k z) + (∑ z ∈ gBallPos X \ IntPts, gAngleChar k z) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hInt_sub]
    rw [h1]; ring
  have h4norm : 4 * ‖∑ z ∈ gPrimaryBall X, gAngleChar k z‖ =
      ‖∑ z ∈ gBallPos X, gAngleChar k z‖ := by
    rw [← h4eq, norm_mul]; norm_num
  have htot : ‖∑ z ∈ gBallPos X, gAngleChar k z‖ ≤ 384 * (k.natAbs : ℝ) * R + 100 * R + 100 * R := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdiff_Int hint_U_bd)) hRem_bd)
  nlinarith [hrtX.le, show 0 ≤ (k.natAbs : ℝ) * R by positivity]

/-! ### Part 3: Unified Grossencharacter Partial-Sum Bound -/

/-- Grossencharacter Dirichlet coefficient `a_{χ, k}(n) = ∑_{z ∈ gPrimaryNormSet n} χ(z) * (z/‖z‖)^{4k}`. -/
def gGrossenDirCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, gCharEval χ z * gAngleChar k z

/-- Partial sum `∑_{z ∈ gPrimaryBall N} χ(z) * (z/‖z‖)^{4k}`. -/
def gGrossenDirSum {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (N : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryBall N, gCharEval χ z * gAngleChar k z

lemma gGrossenDirCoeff_zero {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    gGrossenDirCoeff χ k 0 = 0 := by
  simp [gGrossenDirCoeff, gPrimaryNormSet_zero]

lemma gGrossenDirCoeff_one {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    gGrossenDirCoeff χ k 1 = 1 := by
  simp [gGrossenDirCoeff, gPrimaryNormSet_one, gCharEval_one, gAngleChar_one]

lemma gGrossenDirSum_eq_sum_coeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (N : ℕ) :
    gGrossenDirSum χ k N = ∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n :=
  sum_gPrimaryBall_eq_sum_norm N (fun z => gCharEval χ z * gAngleChar k z)

lemma norm_gGrossenDirCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ) (n : ℕ) :
    ‖gGrossenDirCoeff χ k n‖ ≤ (gRepCount n : ℝ) := by
  unfold gGrossenDirCoeff gRepCount
  calc ‖∑ z ∈ gPrimaryNormSet n, gCharEval χ z * gAngleChar k z‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul]
        exact mul_le_one₀ (norm_gCharEval_le_one hd χ z) (norm_nonneg _) (norm_gAngleChar_le_one k z)
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp

/-- Möbius inversion identity for the principal character `1_d` twisted by `gAngleChar k`. -/
lemma gGrossenDirSum_one_eq_sum_gDivisors {d : GaussianInt} (hd : d ≠ 0) (k : ℤ) (X : ℕ) :
    gGrossenDirSum (1 : GaussianChar d) k X =
      ∑ e ∈ gDivisors d, (gMu e : ℂ) * gAngleChar k e *
        ∑ w ∈ gPrimaryBall (X / gnorm e), gAngleChar k w := by
  unfold gGrossenDirSum
  have hchar : ∀ z ∈ gPrimaryBall X,
      gCharEval (1 : GaussianChar d) z =
        ∑ e ∈ gDivisors d, if e ∣ z then (gMu e : ℂ) else 0 := by
    intro z hz
    have hzp := (mem_gPrimaryBall.1 hz).1
    have hgcd_ne : EuclideanDomain.gcd z d ≠ 0 := fun h0 =>
      hd (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right z d))
    have hfilt : (gDivisors d).filter (fun e => e ∣ z) = gDivisors (EuclideanDomain.gcd z d) := by
      ext e
      simp only [Finset.mem_filter, mem_gDivisors]
      exact ⟨fun ⟨⟨_, hep, hed⟩, hez⟩ => ⟨hgcd_ne, hep, EuclideanDomain.dvd_gcd hez hed⟩,
             fun ⟨_, hep, heg⟩ => ⟨⟨hd, hep, dvd_trans heg (EuclideanDomain.gcd_dvd_right z d)⟩,
               dvd_trans heg (EuclideanDomain.gcd_dvd_left z d)⟩⟩
    rw [← Finset.sum_filter, hfilt]
    have hmu := sum_gDivisors_gMu hgcd_ne
    have hmuC : ∑ e ∈ gDivisors (EuclideanDomain.gcd z d), (gMu e : ℂ) =
        if IsUnit (EuclideanDomain.gcd z d) then 1 else 0 := by
      have : ((∑ e ∈ gDivisors (EuclideanDomain.gcd z d), gMu e : ℤ) : ℂ) =
          ((if IsUnit (EuclideanDomain.gcd z d) then (1 : ℤ) else 0 : ℤ) : ℂ) :=
        congrArg Int.cast hmu
      simpa using this
    rw [hmuC]
    have hcop_iff : IsUnit (EuclideanDomain.gcd z d) ↔ IsCoprime z d := by
      constructor
      · intro hu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab z d
        rcases hu with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA z d * u.inv, EuclideanDomain.gcdB z d * u.inv, ?_⟩
        calc EuclideanDomain.gcdA z d * u.inv * z + EuclideanDomain.gcdB z d * u.inv * d
            = (z * EuclideanDomain.gcdA z d + d * EuclideanDomain.gcdB z d) * u.inv := by ring
          _ = EuclideanDomain.gcd z d * u.inv := by rw [← hbez]
          _ = u.val * u.inv := by rw [hu]
          _ = 1 := u.val_inv
      · rintro ⟨a, b, hab⟩
        exact isUnit_of_dvd_one ⟨a * (z / EuclideanDomain.gcd z d) +
          b * (d / EuclideanDomain.gcd z d), by
          have hz1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_left z d)
          have hd1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_right z d)
          calc 1 = a * z + b * d := hab.symm
            _ = a * (EuclideanDomain.gcd z d * (z / EuclideanDomain.gcd z d)) +
                b * (EuclideanDomain.gcd z d * (d / EuclideanDomain.gcd z d)) := by rw [hz1, hd1]
            _ = EuclideanDomain.gcd z d * (a * (z / EuclideanDomain.gcd z d) +
                b * (d / EuclideanDomain.gcd z d)) := by ring⟩
    by_cases hcop : IsCoprime z d
    · rw [if_pos (hcop_iff.2 hcop)]
      unfold gCharEval; rw [MulChar.one_apply (isUnit_gModMk_iff.2 hcop)]
    · rw [if_neg (fun hu => hcop (hcop_iff.1 hu)), gCharEval_eq_zero_of_not_isCoprime _ hcop]
  calc ∑ z ∈ gPrimaryBall X, gCharEval (1 : GaussianChar d) z * gAngleChar k z
      = ∑ z ∈ gPrimaryBall X, (∑ e ∈ gDivisors d, if e ∣ z then (gMu e : ℂ) * gAngleChar k z else 0) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hchar z hz, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    _ = ∑ e ∈ gDivisors d, (gMu e : ℂ) * ∑ z ∈ (gPrimaryBall X).filter (fun z => e ∣ z), gAngleChar k z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ e ∈ gDivisors d, (gMu e : ℂ) * gAngleChar k e *
          ∑ w ∈ gPrimaryBall (X / gnorm e), gAngleChar k w := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hep := (mem_gDivisors.1 he).2.1
        have he_ne : e ≠ 0 := isPrimary_ne_zero hep
        have he_pos : 0 < gnorm e := (gnorm_pos_iff e).2 he_ne
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun w _ => primary (e * w)) ?_ ?_ ?_ ?_
        · intro w hw
          rcases mem_gPrimaryBall.1 hw with ⟨hwp, hwn⟩
          have hmul_ne : e * w ≠ 0 := mul_ne_zero he_ne (isPrimary_ne_zero hwp)
          refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hmul_ne, ?_⟩, ?_⟩
          · rw [gnorm_primary, gnorm_mul]
            exact (Nat.mul_le_mul_left _ hwn).trans (Nat.mul_div_le X (gnorm e))
          · rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right e w
        · intro w1 hw1 w2 hw2 heq
          have hass := associated_iff_primary_eq.2 heq
          have h1 := associated_of_mul_left_cancel he_ne hass
          exact primary_unique (mem_gPrimaryBall.1 hw1).1 (mem_gPrimaryBall.1 hw2).1 h1
        · intro z hz
          rcases Finset.mem_filter.1 hz with ⟨hzB, hez⟩
          rcases mem_gPrimaryBall.1 hzB with ⟨hzp, hzn⟩
          rcases hez with ⟨q, hq⟩
          have hq_ne : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq; exact isPrimary_ne_zero hzp hq
          let w := primary q
          have hwn : gnorm w ≤ X / gnorm e := by
            rw [Nat.le_div_iff_mul_le he_pos, gnorm_primary, mul_comm, ← gnorm_mul, ← hq]
            exact hzn
          refine ⟨w, mem_gPrimaryBall.2 ⟨isPrimary_primary hq_ne, hwn⟩, ?_⟩
          rw [primary_mul_primary_right, ← hq, primary_eq_self hzp]
        · intro w _
          rw [gAngleChar_primary, gAngleChar_mul]

/-- **Unified 2D Grossencharacter Partial-Sum Bound**:
for every `d ≠ 0`, every even `χ : GaussianChar d`, every `k : ℤ` with `χ ≠ 1 ∨ k ≠ 0`,
and every `X : ℕ`:
`‖gGrossenDirSum χ k X‖ ≤ 4000 * (|k| + 1) * gnorm d * √X`. -/
theorem norm_gGrossenDirSum_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0) (X : ℕ) :
    ‖gGrossenDirSum χ k X‖ ≤ 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by
  rcases hne with hχ | hk
  · have h := norm_sum_gPrimaryBall_nonprincipal_angle_le hd hχ he k X
    have hnn : 0 ≤ ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by positivity
    unfold gGrossenDirSum; linarith
  · by_cases hχ : χ = 1
    · subst hχ
      rw [gGrossenDirSum_one_eq_sum_gDivisors hd k X]
      have hcard_div : ((gDivisors d).card : ℝ) ≤ 20 * (gnorm d : ℝ) := by
        have hsub : gDivisors d ⊆ gPrimaryBall (gnorm d) := fun e he =>
          mem_gPrimaryBall.2 ⟨(mem_gDivisors.1 he).2.1, gnorm_le_of_dvd hd (mem_gDivisors.1 he).2.2⟩
        have h1 : ((gDivisors d).card : ℝ) ≤ ((gPrimaryBall (gnorm d)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact h1.trans (card_gPrimaryBall_le_twenty ((gnorm_pos_iff d).2 hd))
      calc ‖∑ e ∈ gDivisors d, (gMu e : ℂ) * gAngleChar k e *
              ∑ w ∈ gPrimaryBall (X / gnorm e), gAngleChar k w‖
          ≤ ∑ e ∈ gDivisors d, ‖(gMu e : ℂ) * gAngleChar k e *
              ∑ w ∈ gPrimaryBall (X / gnorm e), gAngleChar k w‖ := norm_sum_le _ _
        _ ≤ ∑ _e ∈ gDivisors d, (200 * ((k.natAbs : ℝ) + 1) * Real.sqrt (X : ℝ)) := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [norm_mul, norm_mul]
            have hmu : ‖(gMu e : ℂ)‖ ≤ 1 := by
              unfold gMu; split_ifs <;> simp
            have hang : ‖gAngleChar k e‖ ≤ 1 := norm_gAngleChar_le_one k e
            have hsum := norm_sum_gPrimaryBall_angle_le hk (X / gnorm e)
            have hdiv_le : ((X / gnorm e : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X (gnorm e)
            have hrt : Real.sqrt ((X / gnorm e : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hdiv_le
            have h1 : ‖(gMu e : ℂ)‖ * ‖gAngleChar k e‖ ≤ 1 :=
              mul_le_one₀ hmu (norm_nonneg _) hang
            have h2 : ‖∑ w ∈ gPrimaryBall (X / gnorm e), gAngleChar k w‖ ≤
                200 * ((k.natAbs : ℝ) + 1) * Real.sqrt (X : ℝ) :=
              hsum.trans (mul_le_mul_of_nonneg_left hrt (by positivity))
            exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
        _ = ((gDivisors d).card : ℝ) * (200 * ((k.natAbs : ℝ) + 1) * Real.sqrt (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (20 * (gnorm d : ℝ)) * (200 * ((k.natAbs : ℝ) + 1) * Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_div (by positivity)
        _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by ring
    · have h := norm_sum_gPrimaryBall_nonprincipal_angle_le hd hχ he k X
      have hnn : 0 ≤ ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by positivity
      unfold gGrossenDirSum; linarith

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
