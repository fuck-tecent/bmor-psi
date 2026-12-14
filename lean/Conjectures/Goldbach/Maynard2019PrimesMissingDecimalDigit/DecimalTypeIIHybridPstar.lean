import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIHybridSq
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMajorAndGenericMinor

/-!
`L^{235/154}` well-spaced and hybrid arc bounds for `F10 a₀ k`, built directly from
`moment_235_154_bound_F10_prop92` (exponent `1679/12320`).

Main theorem: `hybrid_pstar_well_spaced_le`, giving for any `δ`-separated family `(S, θ)`:
`∑ i ∈ S, ∑ b ∈ arcGridPts (10^k) E (θ i), F10 a₀ k (b / 10^k)^(235/154) ≤`
`160000 * (4 + 3*k)^2 * ((E / δ)^(1679/12320) + (E / δ) / (10^k)^(10641/12320))`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section PstarWellSpaced

/-- Sharp `L^{235/154}` well-spaced bound for `F10 a₀ r` on any `1 / 10^r`-separated set,
using discrete Fourier interpolation + Hölder (`p = 235/154, q = 235/81`) and
`moment_235_154_bound_F10_prop92`. -/
theorem sum_F10_pstar_well_spaced_sharp {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    (r : ℕ) (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ r ≤ distInt (x i - x j)) :
    ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
      2 * (4 + 3 * (r : ℝ)) ^ 2 * ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := by
  have hNpos : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ r := by positivity
  let w : ι → ℕ → ℝ := fun i h =>
    (1 / (10 : ℝ) ^ r) *
      ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖
  have hw_nn : ∀ i h, 0 ≤ w i h := fun i h => mul_nonneg (by positivity) (norm_nonneg _)
  have hw_row : ∀ i : ι, ∑ h ∈ Finset.range (10 ^ r), w i h ≤ 4 + 3 * (r : ℝ) := by
    intro i
    dsimp [w]
    rw [← Finset.mul_sum]
    have hsep_grid : ∀ h₁ ∈ Finset.range (10 ^ r), ∀ h₂ ∈ Finset.range (10 ^ r), h₁ ≠ h₂ →
        1 / (10 : ℝ) ^ r ≤ distInt (((h₁ : ℝ) / (10 : ℝ) ^ r) - ((h₂ : ℝ) / (10 : ℝ) ^ r)) := by
      intro h₁ hh₁ h₂ hh₂ hne
      have h1 : h₁ < 10 ^ r := Finset.mem_range.mp hh₁
      have h2 : h₂ < 10 ^ r := Finset.mem_range.mp hh₂
      let m : ℤ := round ((h₁ : ℝ) / (10 : ℝ) ^ r - (h₂ : ℝ) / (10 : ℝ) ^ r)
      have hrew : (h₁ : ℝ) / (10 : ℝ) ^ r - (h₂ : ℝ) / (10 : ℝ) ^ r - (m : ℝ) =
          (((h₁ : ℤ) - (h₂ : ℤ) - m * ((10 ^ r : ℕ) : ℤ) : ℤ) : ℝ) / (10 : ℝ) ^ r := by
        push_cast; field_simp [hNpos.ne']
      have hnz : (h₁ : ℤ) - (h₂ : ℤ) - m * ((10 ^ r : ℕ) : ℤ) ≠ 0 := by
        intro hz
        have hm0 : m = 0 := by
          by_contra hmnz
          have h1m : (1 : ℤ) ≤ |m| := Int.one_le_abs hmnz
          have h10m : ((10 ^ r : ℕ) : ℤ) ≤ |m * ((10 ^ r : ℕ) : ℤ)| := by
            rw [abs_mul, abs_of_pos (show (0 : ℤ) < ((10 ^ r : ℕ) : ℤ) by positivity)]
            nlinarith
          have hlt : |(h₁ : ℤ) - (h₂ : ℤ)| < ((10 ^ r : ℕ) : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          have heq : (h₁ : ℤ) - (h₂ : ℤ) = m * ((10 ^ r : ℕ) : ℤ) := by omega
          rw [← heq] at h10m; omega
        rw [hm0, zero_mul, sub_zero] at hz; exact hne (by omega)
      have habs1 : (1 : ℝ) ≤ |(((h₁ : ℤ) - (h₂ : ℤ) - m * ((10 ^ r : ℕ) : ℤ) : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(h₁ : ℤ) - (h₂ : ℤ) - m * ((10 ^ r : ℕ) : ℤ)| := Int.one_le_abs hnz
        exact_mod_cast this
      unfold distInt
      change 1 / (10 : ℝ) ^ r ≤ |(h₁ : ℝ) / (10 : ℝ) ^ r - (h₂ : ℝ) / (10 : ℝ) ^ r - (m : ℝ)|
      rw [hrew, abs_div, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right habs1 hNpos.le
    have hsym : ∀ h ∈ Finset.range (10 ^ r),
        ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖ =
        ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * ((h : ℝ) / (10 : ℝ) ^ r - x i))‖ := by
      intro h _
      have hconj :
          starRingEnd ℂ (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))) =
          ∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * ((h : ℝ) / (10 : ℝ) ^ r - x i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold e; rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_I, map_ofNat]; ring
      rw [← hconj, RCLike.norm_conj]
    rw [Finset.sum_congr rfl hsym]
    calc (1 / (10 : ℝ) ^ r) *
          ∑ h ∈ Finset.range (10 ^ r),
            ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * ((h : ℝ) / (10 : ℝ) ^ r - x i))‖
        ≤ (1 / (10 : ℝ) ^ r) * ((4 + 3 * (r : ℝ)) * (10 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left
            (sum_geomSum_e_well_spaced_le r (Finset.range (10 ^ r))
              (fun h => (h : ℝ) / (10 : ℝ) ^ r) (x i) hsep_grid) (by positivity)
      _ = 4 + 3 * (r : ℝ) := by field_simp [hNpos.ne']
  have hw_col : ∀ h : ℕ, ∑ i ∈ S, w i h ≤ 4 + 3 * (r : ℝ) := by
    intro h
    dsimp [w]
    rw [← Finset.mul_sum]
    calc (1 / (10 : ℝ) ^ r) *
          ∑ i ∈ S,
            ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖
        ≤ (1 / (10 : ℝ) ^ r) * ((4 + 3 * (r : ℝ)) * (10 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left
            (sum_geomSum_e_well_spaced_le r S x ((h : ℝ) / (10 : ℝ) ^ r) hsep) (by positivity)
      _ = 4 + 3 * (r : ℝ) := by field_simp [hNpos.ne']
  have hpq : Real.HolderConjugate ((235 : ℝ) / 81) ((235 : ℝ) / 154) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hpt_p : ∀ i ∈ S,
      (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
        (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) := by
    intro i _
    have hpt : F10 a₀ r (x i) ≤
        ∑ h ∈ Finset.range (10 ^ r), w i h * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r) := by
      unfold F10
      rw [digitSum10_interp a₀ r (x i), norm_mul, one_div, norm_inv, Complex.norm_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
      have hns :
          ‖∑ h ∈ Finset.range (10 ^ r),
              (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))) *
                digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ ≤
            ∑ h ∈ Finset.range (10 ^ r),
              ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖ *
                ‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by rw [norm_mul])
      calc ((10 : ℝ) ^ r)⁻¹ *
            ‖∑ h ∈ Finset.range (10 ^ r),
              (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))) *
                digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ / (9 : ℝ) ^ r
          ≤ ((10 : ℝ) ^ r)⁻¹ *
              (∑ h ∈ Finset.range (10 ^ r),
                ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖ *
                  ‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖) / (9 : ℝ) ^ r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hns (by positivity)) h9pos.le
        _ = ∑ h ∈ Finset.range (10 ^ r), w i h *
              (‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ / (9 : ℝ) ^ r) := by
            dsimp [w]; rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => by ring
    have hhold := Real.inner_le_Lp_mul_Lq (Finset.range (10 ^ r))
      (fun h => (w i h) ^ ((81 : ℝ) / 235))
      (fun h => (w i h) ^ ((154 : ℝ) / 235) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) hpq
    have hlhs :
        ∑ h ∈ Finset.range (10 ^ r),
          (w i h) ^ ((81 : ℝ) / 235) * ((w i h) ^ ((154 : ℝ) / 235) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) =
        ∑ h ∈ Finset.range (10 ^ r), w i h * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← mul_assoc]
      by_cases h0 : w i h = 0
      · rw [h0]; simp
      · have hpos : 0 < w i h := lt_of_le_of_ne (hw_nn i h) (Ne.symm h0)
        rw [← Real.rpow_add hpos]; norm_num
    have hrhs1 :
        ∑ h ∈ Finset.range (10 ^ r), |(w i h) ^ ((81 : ℝ) / 235)| ^ ((235 : ℝ) / 81) =
          ∑ h ∈ Finset.range (10 ^ r), w i h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hw_nn i h) _), ← Real.rpow_mul (hw_nn i h)]
      norm_num
    have hrhs2 :
        ∑ h ∈ Finset.range (10 ^ r),
          |(w i h) ^ ((154 : ℝ) / 235) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)| ^ ((235 : ℝ) / 154) =
        ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw_nn i h) _) (F10_nonneg a₀ r _)),
        Real.mul_rpow (Real.rpow_nonneg (hw_nn i h) _) (F10_nonneg a₀ r _),
        ← Real.rpow_mul (hw_nn i h)]
      norm_num
    rw [hlhs, hrhs1, hrhs2] at hhold
    have hpow := Real.rpow_le_rpow (F10_nonneg a₀ r _) (hpt.trans hhold) (by norm_num : (0 : ℝ) ≤ (235 : ℝ) / 154)
    have hsum1_nn : 0 ≤ ∑ h ∈ Finset.range (10 ^ r), w i h :=
      Finset.sum_nonneg fun h _ => hw_nn i h
    have hsum2_nn : 0 ≤ ∑ h ∈ Finset.range (10 ^ r),
        w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) :=
      Finset.sum_nonneg fun h _ => mul_nonneg (hw_nn i h) (Real.rpow_nonneg (F10_nonneg a₀ r _) _)
    rw [Real.mul_rpow (Real.rpow_nonneg hsum1_nn _) (Real.rpow_nonneg hsum2_nn _),
      ← Real.rpow_mul hsum1_nn, ← Real.rpow_mul hsum2_nn] at hpow
    have hexp1 : 1 / ((235 : ℝ) / 81) * ((235 : ℝ) / 154) = (81 : ℝ) / 154 := by norm_num
    have hexp2 : 1 / ((235 : ℝ) / 154) * ((235 : ℝ) / 154) = 1 := by norm_num
    rw [hexp1, hexp2, Real.rpow_one] at hpow
    have hrow_p : (∑ h ∈ Finset.range (10 ^ r), w i h) ^ ((81 : ℝ) / 154) ≤ 4 + 3 * (r : ℝ) := by
      have hge1 : (1 : ℝ) ≤ 4 + 3 * (r : ℝ) := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
      calc (∑ h ∈ Finset.range (10 ^ r), w i h) ^ ((81 : ℝ) / 154)
          ≤ (4 + 3 * (r : ℝ)) ^ ((81 : ℝ) / 154) :=
            Real.rpow_le_rpow hsum1_nn (hw_row i) (by norm_num)
        _ ≤ (4 + 3 * (r : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = 4 + 3 * (r : ℝ) := Real.rpow_one _
    exact hpow.trans (mul_le_mul_of_nonneg_right hrow_p hsum2_nn)
  calc ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
      ≤ ∑ i ∈ S, (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r),
            w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) :=
        Finset.sum_le_sum hpt_p
    _ = (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r),
            (∑ i ∈ S, w i h) * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_mul]
    _ ≤ (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r),
            (4 + 3 * (r : ℝ)) * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ ((235 : ℝ) / 154) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (hw_col h) (Real.rpow_nonneg (F10_nonneg a₀ r _) _)
    _ = (4 + 3 * (r : ℝ)) ^ 2 *
          ∑ h ∈ Finset.range (10 ^ r), (F10 a₀ r (0 + (h : ℝ) / ((10 ^ r : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) := by
        rw [← Finset.mul_sum]; simp only [zero_add, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ (4 + 3 * (r : ℝ)) ^ 2 * (2 * ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)) :=
        mul_le_mul_of_nonneg_left (moment_235_154_bound_F10_prop92 a₀ ha₀ r 0) (by positivity)
    _ = 2 * (4 + 3 * (r : ℝ)) ^ 2 * ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := by ring

/-- Arbitrary `δ`-separated `L^{235/154}` bound for `F10 a₀ r`. -/
theorem sum_F10_pstar_well_spaced_any_sep {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (x i - x j)) :
    ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
      256 * (4 + 3 * (r : ℝ)) ^ 2 *
        ((1 / δ) ^ ((1679 : ℝ) / 12320) +
          (1 / δ) / ((10 ^ r : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320)) := by
  classical
  have h10r_pos : (0 : ℝ) < ((10 ^ r : ℕ) : ℝ) := by positivity
  by_cases hbig : 1 / ((10 ^ r : ℕ) : ℝ) ≤ δ
  · -- Separated by ≥ 1 / 10^r: split into ≤ 10^r / (1/δ) ... actually just apply sharp directly!
    -- Wait: if 1 / 10^r ≤ δ, then x is ALREADY 1/10^r-separated!
    -- Wait: we need (10^r)^(1679/12320) ≤ ... NO! If 1/δ < 10^r, (10^r)^(1679/12320) could be LARGER than (1/δ)^(1679/12320)!
    -- So we truncate r to s = Nat.log 10 ⌈1/δ⌉ + 1 ≤ r (using F10 a₀ r x ≤ F10 a₀ s x)!
    set M : ℕ := Nat.ceil (1 / δ)
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
      exact_mod_cast this.trans (Nat.le_ceil _)
    set s : ℕ := Nat.log 10 M + 1
    have hM_lt_10s : M < 10 ^ s := Nat.lt_pow_succ_log_self (by norm_num) M
    have h10s_le_10M : 10 ^ s ≤ 10 * M := by
      dsimp [s]; rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
    by_cases hs_le : s ≤ r
    · -- F10 a₀ r x ≤ F10 a₀ s x because F10 a₀ (r - s) ≤ 1!
      have hpt : ∀ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
          (F10 a₀ s (x i)) ^ ((235 : ℝ) / 154) := by
        intro i _
        refine Real.rpow_le_rpow (F10_nonneg a₀ r _) ?_ (by norm_num)
        have hadd : s + (r - s) = r := Nat.add_sub_of_le hs_le
        rw [← hadd, F10_add]
        exact mul_le_of_le_one_right (F10_nonneg a₀ s _) (F10_le_one ha₀ (r - s) _)
      have hsep_s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ s ≤ distInt (x i - x j) := by
        intro i hi j hj hne
        have h1 : 1 / (10 : ℝ) ^ s ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 / δ ≤ (M : ℝ) := Nat.le_ceil _
          have h3 : (M : ℝ) ≤ (10 : ℝ) ^ s := by exact_mod_cast hM_lt_10s.le
          have h4 : 1 / δ ≤ (10 : ℝ) ^ s := h2.trans h3
          have := (div_le_iff₀ hδ).mp h4; linarith
        exact h1.trans (hsep i hi j hj hne)
      have hsharp := sum_F10_pstar_well_spaced_sharp ha₀ s S x hsep_s
      have hs_le_r : (4 + 3 * (s : ℝ)) ^ 2 ≤ (4 + 3 * (r : ℝ)) ^ 2 := by
        have hsr : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_le
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h10s_rpow : ((10 ^ s : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) ≤ 20 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by
        have hM_le : (M : ℝ) ≤ 2 * (1 / δ) := by
          have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
          have h2 : (M : ℝ) ≤ 1 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          linarith
        have h10s_le : ((10 ^ s : ℕ) : ℝ) ≤ 20 * (1 / δ) := by
          have h1 : ((10 ^ s : ℕ) : ℝ) ≤ 10 * (M : ℝ) := by exact_mod_cast h10s_le_10M
          linarith
        calc ((10 ^ s : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)
            ≤ (20 * (1 / δ)) ^ ((1679 : ℝ) / 12320) :=
              Real.rpow_le_rpow (by positivity) h10s_le (by norm_num)
          _ = (20 : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / δ) ^ ((1679 : ℝ) / 12320) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 20 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (20 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ (20 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 20 := Real.rpow_one 20
      calc ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
          ≤ ∑ i ∈ S, (F10 a₀ s (x i)) ^ ((235 : ℝ) / 154) := Finset.sum_le_sum hpt
        _ ≤ 2 * (4 + 3 * (s : ℝ)) ^ 2 * ((10 ^ s : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := hsharp
        _ ≤ 2 * (4 + 3 * (r : ℝ)) ^ 2 * (20 * (1 / δ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_le_r (by norm_num)) h10s_rpow (by positivity) (by positivity)
        _ = 40 * (4 + 3 * (r : ℝ)) ^ 2 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by ring
        _ ≤ 256 * (4 + 3 * (r : ℝ)) ^ 2 *
              ((1 / δ) ^ ((1679 : ℝ) / 12320) + (1 / δ) / ((10 ^ r : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320)) := by
            have h1 : 0 ≤ (4 + 3 * (r : ℝ)) ^ 2 := by positivity
            have h2 : 0 ≤ (1 / δ) ^ ((1679 : ℝ) / 12320) := by positivity
            have h3 : 0 ≤ (1 / δ) / ((10 ^ r : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
            nlinarith only [h1, h2, h3]
    · -- r < s implies 10^r ≤ 10^(s-1) ≤ M ≤ 2 / δ, so apply sharp directly at scale r!
      have h10r_le_M : 10 ^ r ≤ M := by
        have hr_le : r ≤ Nat.log 10 M := by dsimp [s] at hs_le; omega
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hr_le) (Nat.pow_log_le_self 10 (by omega))
      have h10r_le : ((10 ^ r : ℕ) : ℝ) ≤ 2 * (1 / δ) := by
        have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
        have h2 : (M : ℝ) ≤ 1 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h3 : ((10 ^ r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10r_le_M
        linarith
      have hsep_r : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ r ≤ distInt (x i - x j) := by
        intro i hi j hj hne
        have h1 : 1 / (10 : ℝ) ^ r ≤ δ := by simpa [Nat.cast_pow, Nat.cast_ofNat] using hbig
        exact h1.trans (hsep i hi j hj hne)
      have hsharp := sum_F10_pstar_well_spaced_sharp ha₀ r S x hsep_r
      have h10r_rpow : ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) ≤ 2 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by
        calc ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)
            ≤ (2 * (1 / δ)) ^ ((1679 : ℝ) / 12320) := Real.rpow_le_rpow (by positivity) h10r_le (by norm_num)
          _ = (2 : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / δ) ^ ((1679 : ℝ) / 12320) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (2 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      calc ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
          ≤ 2 * (4 + 3 * (r : ℝ)) ^ 2 * ((10 ^ r : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := hsharp
        _ ≤ 2 * (4 + 3 * (r : ℝ)) ^ 2 * (2 * (1 / δ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul_of_nonneg_left h10r_rpow (by positivity)
        _ = 4 * (4 + 3 * (r : ℝ)) ^ 2 * (1 / δ) ^ ((1679 : ℝ) / 12320) := by ring
        _ ≤ 256 * (4 + 3 * (r : ℝ)) ^ 2 *
              ((1 / δ) ^ ((1679 : ℝ) / 12320) + (1 / δ) / ((10 ^ r : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320)) := by
            have h1 : 0 ≤ (4 + 3 * (r : ℝ)) ^ 2 := by positivity
            have h2 : 0 ≤ (1 / δ) ^ ((1679 : ℝ) / 12320) := by positivity
            have h3 : 0 ≤ (1 / δ) / ((10 ^ r : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
            nlinarith only [h1, h2, h3]
  · -- δ < 1 / 10^r: bin points into 10^r bins of width 1/10^r; each bin has ≤ 16 / (δ * 10^r) points!
    push Not at hbig
    set N : ℕ := 10 ^ r
    have hN1 : 1 ≤ N := Nat.one_le_pow r 10 (by norm_num)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h10r_eq : (10 : ℝ) ^ r = (N : ℝ) := by dsimp [N]; norm_cast
    let bin : ι → ℕ := fun i => Nat.floor (Int.fract (x i) * (10 : ℝ) ^ r)
    -- Bound bin cardinality via card_centers_near_point_le
    set M_bin : ℝ := 24 * ((1 / δ) / (N : ℝ))
    have hM_nn : 0 ≤ M_bin := by dsimp [M_bin]; positivity
    have hbin_card : ∀ m ∈ Finset.range N, ((S.filter (fun i => bin i = m)).card : ℝ) ≤ M_bin := by
      intro m _
      have hsub : S.filter (fun i => bin i = m) ⊆
          S.filter (fun i => distInt ((m : ℝ) / (N : ℝ) - x i) ≤ ((1 : ℕ) : ℝ) / (N : ℝ)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiS, hbi⟩
        refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
        have hlo : (m : ℝ) / (N : ℝ) ≤ Int.fract (x i) := by
          rw [div_le_iff₀ hNpos, ← h10r_eq, ← hbi]
          exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
        have hhi : Int.fract (x i) < ((m : ℝ) + 1) / (N : ℝ) := by
          rw [lt_div_iff₀ hNpos, ← h10r_eq, ← hbi]
          exact Nat.lt_floor_add_one _
        have hrew : (m : ℝ) / (N : ℝ) - x i =
            ((m : ℝ) / (N : ℝ) - Int.fract (x i)) + ((-⌊x i⌋ : ℤ) : ℝ) := by
          simp only [Int.fract, Int.cast_neg]; ring
        rw [hrew, distInt_add_int]
        calc distInt ((m : ℝ) / (N : ℝ) - Int.fract (x i))
            ≤ |(m : ℝ) / (N : ℝ) - Int.fract (x i) - ((0 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 0
          _ = Int.fract (x i) - (m : ℝ) / (N : ℝ) := by
              rw [Int.cast_zero, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith)]
          _ ≤ ((1 : ℕ) : ℝ) / (N : ℝ) := by
              have : ((m : ℝ) + 1) / (N : ℝ) - (m : ℝ) / (N : ℝ) = ((1 : ℕ) : ℝ) / (N : ℝ) := by
                push_cast; ring
              linarith
      have hle := card_centers_near_point_le (Y := N) (E := 1) hN1 hδ S x hsep ((m : ℝ) / (N : ℝ))
      have h1lt : (1 : ℝ) ≤ (1 / δ) / (N : ℝ) := by
        rw [one_le_div hNpos, le_div_iff₀ hδ]
        have h2 := (lt_div_iff₀ hNpos).mp (by simpa [one_div] using hbig : δ < 1 / (N : ℝ))
        linarith
      have hrew_c : 4 * (4 * ((1 : ℕ) : ℝ) / (δ * (N : ℝ)) + 2) = 16 * ((1 / δ) / (N : ℝ)) + 8 := by
        push_cast; field_simp [hδ.ne', hNpos.ne']; ring
      have hcard_le : ((S.filter (fun i => bin i = m)).card : ℝ) ≤
          ((S.filter (fun i => distInt ((m : ℝ) / (N : ℝ) - x i) ≤ ((1 : ℕ) : ℝ) / (N : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      dsimp [M_bin]; linarith
    -- Split Finset.range N into m < N - 1 (even, odd) + last bin m = N - 1
    have hN_ge2 : 2 ≤ N := by
      dsimp [N]; calc 2 ≤ 10 ^ 1 := by norm_num
        _ ≤ 10 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have hbin_lt : ∀ i ∈ S, bin i ∈ Finset.range N := by
      intro i _; rw [Finset.mem_range]; dsimp [bin]
      rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity)), h10r_eq]
      exact (mul_lt_iff_lt_one_left hNpos).mpr (Int.fract_lt_one _)
    have hpart : ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) =
        ∑ m ∈ Finset.range N, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) := by
      rw [← Finset.sum_fiberwise_of_maps_to hbin_lt]
    have hclass : ∀ c : ℕ,
        ∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = c),
          ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
        M_bin * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320)) := by
      intro c
      set C0 := ((Finset.range (N - 1)).filter (fun m => m % 2 = c)).filter
        (fun m => (S.filter (fun i => bin i = m)).Nonempty)
      have hred : ∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = c),
            ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) =
          ∑ m ∈ C0, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hne
        · rfl
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      rw [hred]
      let pickI : ∀ m ∈ C0, { i : ι // i ∈ S.filter (fun i => bin i = m) ∧
          ∀ j ∈ S.filter (fun j => bin j = m),
            (F10 a₀ r (x j)) ^ ((235 : ℝ) / 154) ≤ (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) } := by
        intro m hm
        have hex := Finset.exists_max_image (S.filter (fun i => bin i = m))
          (fun i => (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)) (Finset.mem_filter.mp hm).2
        exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
      let y : ℕ → ℝ := fun m => if hm : m ∈ C0 then x (pickI m hm).1 else 0
      have hy_sep : ∀ m₁ ∈ C0, ∀ m₂ ∈ C0, m₁ ≠ m₂ → 1 / (10 : ℝ) ^ r ≤ distInt (y m₁ - y m₂) := by
        intro m₁ hm₁ m₂ hm₂ hne
        have hm1_info := Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1
        have hm2_info := Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1
        have hm1_lt : m₁ < N - 1 := Finset.mem_range.mp hm1_info.1
        have hm2_lt : m₂ < N - 1 := Finset.mem_range.mp hm2_info.1
        have hbin1 : bin (pickI m₁ hm₁).1 = m₁ := (Finset.mem_filter.mp (pickI m₁ hm₁).2.1).2
        have hbin2 : bin (pickI m₂ hm₂).1 = m₂ := (Finset.mem_filter.mp (pickI m₂ hm₂).2.1).2
        have hfr1_lo : (m₁ : ℝ) / (N : ℝ) ≤ Int.fract (y m₁) := by
          dsimp [y]; simp only [hm₁, ↓reduceDIte]; rw [div_le_iff₀ hNpos, ← h10r_eq]
          have hfl := Nat.floor_le (mul_nonneg (Int.fract_nonneg (x (pickI m₁ hm₁).1)) (by positivity : 0 ≤ (10 : ℝ) ^ r))
          have hc : ((bin (pickI m₁ hm₁).1 : ℕ) : ℝ) = (m₁ : ℝ) := by exact_mod_cast hbin1
          exact hc ▸ hfl
        have hfr1_hi : Int.fract (y m₁) < ((m₁ : ℝ) + 1) / (N : ℝ) := by
          dsimp [y]; simp only [hm₁, ↓reduceDIte]; rw [lt_div_iff₀ hNpos, ← h10r_eq]
          have hfl := Nat.lt_floor_add_one (Int.fract (x (pickI m₁ hm₁).1) * (10 : ℝ) ^ r)
          have hc : ((bin (pickI m₁ hm₁).1 : ℕ) : ℝ) = (m₁ : ℝ) := by exact_mod_cast hbin1
          dsimp [bin] at hc; linarith
        have hfr2_lo : (m₂ : ℝ) / (N : ℝ) ≤ Int.fract (y m₂) := by
          dsimp [y]; simp only [hm₂, ↓reduceDIte]; rw [div_le_iff₀ hNpos, ← h10r_eq]
          have hfl := Nat.floor_le (mul_nonneg (Int.fract_nonneg (x (pickI m₂ hm₂).1)) (by positivity : 0 ≤ (10 : ℝ) ^ r))
          have hc : ((bin (pickI m₂ hm₂).1 : ℕ) : ℝ) = (m₂ : ℝ) := by exact_mod_cast hbin2
          exact hc ▸ hfl
        have hfr2_hi : Int.fract (y m₂) < ((m₂ : ℝ) + 1) / (N : ℝ) := by
          dsimp [y]; simp only [hm₂, ↓reduceDIte]; rw [lt_div_iff₀ hNpos, ← h10r_eq]
          have hfl := Nat.lt_floor_add_one (Int.fract (x (pickI m₂ hm₂).1) * (10 : ℝ) ^ r)
          have hc : ((bin (pickI m₂ hm₂).1 : ℕ) : ℝ) = (m₂ : ℝ) := by exact_mod_cast hbin2
          dsimp [bin] at hc; linarith
        have hfr_eq : distInt (y m₁ - y m₂) = distInt (Int.fract (y m₁) - Int.fract (y m₂)) := by
          have hrew : y m₁ - y m₂ =
              (Int.fract (y m₁) - Int.fract (y m₂)) + ((⌊y m₁⌋ - ⌊y m₂⌋ : ℤ) : ℝ) := by
            simp only [Int.fract, Int.cast_sub]; ring
          rw [hrew, distInt_add_int]
        rw [hfr_eq, h10r_eq]
        have hhi_1 : Int.fract (y m₁) ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          have : (m₁ : ℝ) + 1 ≤ (N : ℝ) - 1 := by
            have : m₁ + 1 ≤ N - 1 := by omega
            have hR : ((m₁ + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub (by omega : 1 ≤ N)] at hR; push_cast at hR; linarith
          calc Int.fract (y m₁) ≤ ((m₁ : ℝ) + 1) / (N : ℝ) := hfr1_hi.le
            _ ≤ ((N : ℝ) - 1) / (N : ℝ) := div_le_div_of_nonneg_right this hNpos.le
            _ = 1 - (1 : ℝ) / (N : ℝ) := by field_simp [hNpos.ne']
        have hhi_2 : Int.fract (y m₂) ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          have : (m₂ : ℝ) + 1 ≤ (N : ℝ) - 1 := by
            have : m₂ + 1 ≤ N - 1 := by omega
            have hR : ((m₂ + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub (by omega : 1 ≤ N)] at hR; push_cast at hR; linarith
          calc Int.fract (y m₂) ≤ ((m₂ : ℝ) + 1) / (N : ℝ) := hfr2_hi.le
            _ ≤ ((N : ℝ) - 1) / (N : ℝ) := div_le_div_of_nonneg_right this hNpos.le
            _ = 1 - (1 : ℝ) / (N : ℝ) := by field_simp [hNpos.ne']
        have hupp : |Int.fract (y m₁) - Int.fract (y m₂)| ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (y m₁), Int.fract_nonneg (y m₂)]
        have hlo_abs : (1 : ℝ) / (N : ℝ) ≤ |Int.fract (y m₁) - Int.fract (y m₂)| := by
          have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle2 : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 2 ≤ m₂ by omega)
            have hdiff : (1 : ℝ) / (N : ℝ) ≤ Int.fract (y m₂) - Int.fract (y m₁) := by
              have h1 : ((m₁ : ℝ) + 1) / (N : ℝ) + (1 : ℝ) / (N : ℝ) ≤ (m₂ : ℝ) / (N : ℝ) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
              linarith
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hdiff
          · have hle2 : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 2 ≤ m₁ by omega)
            have hdiff : (1 : ℝ) / (N : ℝ) ≤ Int.fract (y m₁) - Int.fract (y m₂) := by
              have h1 : ((m₂ : ℝ) + 1) / (N : ℝ) + (1 : ℝ) / (N : ℝ) ≤ (m₁ : ℝ) / (N : ℝ) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
              linarith
            rw [abs_of_nonneg (by linarith)]; exact hdiff
        set d := Int.fract (y m₁) - Int.fract (y m₂)
        let km : ℤ := round d
        unfold distInt; change (1 : ℝ) / (N : ℝ) ≤ |d - (km : ℝ)|
        by_cases hk0 : km = 0
        · simp only [hk0, Int.cast_zero, sub_zero]; exact hlo_abs
        · have hk1 : (1 : ℝ) ≤ |(km : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          have htri : |(km : ℝ)| - |d| ≤ |d - (km : ℝ)| := by
            have h := abs_add_le ((km : ℝ) - d) d; rw [sub_add_cancel, abs_sub_comm] at h; linarith
          linarith [hupp]
      calc ∑ m ∈ C0, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
          ≤ ∑ m ∈ C0, M_bin * (F10 a₀ r (y m)) ^ ((235 : ℝ) / 154) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m ∈ Finset.range N := Finset.mem_range.mpr
              (by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1; omega)
            calc ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
                ≤ ∑ _i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (y m)) ^ ((235 : ℝ) / 154) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  dsimp [y]; simp only [hm, ↓reduceDIte]; exact (pickI m hm).2.2 j hj
              _ = ((S.filter (fun i => bin i = m)).card : ℝ) * (F10 a₀ r (y m)) ^ ((235 : ℝ) / 154) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ M_bin * (F10 a₀ r (y m)) ^ ((235 : ℝ) / 154) :=
                  mul_le_mul_of_nonneg_right (hbin_card m hm_lt) (Real.rpow_nonneg (F10_nonneg a₀ r _) _)
        _ = M_bin * ∑ m ∈ C0, (F10 a₀ r (y m)) ^ ((235 : ℝ) / 154) := by rw [← Finset.mul_sum]
        _ ≤ M_bin * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul_of_nonneg_left (sum_F10_pstar_well_spaced_sharp ha₀ r C0 y hy_sep) hM_nn
    have hlast : ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
        M_bin * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320)) := by
      have h1 : ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤ M_bin := by
        calc ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
            ≤ ∑ _i ∈ S.filter (fun i => bin i = N - 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤ (1 : ℝ) ^ ((235 : ℝ) / 154) :=
                    Real.rpow_le_rpow (F10_nonneg a₀ r _) (F10_le_one ha₀ r _) (by norm_num)
                _ = 1 := Real.one_rpow _
          _ = ((S.filter (fun i => bin i = N - 1)).card : ℝ) := by simp
          _ ≤ M_bin := hbin_card (N - 1) (Finset.mem_range.mpr (by omega))
      have hge1 : (1 : ℝ) ≤ 2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320) := by
        have h1a : (1 : ℝ) ≤ 2 * (4 + 3 * (r : ℝ)) ^ 2 := by
          have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith
        have h1b : (1 : ℝ) ≤ (N : ℝ) ^ ((1679 : ℝ) / 12320) :=
          Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
        nlinarith only [h1a, h1b]
      calc ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
          ≤ M_bin * 1 := by linarith
        _ ≤ M_bin * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul_of_nonneg_left hge1 hM_nn
    have hsplit : ∑ m ∈ Finset.range N,
          ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) =
        (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 0),
          ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)) +
        (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 1),
          ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)) +
        ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) := by
      have hlast_eq : ∑ m ∈ Finset.range N,
            ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) =
          (∑ m ∈ Finset.range (N - 1),
            ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)) +
          ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
      rw [hlast_eq]
      have hpar := (Finset.sum_filter_add_sum_filter_not (Finset.range (N - 1)) (fun m => m % 2 = 0)
        (f := fun m => ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154))).symm
      have heq1 : (Finset.range (N - 1)).filter (fun m => ¬ m % 2 = 0) =
          (Finset.range (N - 1)).filter (fun m => m % 2 = 1) := by
        ext m; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
      rw [heq1] at hpar; linarith
    have hexp_id : ((1 / δ) / (N : ℝ)) * (N : ℝ) ^ ((1679 : ℝ) / 12320) =
        (1 / δ) / (N : ℝ) ^ ((10641 : ℝ) / 12320) := by
      have hsum : (N : ℝ) ^ ((1679 : ℝ) / 12320) * (N : ℝ) ^ ((10641 : ℝ) / 12320) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hpos1 : (0 : ℝ) < (N : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff hNpos.ne' hpos1.ne']
      calc (1 / δ) * (N : ℝ) ^ ((1679 : ℝ) / 12320) * (N : ℝ) ^ ((10641 : ℝ) / 12320)
          = (1 / δ) * ((N : ℝ) ^ ((1679 : ℝ) / 12320) * (N : ℝ) ^ ((10641 : ℝ) / 12320)) := by ring
        _ = (1 / δ) * (N : ℝ) := by rw [hsum]
    have htot : ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154) ≤
        3 * (M_bin * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320))) := by
      rw [hpart, hsplit]; linarith [hclass 0, hclass 1, hlast]
    calc ∑ i ∈ S, (F10 a₀ r (x i)) ^ ((235 : ℝ) / 154)
        ≤ 3 * (24 * ((1 / δ) / (N : ℝ)) * (2 * (4 + 3 * (r : ℝ)) ^ 2 * (N : ℝ) ^ ((1679 : ℝ) / 12320))) := htot
      _ = 144 * (4 + 3 * (r : ℝ)) ^ 2 * (((1 / δ) / (N : ℝ)) * (N : ℝ) ^ ((1679 : ℝ) / 12320)) := by ring
      _ = 144 * (4 + 3 * (r : ℝ)) ^ 2 * ((1 / δ) / (N : ℝ) ^ ((10641 : ℝ) / 12320)) := by rw [hexp_id]
      _ ≤ 256 * (4 + 3 * (r : ℝ)) ^ 2 *
            ((1 / δ) ^ ((1679 : ℝ) / 12320) + (1 / δ) / (N : ℝ) ^ ((10641 : ℝ) / 12320)) := by
          have h1 : 0 ≤ (4 + 3 * (r : ℝ)) ^ 2 := by positivity
          have h2 : 0 ≤ (1 / δ) ^ ((1679 : ℝ) / 12320) := by positivity
          have h3 : 0 ≤ (1 / δ) / (N : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
          nlinarith only [h1, h2, h3]

/-- On a `10^k`-grid (`e₁ ≤ k`, `E < 10^e₁`), summing `F10 a₀ e₁ (b / 10^e₁)^(235/154)`
over `b ∈ arcGridPts (10^k) E θ` is at most `6 * (10^e₁)^(1679/12320)`. -/
lemma sum_arcGridPts_F10_pstar_mod_pow10_le {a₀ k e₁ E : ℕ} (ha₀ : a₀ < 10)
    (he_le : e₁ ≤ k) (hE_lt : E < 10 ^ e₁) (θ : ℝ) :
    ∑ b ∈ arcGridPts (10 ^ k) E θ, (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) ≤
      6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := by
  classical
  set Y : ℕ := 10 ^ k
  set R : ℕ := 10 ^ e₁
  have hYpos : (0 : ℝ) < (Y : ℝ) := by dsimp [Y]; positivity
  have hRpos : 0 < R := pow_pos (by norm_num) e₁
  have hR_dvd_Y : R ∣ Y := pow_dvd_pow 10 he_le
  have hfiber : ∀ h ∈ Finset.range R,
      (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) ≤ 3 := by
    intro h _
    set S_h := (arcGridPts Y E θ).filter (fun b => b % R = h)
    let kMap : ℕ → ℤ := fun b =>
      ((b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ)) / (R : ℤ)
    have hk_eq : ∀ b ∈ S_h,
        (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) = (R : ℤ) * kMap b + (h : ℤ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hmod⟩
      rcases hR_dvd_Y with ⟨qY, hqY⟩
      have hdvd1 : (R : ℤ) ∣ (b : ℤ) - (h : ℤ) := by
        rw [← hmod]; exact ⟨(b / R : ℕ), by have := Nat.div_add_mod b R; omega⟩
      have hdvd2 : (R : ℤ) ∣ (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) :=
        ⟨(qY : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ), by push_cast [hqY]; ring⟩
      have hdvd : (R : ℤ) ∣ (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) := by
        rw [show (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) =
          ((b : ℤ) - (h : ℤ)) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) by ring]
        exact dvd_sub hdvd1 hdvd2
      dsimp [kMap]; linarith [Int.mul_ediv_cancel' hdvd]
    have hk_close : ∀ b ∈ S_h,
        |((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ| ≤ (E : ℝ) := by
      intro b hb
      have hdist : |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| ≤ (E : ℝ) / (Y : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hmul := mul_le_mul_of_nonneg_left hdist hYpos.le
      have hrew1 : (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| =
          |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
        calc (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)|
            = |(Y : ℝ)| * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| := by
              rw [abs_of_pos hYpos]
          _ = |(Y : ℝ) * (((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ))| :=
              (abs_mul _ _).symm
          _ = |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
              congr 1; field_simp [hYpos.ne']; ring
      rw [hrew1, mul_div_cancel₀ _ hYpos.ne'] at hmul
      have heqR : (b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ) =
          ((R : ℤ) * kMap b + (h : ℤ) : ℝ) := by exact_mod_cast hk_eq b hb
      rwa [heqR] at hmul
    have hk_inj : Set.InjOn kMap S_h := by
      intro b₁ hb₁ b₂ hb₂ hkeq
      have h1 := hk_eq b₁ hb₁; have h2 := hk_eq b₂ hb₂; rw [hkeq] at h1
      have hdiff : (b₁ : ℤ) - (b₂ : ℤ) =
          (Y : ℤ) * (round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)) := by linarith
      have hb1_lt : b₁ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
      have hb2_lt : b₂ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
      set md : ℤ := round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)
      have hm0 : md = 0 := by
        by_contra hnz
        have h1ge : (1 : ℤ) ≤ |md| := Int.one_le_abs hnz
        have hYle : (Y : ℤ) ≤ |(Y : ℤ) * md| := by
          rw [abs_mul, abs_of_pos (show (0 : ℤ) < (Y : ℤ) by dsimp [Y]; positivity)]; nlinarith
        rw [← hdiff] at hYle
        have hltY : |(b₁ : ℤ) - (b₂ : ℤ)| < (Y : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      change md = 0 at hm0; rw [hm0, mul_zero] at hdiff; omega
    by_cases hemp : S_h = ∅
    · simp [hemp]
    · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub_Icc : S_h.image kMap ⊆ Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1) := by
        intro km hkm
        rcases Finset.mem_image.mp hkm with ⟨b, hb, rfl⟩
        have hc1 := hk_close b hb; have hc0 := hk_close b₀ hb₀
        have htri : |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| ≤ 2 * (E : ℝ) := by
          have heq : ((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ) =
              (((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ) -
                (((R : ℤ) * kMap b₀ + (h : ℤ) : ℝ) - (Y : ℝ) * θ) := by push_cast; ring
          rw [heq]; exact (abs_sub _ _).trans (by linarith)
        have hlt2R : |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 * (R : ℝ) := by
          have hER : (E : ℝ) < (R : ℝ) := by exact_mod_cast hE_lt
          linarith
        rw [abs_mul, Int.cast_natCast, abs_of_pos (by exact_mod_cast hRpos)] at hlt2R
        have habs_lt2 : |((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 := by
          nlinarith [show (0 : ℝ) < (R : ℝ) by exact_mod_cast hRpos]
        have habsZ : |kMap b - kMap b₀| < 2 := by exact_mod_cast habs_lt2
        rw [Finset.mem_Icc]; rw [abs_lt] at habsZ; omega
      have hcard_nat : S_h.card ≤ 3 := by
        calc S_h.card = (S_h.image kMap).card := (Finset.card_image_of_injOn hk_inj).symm
          _ ≤ (Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1)).card := Finset.card_le_card hsub_Icc
          _ = 3 := by rw [Int.card_Icc]; omega
      exact_mod_cast hcard_nat
  have hpart :
      ∑ b ∈ arcGridPts Y E θ, (F10 a₀ e₁ ((b : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) =
        ∑ h ∈ Finset.range R,
          (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
            (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) := by
    have hpt_per : ∀ b : ℕ,
        (F10 a₀ e₁ ((b : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) =
        (F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) := by
      intro b
      have hdiv : (b : ℝ) / (R : ℝ) = ((b % R : ℕ) : ℝ) / (R : ℝ) + (((b / R : ℕ) : ℤ) : ℝ) := by
        have hdR : (b : ℝ) = (R : ℝ) * ((b / R : ℕ) : ℝ) + ((b % R : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod b R).symm
        have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast hRpos.ne'
        rw [hdR, Int.cast_natCast]; field_simp [hRne]; ring
      rw [hdiv, F10_periodic]
    rw [Finset.sum_congr rfl (fun b _ => hpt_per b)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => b % R) (t := Finset.range R)
      (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hRpos))]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hc : ∑ b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
          (F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) =
        ∑ _b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
          (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) :=
      Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  calc ∑ h ∈ Finset.range R,
        (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
          (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154)
      ≤ ∑ h ∈ Finset.range R, 3 * (F10 a₀ e₁ (0 + (h : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) := by
        refine Finset.sum_le_sum fun h hh => ?_
        simp only [zero_add]
        exact mul_le_mul_of_nonneg_right (hfiber h hh) (Real.rpow_nonneg (F10_nonneg a₀ e₁ _) _)
    _ = 3 * ∑ h ∈ Finset.range R, (F10 a₀ e₁ (0 + (h : ℝ) / (R : ℝ))) ^ ((235 : ℝ) / 154) := by
        rw [← Finset.mul_sum]
    _ ≤ 3 * (2 * (R : ℝ) ^ ((1679 : ℝ) / 12320)) :=
        mul_le_mul_of_nonneg_left (moment_235_154_bound_F10_prop92 a₀ ha₀ e₁ 0) (by norm_num)
    _ = 6 * (R : ℝ) ^ ((1679 : ℝ) / 12320) := by ring

/-- **Unified `L^{235/154}` Hybrid Well-Spaced Bound**:
For any `a₀ < 10`, `1 ≤ k`, `1 ≤ E`, `0 < δ ≤ 1`, and any `δ`-separated family `(S, θ)`,
`∑ i ∈ S, ∑ b ∈ arcGridPts (10^k) E (θ i), F10 a₀ k (b / 10^k)^(235/154) ≤`
`400000 * (4 + 3*k)^2 * ((E / δ)^(1679/12320) + (E / δ) / (10^k)^(10641/12320))`. -/
theorem hybrid_pstar_well_spaced_le {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k E : ℕ} (hk : 1 ≤ k) (hE : 1 ≤ E) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (θ : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (θ i - θ j)) :
    ∑ i ∈ S, ∑ b ∈ arcGridPts (10 ^ k) E (θ i),
        (F10 a₀ k ((b : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) ≤
      400000 * (4 + 3 * (k : ℝ)) ^ 2 *
        (((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) +
          ((E : ℝ) / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320)) := by
  classical
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  by_cases hlarge : (Y : ℝ) / 10 ≤ (E : ℝ) / δ
  · have hswap :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) =
          ∑ b ∈ Finset.range Y,
            (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
              (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) := by
      have h1 : ∀ i ∈ S,
          ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) =
            ∑ b ∈ Finset.range Y,
              if distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ) then
                (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154)
              else 0 := by
        intro i _; unfold arcGridPts; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hmult_le : ∀ b ∈ Finset.range Y,
        (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) ≤
          96 * ((E : ℝ) / (δ * (Y : ℝ))) := by
      intro b _
      have hc := card_centers_near_point_le (E := E) hY1 hδ S θ hsep ((b : ℝ) / (Y : ℝ))
      have h10 : (1 : ℝ) ≤ 10 * ((E : ℝ) / (δ * (Y : ℝ))) := by
        have hdiv : (1 : ℝ) / 10 ≤ ((E : ℝ) / δ) / (Y : ℝ) := (le_div_iff₀ hYpos).mpr (by linarith)
        have heq : ((E : ℝ) / δ) / (Y : ℝ) = (E : ℝ) / (δ * (Y : ℝ)) := by ring
        rw [heq] at hdiv; linarith
      have h4 : 4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) = 16 * ((E : ℝ) / (δ * (Y : ℝ))) + 8 := by ring
      linarith
    have hexp_id : ((E : ℝ) / (δ * (Y : ℝ))) * (Y : ℝ) ^ ((1679 : ℝ) / 12320) =
        ((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320) := by
      have hsum : (Y : ℝ) ^ ((1679 : ℝ) / 12320) * (Y : ℝ) ^ ((10641 : ℝ) / 12320) = (Y : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      have hpos1 : (0 : ℝ) < (Y : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hδ.ne' hYpos.ne') hpos1.ne']
      calc (E : ℝ) * (Y : ℝ) ^ ((1679 : ℝ) / 12320) * (Y : ℝ) ^ ((10641 : ℝ) / 12320)
          = (E : ℝ) * ((Y : ℝ) ^ ((1679 : ℝ) / 12320) * (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by ring
        _ = (E : ℝ) * (Y : ℝ) := by rw [hsum]
        _ = (E : ℝ) / δ * (δ * (Y : ℝ)) := by field_simp [hδ.ne']
    calc ∑ b ∈ Finset.range Y,
          (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
            (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154)
        ≤ ∑ b ∈ Finset.range Y,
            (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * (F10 a₀ k (0 + (b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) := by
          refine Finset.sum_le_sum fun b hb => ?_
          simp only [zero_add]
          exact mul_le_mul_of_nonneg_right (hmult_le b hb) (Real.rpow_nonneg (F10_nonneg a₀ k _) _)
      _ = (96 * ((E : ℝ) / (δ * (Y : ℝ)))) *
            ∑ b ∈ Finset.range Y, (F10 a₀ k (0 + (b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) := by
          rw [← Finset.mul_sum]
      _ ≤ (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * (2 * (Y : ℝ) ^ ((1679 : ℝ) / 12320)) :=
          mul_le_mul_of_nonneg_left (moment_235_154_bound_F10_prop92 a₀ ha₀ k 0) (by positivity)
      _ = 192 * (((E : ℝ) / (δ * (Y : ℝ))) * (Y : ℝ) ^ ((1679 : ℝ) / 12320)) := by ring
      _ = 192 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by rw [hexp_id]
      _ ≤ 400000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) + ((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by
          have hk1 : (1 : ℝ) ≤ (4 + 3 * (k : ℝ)) ^ 2 := by
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
          nlinarith only [hk1, h1, h2]
  · push Not at hlarge
    have hE_lt_Y10 : (E : ℝ) < (Y : ℝ) / 10 := by
      have hE_le : (E : ℝ) ≤ (E : ℝ) / δ := (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (Nat.cast_nonneg E) hδ1)
      linarith
    have hE_lt_pow : E < 10 ^ (k - 1) := by
      have hY10 : (Y : ℝ) / 10 = ((10 ^ (k - 1) : ℕ) : ℝ) := by
        dsimp [Y]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        push_cast; ring
      rw [hY10] at hE_lt_Y10; exact_mod_cast hE_lt_Y10
    set e₁ : ℕ := Nat.log 10 E + 1
    have he₁_lt_k : e₁ < k := by
      have := Nat.log_lt_of_lt_pow (by omega) hE_lt_pow; dsimp [e₁]; omega
    set u₁ : ℕ := k - e₁
    have hu₁_ge1 : 1 ≤ u₁ := by dsimp [u₁]; omega
    have hu₁_add : u₁ + e₁ = k := Nat.sub_add_cancel he₁_lt_k.le
    have hE_lt_10e : E < 10 ^ e₁ := Nat.lt_pow_succ_log_self (by norm_num) E
    have h10e_le_10E : 10 ^ e₁ ≤ 10 * E := by
      dsimp [e₁]; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
    set S' := S.filter (fun i => (arcGridPts Y E (θ i)).Nonempty)
    have hsum_S' :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) =
          ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hne
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hsum_S']
    let pickB : ∀ i ∈ S', { b : ℕ // b ∈ arcGridPts Y E (θ i) ∧
        ∀ b' ∈ arcGridPts Y E (θ i),
          (F10 a₀ u₁ ((b' : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) ≤
            (F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) } := by
      intro i hi
      have hex := Finset.exists_max_image (arcGridPts Y E (θ i))
        (fun b => (F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154)) (Finset.mem_filter.mp hi).2
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let y : ι → ℝ := fun i => if hi : i ∈ S' then ((pickB i hi).1 : ℝ) / (Y : ℝ) else 0
    have hy_arc : ∀ i (hi : i ∈ S'), distInt (y i - θ i) ≤ (E : ℝ) / (Y : ℝ) := by
      intro i hi; dsimp [y]; simp only [hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (pickB i hi).2.1).2
    have hpt_fac : ∀ i (hi : i ∈ S'),
        ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) ≤
          (F10 a₀ u₁ (y i)) ^ ((235 : ℝ) / 154) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)) := by
      intro i hi
      have h1 : ∀ b ∈ arcGridPts Y E (θ i),
          (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) ≤
            (F10 a₀ u₁ (y i)) ^ ((235 : ℝ) / 154) *
              (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) := by
        intro b hb
        conv_lhs => rw [← hu₁_add, F10_add, Real.mul_rpow (F10_nonneg a₀ u₁ _) (F10_nonneg a₀ e₁ _)]
        have harg : (10 : ℝ) ^ u₁ * ((b : ℝ) / (Y : ℝ)) = (b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ) := by
          dsimp [Y]; rw [← hu₁_add, pow_add]; push_cast
          have h10u : (10 : ℝ) ^ u₁ ≠ 0 := by positivity
          field_simp [h10u]
        rw [harg]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (F10_nonneg a₀ e₁ _) _)
        dsimp [y]; simp only [hi, ↓reduceDIte]; exact (pickB i hi).2.2 b hb
      calc ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154)
          ≤ (F10 a₀ u₁ (y i)) ^ ((235 : ℝ) / 154) *
              ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
        _ ≤ (F10 a₀ u₁ (y i)) ^ ((235 : ℝ) / 154) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul_of_nonneg_left (sum_arcGridPts_F10_pstar_mod_pow10_le ha₀ he₁_lt_k.le hE_lt_10e (θ i))
              (Real.rpow_nonneg (F10_nonneg a₀ u₁ _) _)
    have hy_sep : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → δ / 2 ≤ distInt (y i - y j) := by
      intro i hi j hj hne
      have hsep_ij := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      have hdi := hy_arc i hi; have hdj := hy_arc j hj
      have htri : distInt (θ i - θ j) ≤ distInt (y i - θ i) + distInt (y i - y j) + distInt (y j - θ j) := by
        rw [show θ i - θ j = -(y i - θ i) + ((y i - y j) + (y j - θ j)) by ring]
        have h1 := distInt_triangle (-(y i - θ i)) ((y i - y j) + (y j - θ j)); rw [distInt_neg] at h1
        linarith [distInt_triangle (y i - y j) (y j - θ j)]
      have h2EY : 2 * ((E : ℝ) / (Y : ℝ)) ≤ δ / 2 := by
        have h2 : (E : ℝ) < δ * (Y : ℝ) / 10 := by have := (div_lt_iff₀ hδ).mp hlarge; linarith
        have h3 : (E : ℝ) / (Y : ℝ) < δ / 10 := (div_lt_iff₀ hYpos).mpr (by linarith)
        linarith
      linarith
    have hsum_u₁ := sum_F10_pstar_well_spaced_any_sep ha₀ hu₁_ge1 (δ := δ / 2)
      (by positivity) (by linarith) S' y hy_sep
    have h10e_rpow : ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) ≤ 10 * (E : ℝ) ^ ((1679 : ℝ) / 12320) := by
      have hle : ((10 ^ e₁ : ℕ) : ℝ) ≤ 10 * (E : ℝ) := by exact_mod_cast h10e_le_10E
      calc ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)
          ≤ (10 * (E : ℝ)) ^ ((1679 : ℝ) / 12320) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (10 : ℝ) ^ ((1679 : ℝ) / 12320) * (E : ℝ) ^ ((1679 : ℝ) / 12320) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 10 * (E : ℝ) ^ ((1679 : ℝ) / 12320) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (10 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 10 := Real.rpow_one 10
    have hprod1 :
        (E : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / (δ / 2)) ^ ((1679 : ℝ) / 12320) ≤
          2 * ((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) := by
      rw [show 1 / (δ / 2) = 2 * (1 / δ) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      have h2le : (2 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ 2 := by
        calc (2 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc (E : ℝ) ^ ((1679 : ℝ) / 12320) * ((2 : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / δ) ^ ((1679 : ℝ) / 12320))
          ≤ (E : ℝ) ^ ((1679 : ℝ) / 12320) * (2 * (1 / δ) ^ ((1679 : ℝ) / 12320)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
        _ = 2 * ((E : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / δ) ^ ((1679 : ℝ) / 12320)) := by ring
        _ = 2 * ((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div]
    have hprod2 :
        (E : ℝ) ^ ((1679 : ℝ) / 12320) * ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320)) ≤
          20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by
      have hYu : (Y : ℝ) ≤ (10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ) := by
        have hnat : Y ≤ (10 * E) * 10 ^ u₁ := by
          dsimp [Y]; rw [← hu₁_add, pow_add, mul_comm (10 ^ u₁) (10 ^ e₁)]
          exact Nat.mul_le_mul_right (10 ^ u₁) h10e_le_10E
        exact_mod_cast hnat
      have hYu_pow : (Y : ℝ) ^ ((10641 : ℝ) / 12320) ≤
          10 * (E : ℝ) ^ ((10641 : ℝ) / 12320) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by
        calc (Y : ℝ) ^ ((10641 : ℝ) / 12320)
            ≤ ((10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ)) ^ ((10641 : ℝ) / 12320) :=
              Real.rpow_le_rpow (by positivity) hYu (by norm_num)
          _ = (10 : ℝ) ^ ((10641 : ℝ) / 12320) * (E : ℝ) ^ ((10641 : ℝ) / 12320) *
                ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ 10 * (E : ℝ) ^ ((10641 : ℝ) / 12320) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              calc (10 : ℝ) ^ ((10641 : ℝ) / 12320) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 10 := Real.rpow_one 10
      have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
      have hEsum : (E : ℝ) ^ ((1679 : ℝ) / 12320) * (E : ℝ) ^ ((10641 : ℝ) / 12320) = (E : ℝ) := by
        rw [← Real.rpow_add hEpos]; norm_num
      have h10u_pos : (0 : ℝ) < ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
      have hYp : (0 : ℝ) < (Y : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
      rw [show 1 / (δ / 2) = 2 * ((1 : ℝ) / δ) by ring, mul_div_assoc', div_le_iff₀ h10u_pos]
      calc (E : ℝ) ^ ((1679 : ℝ) / 12320) * (2 * (1 / δ))
          = (2 / (δ * (Y : ℝ) ^ ((10641 : ℝ) / 12320))) *
              ((E : ℝ) ^ ((1679 : ℝ) / 12320) * (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by
            field_simp [hδ.ne', hYp.ne']
        _ ≤ (2 / (δ * (Y : ℝ) ^ ((10641 : ℝ) / 12320))) *
              ((E : ℝ) ^ ((1679 : ℝ) / 12320) *
                (10 * (E : ℝ) ^ ((10641 : ℝ) / 12320) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYu_pow (by positivity)) (by positivity)
        _ = (20 / (δ * (Y : ℝ) ^ ((10641 : ℝ) / 12320))) *
              ((E : ℝ) ^ ((1679 : ℝ) / 12320) * (E : ℝ) ^ ((10641 : ℝ) / 12320)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by ring
        _ = 20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320) := by rw [hEsum]; ring
    have hfk : (4 + 3 * (u₁ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 2 := by
      have huk : (u₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show u₁ ≤ k by omega)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154)
        ≤ (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)) *
            ∑ i ∈ S', (F10 a₀ u₁ (y i)) ^ ((235 : ℝ) / 154) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
          linarith [hpt_fac i hi]
      _ ≤ (6 * (10 * (E : ℝ) ^ ((1679 : ℝ) / 12320))) *
            (256 * (4 + 3 * (u₁ : ℝ)) ^ 2 *
              ((1 / (δ / 2)) ^ ((1679 : ℝ) / 12320) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h10e_rpow (by norm_num)) hsum_u₁
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (F10_nonneg a₀ u₁ _) _) (by positivity)
      _ ≤ (60 * (E : ℝ) ^ ((1679 : ℝ) / 12320)) *
            (256 * (4 + 3 * (k : ℝ)) ^ 2 *
              ((1 / (δ / 2)) ^ ((1679 : ℝ) / 12320) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk (by norm_num)) (by positivity)
      _ = 15360 * (4 + 3 * (k : ℝ)) ^ 2 *
            ((E : ℝ) ^ ((1679 : ℝ) / 12320) * (1 / (δ / 2)) ^ ((1679 : ℝ) / 12320) +
              (E : ℝ) ^ ((1679 : ℝ) / 12320) *
                ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((10641 : ℝ) / 12320))) := by ring
      _ ≤ 15360 * (4 + 3 * (k : ℝ)) ^ 2 *
            (2 * ((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) +
              20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320))) :=
          mul_le_mul_of_nonneg_left (add_le_add hprod1 hprod2) (by positivity)
      _ ≤ 400000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) + ((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320)) := by
          have hsq : 0 ≤ (4 + 3 * (k : ℝ)) ^ 2 := by positivity
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((1679 : ℝ) / 12320) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((10641 : ℝ) / 12320) := by positivity
          nlinarith only [hsq, h1, h2]

end PstarWellSpaced

end Maynard2019PrimesMissingDecimalDigit
