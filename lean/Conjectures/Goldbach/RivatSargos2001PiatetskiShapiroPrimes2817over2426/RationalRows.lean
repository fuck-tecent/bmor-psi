import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RivatSargos2001

open Finset

/-- On [1,∞), an increment of x^a increases with the nonnegative exponent a. -/
private theorem increment_le_of_exponent_le {u v a b : ℝ}
    (hu : 1 ≤ u) (huv : u ≤ v) (ha : 0 ≤ a) (hab : a ≤ b) :
    v ^ a - u ^ a ≤ v ^ b - u ^ b := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  have hdiff := sub_nonneg.mpr (Real.rpow_le_rpow hu0.le huv ha)
  have hz := Real.one_le_rpow hu (sub_nonneg.mpr hab)
  have hmono := Real.rpow_le_rpow hu0.le huv (sub_nonneg.mpr hab)
  have factor (x : ℝ) (hx : 0 < x) : x^b = x^a * x^(b-a) := by
    rw [← Real.rpow_add hx, show a+(b-a) = b by ring]
  rw [factor v hv0, factor u hu0]
  nlinarith only [mul_nonneg hdiff (sub_nonneg.mpr hz),
    mul_nonneg (Real.rpow_nonneg hv0.le a) (sub_nonneg.mpr hmono)]

/-- Uniform inverse bound for a power difference on the normalized dyadic box. -/
theorem power_secant_on_box {u v γ : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 8) (hg : 1/2 ≤ γ) (hg1 : γ ≤ 1) :
    v^γ - u^γ ≤ v-u ∧ v-u ≤ 16 * (v^γ - u^γ) := by
  have hg0 : 0 ≤ γ := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  constructor
  · simpa only [Real.rpow_one] using increment_le_of_exponent_le hu huv hg0 hg1
  · have hs := increment_le_of_exponent_le hu huv zero_le_one (show 1 ≤ γ+γ by linarith)
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_add hv0, Real.rpow_add hu0] at hs
    have hsum : v^γ + u^γ ≤ 16 := by
      linarith [Real.rpow_le_self_of_one_le (hu.trans huv) hg1,
        Real.rpow_le_self_of_one_le hu hg1]
    have hd := sub_nonneg.mpr (Real.rpow_le_rpow hu0.le huv hg0)
    nlinarith only [hs, mul_nonneg hd (sub_nonneg.mpr hsum)]

/-- Section 9 of Rivat–Sargos: normalized positive shift and a rational
slope close to the exact one force a positive intercept of size Δ. -/
theorem normalized_intercept {γ δ t y exactSlope slope : ℝ}
    (hg : 1/2 ≤ γ) (hg1 : γ ≤ 1) (hδ : 0 < δ)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hy : 1 ≤ y)
    (hbase : 0 ≤ exactSlope*t) (hsize : exactSlope*t ≤ 8)
    (hlo : δ/2 ≤ (exactSlope*t)^γ - y^γ)
    (hhi : (exactSlope*t)^γ - y^γ ≤ 2*δ)
    (hslope : |slope-exactSlope| ≤ δ/8) :
    δ/4 ≤ slope*t-y ∧ slope*t-y ≤ 33*δ := by
  have hyb : y ≤ exactSlope*t := by
    by_contra! h
    have hpow := Real.rpow_le_rpow hbase h.le (show 0 ≤ γ by linarith)
    linarith
  have hsec := power_secant_on_box hy hyb hsize hg hg1
  have hd := (abs_le.mp hslope)
  have he1 := mul_le_mul_of_nonneg_right hd.1 ht
  have he2 := mul_le_mul_of_nonneg_right hd.2 ht
  have he3 := mul_nonneg hδ.le (sub_nonneg.mpr ht2)
  constructor <;> nlinarith only [he1, he2, he3, hlo, hhi, hsec.1, hsec.2, hδ.le]

/-- Integer labeling the rational lines n₂=(a/b)n₁−d/b. -/
def rowIndex (a b : ℕ) (p : ℕ × ℕ) : ℤ :=
  (a : ℤ) * p.1 - (b : ℤ) * p.2

/-- Explicit form of the rational-line count used in Lemma 7.
Strict positivity of the intercept removes an otherwise spurious +1. -/
theorem rational_row_count (points : Finset (ℕ × ℕ)) {a b : ℕ} {N δ γ exactSlope : ℝ}
    (hb : 0 < b) (hN : 0 < N) (hδ : 0 < δ) (hg : 1/2 ≤ γ) (hg1 : γ ≤ 1)
    (hslope : |(a : ℝ)/b - exactSlope| ≤ δ/8)
    (hbox : ∀ p ∈ points,
      let t : ℝ := p.1/N
      let y : ℝ := p.2/N
      t ≤ 2 ∧ 1 ≤ y ∧ 0 ≤ exactSlope*t ∧ exactSlope*t ≤ 8 ∧
      δ/2 ≤ (exactSlope*t)^γ - y^γ ∧ (exactSlope*t)^γ - y^γ ≤ 2*δ) :
    ((points.image (rowIndex a b)).card : ℝ) ≤ 33 * b * δ * N := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hR : 0 ≤ 33 * (b : ℝ) * δ * N := by positivity
  have hsub : points.image (rowIndex a b) ⊆ Icc (1 : ℤ) ⌊33 * (b : ℝ) * δ * N⌋ := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨ht,hy,hv,hs,hlo,hhi⟩ := hbox p hp
    have hr := normalized_intercept hg hg1 hδ
      (div_nonneg (Nat.cast_nonneg p.1) hN.le) ht hy hv hs hlo hhi hslope
    have hid : ((rowIndex a b p : ℤ) : ℝ) =
        b*N*((a : ℝ)/b*(p.1/N)-p.2/N) := by
      unfold rowIndex
      push_cast
      field_simp
    have hpos : (0 : ℝ) < (rowIndex a b p : ℝ) := by
      rw [hid]
      exact mul_pos (mul_pos hb' hN) ((by positivity : 0 < δ/4).trans_le hr.1)
    have hlint : (0 : ℤ) < rowIndex a b p := by exact_mod_cast hpos
    refine mem_Icc.mpr ⟨by omega, Int.le_floor.mpr ?_⟩
    rw [hid]
    nlinarith only [mul_le_mul_of_nonneg_left hr.2 (mul_pos hb' hN).le]
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  simp only [add_sub_cancel_right] at hc
  have hfl := Int.floor_nonneg.mpr hR
  have hi : ((points.image (rowIndex a b)).card : ℤ) ≤ ⌊33 * (b : ℝ) * δ * N⌋ := by
    omega
  exact (show ((points.image (rowIndex a b)).card : ℝ) ≤ (⌊33 * (b : ℝ) * δ * N⌋ : ℤ) by
    exact_mod_cast hi).trans (Int.floor_le _)


/-- Normalize the exact positive height strip in both integer coordinates. -/
theorem rs_dyadic_gap_coordinates {N H δ γ h₁ h₂ : ℝ} (hN : 0 < N) (hH : 0 < H) (hδ : 0 < δ)
    (hg : 1/2 ≤ γ) (hh₁ : H ≤ h₁) (hh₁' : h₁ ≤ 2*H) (hh₂ : H ≤ h₂) (hh₂' : h₂ ≤ 2*H)
    (p : ℕ × ℕ) (ht : (p.1:ℝ) ≤ 2*N) (hy : N ≤ (p.2:ℝ))
    (hl : δ*H*N^γ ≤ h₁*(p.1:ℝ)^γ-h₂*(p.2:ℝ)^γ)
    (hu : h₁*(p.1:ℝ)^γ-h₂*(p.2:ℝ)^γ ≤ 2*δ*H*N^γ) :
    let z := (h₁/h₂)^(1/γ)*((p.1:ℝ)/N)
    (p.1:ℝ)/N ≤ 2 ∧ 1 ≤ (p.2:ℝ)/N ∧ 0 ≤ z ∧ z ≤ 8 ∧
      δ/2 ≤ z^γ-((p.2:ℝ)/N)^γ ∧ z^γ-((p.2:ℝ)/N)^γ ≤ 2*δ := by
  dsimp only
  have h₁pos := hH.trans_le hh₁
  have h₂pos := hH.trans_le hh₂
  have hγ : 0 < γ := by linarith
  have hr : 0 < h₁/h₂ := div_pos h₁pos h₂pos
  have hNpow := Real.rpow_pos_of_pos hN γ
  have hInv : 1/γ ≤ (2 : ℝ) := (div_le_iff₀ hγ).mpr (by linarith)
  have hratio : h₁/h₂ ≤ 2 := (div_le_iff₀ h₂pos).mpr (by linarith)
  have hlower := Real.rpow_nonneg hr.le (1/γ)
  have hupper : (h₁/h₂)^(1/γ) ≤ 4 := calc
    _ ≤ (2 : ℝ)^(1/γ) := Real.rpow_le_rpow hr.le hratio (by positivity)
    _ ≤ (2 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hInv
    _ = 4 := by norm_num
  have hexact : ((h₁/h₂)^(1/γ))^γ = h₁/h₂ := by
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have ht' := (div_le_iff₀ hN).mpr ht
  have hnt : 0 ≤ (p.1 : ℝ)/N := by positivity
  refine ⟨ht', (one_le_div hN).mpr hy, mul_nonneg hlower hnt, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hupper hnt, ht']
  all_goals
    have hid : h₂*N^γ * (((h₁/h₂)^(1/γ)*((p.1 : ℝ)/N))^γ-((p.2 : ℝ)/N)^γ) =
        h₁*(p.1 : ℝ)^γ-h₂*(p.2 : ℝ)^γ := by
      rw [Real.mul_rpow hlower hnt, hexact, Real.div_rpow (Nat.cast_nonneg _) hN.le,
        Real.div_rpow (Nat.cast_nonneg _) hN.le]
      field_simp
    have hs := mul_pos h₂pos hNpow
  · apply (le_of_mul_le_mul_left (a := h₂*N^γ) (b := δ/2)
        (c := ((h₁/h₂)^(1/γ)*(p.1/N))^γ-(p.2/N)^γ) ?_ hs)
    rw [hid]
    nlinarith only [hl, mul_nonneg (mul_pos hδ hNpow).le (sub_nonneg.mpr hh₂')]
  · apply (le_of_mul_le_mul_left (a := h₂*N^γ)
        (b := ((h₁/h₂)^(1/γ)*(p.1/N))^γ-(p.2/N)^γ) (c := 2*δ) ?_ hs)
    rw [hid]
    nlinarith only [hu, mul_nonneg (mul_pos hδ hNpow).le (sub_nonneg.mpr hh₂)]

/-- Lemma 7 in the original height and length variables.  A lattice point
in the positive dyadic height strip is assigned to the line with integer
label a n₁-b n₂; at most 33 b Δ N such lines are needed. -/
theorem rational_row_count_dyadic (points : Finset (ℕ × ℕ)) {a b : ℕ}
    {N H δ γ h₁ h₂ : ℝ} (hb : 0 < b) (hN : 0 < N) (hH : 0 < H) (hδ : 0 < δ)
    (hg : 1/2 ≤ γ) (hg1 : γ ≤ 1)
    (hh₁ : H ≤ h₁) (hh₁' : h₁ ≤ 2*H) (hh₂ : H ≤ h₂) (hh₂' : h₂ ≤ 2*H)
    (hslope : |(a : ℝ)/b - (h₁/h₂)^(1/γ)| ≤ δ/8)
    (hbox : ∀ p ∈ points, (p.1 : ℝ) ≤ 2*N ∧ N ≤ (p.2 : ℝ) ∧
      δ*H*N^γ ≤ h₁*(p.1 : ℝ)^γ-h₂*(p.2 : ℝ)^γ ∧
      h₁*(p.1 : ℝ)^γ-h₂*(p.2 : ℝ)^γ ≤ 2*δ*H*N^γ) :
    ((points.image (rowIndex a b)).card : ℝ) ≤ 33 * b * δ * N := by
  apply rational_row_count points hb hN hδ hg hg1 hslope
  intro p hp
  obtain ⟨ht,hy,hl,hu⟩ := hbox p hp
  exact rs_dyadic_gap_coordinates hN hH hδ hg hh₁ hh₁' hh₂ hh₂' p ht hy hl hu
end RivatSargos2001
