import Conjectures.Tfc.Tf078.APriori
import Conjectures.Tfc.Tf078.Operator

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

/-! ### Section 1: Rational Weight Functions a_xy, b_xy, m_xy and Monotonicities -/

noncomputable def a_xy (x y : ℝ) : ℝ := 1 / (x ^ 2 + x * y + y ^ 2)

noncomputable def b_xy (x y : ℝ) : ℝ :=
  (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) / (x ^ 2 + x * y + y ^ 2)

noncomputable def m_xy (x y : ℝ) : ℝ :=
  (x + y) * (x ^ 2 * y ^ 2 - 1) / (x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2))

lemma a_xy_symm (x y : ℝ) : a_xy x y = a_xy y x := by dsimp only [a_xy]; ring
lemma b_xy_symm (x y : ℝ) : b_xy x y = b_xy y x := by dsimp only [b_xy]; ring
lemma m_xy_symm (x y : ℝ) : m_xy x y = m_xy y x := by dsimp only [m_xy]; ring

lemma a_xy_anti {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    a_xy x₂ y₂ ≤ a_xy x₁ y₁ := by
  dsimp only [a_xy]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith

lemma b_xy_mono_left {x₁ x₂ y : ℝ} (hx₁ : 0 < x₁) (hy : 0 < y) (hx : x₁ ≤ x₂) :
    b_xy x₁ y ≤ b_xy x₂ y := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  dsimp only [b_xy]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : (x₂ ^ 4 + x₂ ^ 3 * y + x₂ ^ 2 * y ^ 2 + x₂ * y ^ 3 + y ^ 4) * (x₁ ^ 2 + x₁ * y + y ^ 2) -
      (x₁ ^ 4 + x₁ ^ 3 * y + x₁ ^ 2 * y ^ 2 + x₁ * y ^ 3 + y ^ 4) * (x₂ ^ 2 + x₂ * y + y ^ 2) =
      (x₂ - x₁) * (x₂ ^ 2 * y ^ 3 + x₂ ^ 3 * y ^ 2 + x₁ * x₂ * y ^ 3 + 2 * x₁ * x₂ ^ 2 * y ^ 2 +
        x₁ * x₂ ^ 3 * y + x₁ ^ 2 * y ^ 3 + 2 * x₁ ^ 2 * x₂ * y ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 * y +
        x₁ ^ 2 * x₂ ^ 3 + x₁ ^ 3 * y ^ 2 + x₁ ^ 3 * x₂ * y + x₁ ^ 3 * x₂ ^ 2) := by ring
  have hnn : 0 ≤ (x₂ - x₁) * (x₂ ^ 2 * y ^ 3 + x₂ ^ 3 * y ^ 2 + x₁ * x₂ * y ^ 3 + 2 * x₁ * x₂ ^ 2 * y ^ 2 +
      x₁ * x₂ ^ 3 * y + x₁ ^ 2 * y ^ 3 + 2 * x₁ ^ 2 * x₂ * y ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 * y +
      x₁ ^ 2 * x₂ ^ 3 + x₁ ^ 3 * y ^ 2 + x₁ ^ 3 * x₂ * y + x₁ ^ 3 * x₂ ^ 2) := by
    have hdx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hx
    positivity
  linarith

lemma b_xy_mono {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    b_xy x₁ y₁ ≤ b_xy x₂ y₂ := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  calc b_xy x₁ y₁ ≤ b_xy x₂ y₁ := b_xy_mono_left hx₁ hy₁ hx
    _ = b_xy y₁ x₂ := b_xy_symm _ _
    _ ≤ b_xy y₂ x₂ := b_xy_mono_left hy₁ hx₂ hy
    _ = b_xy x₂ y₂ := b_xy_symm _ _

lemma m_xy_anti_left {x₁ x₂ y : ℝ} (hx₁ : 0 < x₁) (hy : 0 < y)
    (hx₁5 : (5 : ℝ) ≤ x₁ ^ 4) (hy5 : (5 : ℝ) ≤ y ^ 4) (hx : x₁ ≤ x₂) :
    m_xy x₂ y ≤ m_xy x₁ y := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  dsimp only [m_xy]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- Factor difference: (m1_num * m2_den - m2_num * m1_den) = y^2 * (x2 - x1) * (pos - neg)
  set P : ℝ := x₁ ^ 2 * x₂ ^ 2 * y ^ 2 * (x₁ * x₂ + x₁ * y + x₂ * y)
  set N : ℝ := x₂ * y ^ 3 + x₂ ^ 2 * y ^ 2 + x₂ ^ 3 * y + x₁ * y ^ 3 + 2 * x₁ * x₂ * y ^ 2 +
      2 * x₁ * x₂ ^ 2 * y + x₁ * x₂ ^ 3 + x₁ ^ 2 * y ^ 2 + 2 * x₁ ^ 2 * x₂ * y + x₁ ^ 2 * x₂ ^ 2 +
      x₁ ^ 3 * y + x₁ ^ 3 * x₂
  have hfac : (x₁ + y) * (x₁ ^ 2 * y ^ 2 - 1) * (x₂ ^ 2 * y ^ 2 * (x₂ ^ 2 + x₂ * y + y ^ 2)) -
      (x₂ + y) * (x₂ ^ 2 * y ^ 2 - 1) * (x₁ ^ 2 * y ^ 2 * (x₁ ^ 2 + x₁ * y + y ^ 2)) =
      y ^ 2 * (x₂ - x₁) * (P - N) := by
    dsimp only [P, N]; ring
  -- Scale by s = min x1 y > 0 with s^4 >= 5
  set s : ℝ := min x₁ y
  have hs_pos : 0 < s := lt_min hx₁ hy
  have hs5 : (5 : ℝ) ≤ s ^ 4 := by
    dsimp only [s]
    rcases min_cases x₁ y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hx₁5
    · exact hy5
  set a : ℝ := x₁ / s
  set b : ℝ := x₂ / s
  set c : ℝ := y / s
  have ha1 : 1 ≤ a := (one_le_div hs_pos).mpr (min_le_left _ _)
  have hb1 : 1 ≤ b := (one_le_div hs_pos).mpr (le_trans (min_le_left _ _) hx)
  have hc1 : 1 ≤ c := (one_le_div hs_pos).mpr (min_le_right _ _)
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hx₁_eq : x₁ = s * a := by dsimp only [a]; field_simp [hs_pos.ne']
  have hx₂_eq : x₂ = s * b := by dsimp only [b]; field_simp [hs_pos.ne']
  have hy_eq : y = s * c := by dsimp only [c]; field_simp [hs_pos.ne']
  have hP_sc : P = s ^ 8 * (a ^ 2 * b ^ 3 * c ^ 3 + a ^ 3 * b ^ 2 * c ^ 3 + a ^ 3 * b ^ 3 * c ^ 2) := by
    dsimp only [P]; rw [hx₁_eq, hx₂_eq, hy_eq]; ring
  have hN_sc : N = s ^ 4 * (b * c ^ 3 + b ^ 2 * c ^ 2 + b ^ 3 * c + a * c ^ 3 + 2 * a * b * c ^ 2 +
      2 * a * b ^ 2 * c + a * b ^ 3 + a ^ 2 * c ^ 2 + 2 * a ^ 2 * b * c + a ^ 2 * b ^ 2 +
      a ^ 3 * c + a ^ 3 * b) := by
    dsimp only [N]; rw [hx₁_eq, hx₂_eq, hy_eq]; ring
  have h15 : b * c ^ 3 + b ^ 2 * c ^ 2 + b ^ 3 * c + a * c ^ 3 + 2 * a * b * c ^ 2 +
      2 * a * b ^ 2 * c + a * b ^ 3 + a ^ 2 * c ^ 2 + 2 * a ^ 2 * b * c + a ^ 2 * b ^ 2 +
      a ^ 3 * c + a ^ 3 * b ≤
      5 * (a ^ 2 * b ^ 3 * c ^ 3 + a ^ 3 * b ^ 2 * c ^ 3 + a ^ 3 * b ^ 3 * c ^ 2) := by
    have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have hab : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha0 ha1
    have ha23 : a ^ 2 ≤ a ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg a) ha1
    have ha13 : a ≤ a ^ 3 := le_trans hab ha23
    have hbb : b ≤ b ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hb0 hb1
    have hb23 : b ^ 2 ≤ b ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg b) hb1
    have hb13 : b ≤ b ^ 3 := le_trans hbb hb23
    have hcc : c ≤ c ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hc0 hc1
    have hc23 : c ^ 2 ≤ c ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg c) hc1
    have hc13 : c ≤ c ^ 3 := le_trans hcc hc23
    have hab_b3 : b ≤ a ^ 2 * b ^ 3 := le_trans hb13 (le_mul_of_one_le_left (pow_nonneg hb0 3) ha2)
    have hab2_b3 : b ^ 2 ≤ a ^ 2 * b ^ 3 := le_trans hb23 (le_mul_of_one_le_left (pow_nonneg hb0 3) ha2)
    have hab3_b3 : b ^ 3 ≤ a ^ 2 * b ^ 3 := le_mul_of_one_le_left (pow_nonneg hb0 3) ha2
    have ha_a3b2 : a ≤ a ^ 3 * b ^ 2 := le_trans ha13 (le_mul_of_one_le_right (pow_nonneg ha0 3) hb2)
    have ha2_a3b2 : a ^ 2 ≤ a ^ 3 * b ^ 2 := le_trans ha23 (le_mul_of_one_le_right (pow_nonneg ha0 3) hb2)
    have ha3_a3b2 : a ^ 3 ≤ a ^ 3 * b ^ 2 := le_mul_of_one_le_right (pow_nonneg ha0 3) hb2
    -- 5 terms <= a^2 * b^3 * c^3
    have t1 : b * c ^ 3 ≤ a ^ 2 * b ^ 3 * c ^ 3 :=
      mul_le_mul_of_nonneg_right hab_b3 (pow_nonneg hc0 3)
    have t2 : b ^ 2 * c ^ 2 ≤ a ^ 2 * b ^ 3 * c ^ 3 :=
      mul_le_mul hab2_b3 hc23 (sq_nonneg c) (by positivity)
    have t3 : b ^ 3 * c ≤ a ^ 2 * b ^ 3 * c ^ 3 :=
      mul_le_mul hab3_b3 hc13 hc0 (by positivity)
    have t4 : a * b * c ^ 2 ≤ a ^ 2 * b ^ 3 * c ^ 3 :=
      mul_le_mul (mul_le_mul hab hb13 hb0 (sq_nonneg a)) hc23 (sq_nonneg c) (by positivity)
    have t5 : a * b ^ 2 * c ≤ a ^ 2 * b ^ 3 * c ^ 3 :=
      mul_le_mul (mul_le_mul hab hb23 (sq_nonneg b) (sq_nonneg a)) hc13 hc0 (by positivity)
    -- 5 terms <= a^3 * b^2 * c^3
    have t6 : a * c ^ 3 ≤ a ^ 3 * b ^ 2 * c ^ 3 :=
      mul_le_mul_of_nonneg_right ha_a3b2 (pow_nonneg hc0 3)
    have t7 : a * b * c ^ 2 ≤ a ^ 3 * b ^ 2 * c ^ 3 :=
      mul_le_mul (mul_le_mul ha13 hbb hb0 (pow_nonneg ha0 3)) hc23 (sq_nonneg c) (by positivity)
    have t8 : a ^ 2 * c ^ 2 ≤ a ^ 3 * b ^ 2 * c ^ 3 :=
      mul_le_mul ha2_a3b2 hc23 (sq_nonneg c) (by positivity)
    have t9 : a ^ 2 * b * c ≤ a ^ 3 * b ^ 2 * c ^ 3 :=
      mul_le_mul (mul_le_mul ha23 hbb hb0 (pow_nonneg ha0 3)) hc13 hc0 (by positivity)
    have t10 : a ^ 3 * c ≤ a ^ 3 * b ^ 2 * c ^ 3 :=
      mul_le_mul ha3_a3b2 hc13 hc0 (by positivity)
    -- 5 terms <= a^3 * b^3 * c^2
    have t11 : a * b ^ 2 * c ≤ a ^ 3 * b ^ 3 * c ^ 2 :=
      mul_le_mul (mul_le_mul ha13 hb23 (sq_nonneg b) (pow_nonneg ha0 3)) hcc hc0 (by positivity)
    have t12 : a * b ^ 3 ≤ a ^ 3 * b ^ 3 * c ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right ha13 (pow_nonneg hb0 3))
        (le_mul_of_one_le_right (by positivity) hc2)
    have t13 : a ^ 2 * b * c ≤ a ^ 3 * b ^ 3 * c ^ 2 :=
      mul_le_mul (mul_le_mul ha23 hb13 hb0 (pow_nonneg ha0 3)) hcc hc0 (by positivity)
    have t14 : a ^ 2 * b ^ 2 ≤ a ^ 3 * b ^ 3 * c ^ 2 :=
      le_trans (mul_le_mul ha23 hb23 (sq_nonneg b) (pow_nonneg ha0 3))
        (le_mul_of_one_le_right (by positivity) hc2)
    have t15 : a ^ 3 * b ≤ a ^ 3 * b ^ 3 * c ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hb13 (pow_nonneg ha0 3))
        (le_mul_of_one_le_right (by positivity) hc2)
    linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  have hPN : 0 ≤ P - N := by
    rw [hP_sc, hN_sc]
    have hP0 : 0 ≤ a ^ 2 * b ^ 3 * c ^ 3 + a ^ 3 * b ^ 2 * c ^ 3 + a ^ 3 * b ^ 3 * c ^ 2 := by positivity
    have hs8 : 5 * s ^ 4 ≤ s ^ 8 := by
      have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
      nlinarith [pow_nonneg hs_pos.le 4]
    have h1 := mul_le_mul_of_nonneg_right hs8 hP0
    have h2 := mul_le_mul_of_nonneg_left h15 (pow_nonneg hs_pos.le 4)
    linarith
  have hdx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hx
  have hprod_nn : 0 ≤ y ^ 2 * (x₂ - x₁) * (P - N) := by positivity
  linarith

lemma m_xy_anti {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hx₁5 : (5 : ℝ) ≤ x₁ ^ 4) (hy₁5 : (5 : ℝ) ≤ y₁ ^ 4) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    m_xy x₂ y₂ ≤ m_xy x₁ y₁ := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  have hx₂5 : (5 : ℝ) ≤ x₂ ^ 4 := le_trans hx₁5 (pow_le_pow_left₀ hx₁.le hx 4)
  calc m_xy x₂ y₂ = m_xy y₂ x₂ := m_xy_symm _ _
    _ ≤ m_xy y₁ x₂ := m_xy_anti_left hy₁ hx₂ hy₁5 hx₂5 hy
    _ = m_xy x₂ y₁ := m_xy_symm _ _
    _ ≤ m_xy x₁ y₁ := m_xy_anti_left hx₁ hy₁ hx₁5 hy₁5 hx

/-! ### Section 2: Weighted Cauchy-Schwarz and Rescaled Integral Equations -/

lemma weighted_cauchy_schwarz {h F W : ℝ → ℝ}
    (hW_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < W r)
    (h1_int : IntegrableOn (fun r : ℝ => (h r) ^ 2 / W r) (Ioo (0 : ℝ) 1))
    (h2_int : IntegrableOn (fun r : ℝ => h r * F r) (Ioo (0 : ℝ) 1))
    (h3_int : IntegrableOn (fun r : ℝ => W r * (F r) ^ 2) (Ioo (0 : ℝ) 1)) :
    (∫ r in Ioo (0 : ℝ) 1, h r * F r) ^ 2 ≤
      (∫ r in Ioo (0 : ℝ) 1, (h r) ^ 2 / W r) * (∫ r in Ioo (0 : ℝ) 1, W r * (F r) ^ 2) := by
  set A : ℝ := ∫ r in Ioo (0 : ℝ) 1, (h r) ^ 2 / W r
  set B : ℝ := ∫ r in Ioo (0 : ℝ) 1, W r * (F r) ^ 2
  set C : ℝ := ∫ r in Ioo (0 : ℝ) 1, h r * F r
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
        0 ≤ t ^ 2 * ((h r) ^ 2 / W r) - 2 * t * (h r * F r) + W r * (F r) ^ 2 := by
      intro r hr
      have hWp := hW_pos r hr
      have hrew : t ^ 2 * ((h r) ^ 2 / W r) - 2 * t * (h r * F r) + W r * (F r) ^ 2 =
          (t * h r - W r * F r) ^ 2 / W r := by field_simp [hWp.ne']; ring
      rw [hrew]; exact div_nonneg (sq_nonneg _) hWp.le
    have h1t : IntegrableOn (fun r : ℝ => t ^ 2 * ((h r) ^ 2 / W r)) (Ioo (0 : ℝ) 1) := h1_int.const_mul (t ^ 2)
    have h2t : IntegrableOn (fun r : ℝ => 2 * t * (h r * F r)) (Ioo (0 : ℝ) 1) := h2_int.const_mul (2 * t)
    have hint : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (t ^ 2 * ((h x) ^ 2 / W x) - 2 * t * (h x * F x) + W x * (F x) ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo hpt
    rw [integral_add (int_sub_pt h1t h2t) h3_int,
      integral_sub h1t h2t,
      integral_const_mul, integral_const_mul] at hint
    exact hint
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo (fun r hr => div_nonneg (sq_nonneg _) (hW_pos r hr).le)
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hne
      have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
      linarith
    rw [hC0, ← hA0]; norm_num
  · have hq := hquad (C / A)
    have hrew : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by field_simp [hApos.ne']; ring
    rw [hrew] at hq
    have hdiv : C ^ 2 / A ≤ B := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at hdiv

private lemma rescaled_integral_eq {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    ∫ s in Ioo (0 : ℝ) R, f s = R * ∫ r in Ioo (0 : ℝ) 1, f (r * R) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hsub := intervalIntegral.integral_comp_mul_right (f := f) (a := (0 : ℝ)) (b := 1) hR.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  have hmul := congrArg (fun z : ℝ => R * z) hsub
  have hrhs : R * (R⁻¹ * ∫ s in (0 : ℝ)..R, f s) = ∫ s in (0 : ℝ)..R, f s := by
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [hrhs] at hmul; exact hmul.symm

private lemma rescaled_ae_Ioo {R : ℝ} (hR : 0 < R) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) R), P s) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), P (r * R) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h ⊢
  let S : Set ℝ := {s : ℝ | ¬ (s ∈ Ioo (0 : ℝ) R → P s)}
  have hsub : {r : ℝ | ¬ (r ∈ Ioo (0 : ℝ) 1 → P (r * R))} ⊆ (fun r : ℝ => R * r) ⁻¹' S := by
    intro r hr
    simp only [Set.mem_setOf_eq, not_forall] at hr
    obtain ⟨hr1, hnp⟩ := hr
    change ¬ (R * r ∈ Ioo (0 : ℝ) R → P (R * r))
    rw [mul_comm R r]
    intro hp; exact hnp (hp ⟨mul_pos hr1.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr1.2⟩)
  have hpre0 : volume ((fun r : ℝ => R * r) ⁻¹' S) = 0 := by
    have hsm : (fun r : ℝ => R * r) = fun r => R • r := rfl
    rw [hsm, Measure.addHaar_preimage_smul volume hR.ne', h, mul_zero]
  exact measure_mono_null hsub hpre0

lemma rescaled_identities {u v : X3 → ℝ} (hu : groundFun u) (hv : groundFun v)
    {R : ℝ} (hR : 0 < R) (rpu : RadProfile u R) (rpv : RadProfile v R) :
    let xFun : ℝ → ℝ := fun r => (rpu.g (r * R)) ^ (2 : ℕ)
    let yFun : ℝ → ℝ := fun r => (rpv.g (r * R)) ^ (2 : ℕ)
    let F : ℝ → ℝ := fun r => r * ((xFun r) ^ 3 - (yFun r) ^ 3)
    Measurable F ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ (1955 / 1000 : ℝ) ^ 6) ∧
    (∫ r in Ioo (0 : ℝ) 1, (r * a_xy (xFun r) (yFun r)) * F r = 0) ∧
    (∫ r in Ioo (0 : ℝ) 1, (r * b_xy (xFun r) (yFun r)) * F r = 0) ∧
    (∫ r in Ioo (0 : ℝ) 1, m_xy (xFun r) (yFun r) * (F r) ^ 2 = R * ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r) := by
  intro xFun yFun F
  have hx_m : Measurable xFun := (rpu.g_meas.comp (measurable_id.mul measurable_const)).pow_const 2
  have hy_m : Measurable yFun := (rpv.g_meas.comp (measurable_id.mul measurable_const)).pow_const 2
  have hF_m : Measurable F := by dsimp only [F]; fun_prop
  have hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ (1955 / 1000 : ℝ) ^ 6 := by
    intro r hr
    have hxu := (pointwise_profile_bounds hu hR rpu hr).2.1
    have hyv := (pointwise_profile_bounds hv hR rpv hr).2.1
    have hx_nn : 0 ≤ xFun r := sq_nonneg _
    have hy_nn : 0 ≤ yFun r := sq_nonneg _
    have hx3 : (xFun r) ^ 3 ≤ (1955 / 1000 : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ hx_nn hxu 3
      linarith [show ((1955 / 1000 : ℝ) ^ 2) ^ 3 = (1955 / 1000 : ℝ) ^ 6 by ring]
    have hy3 : (yFun r) ^ 3 ≤ (1955 / 1000 : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ hy_nn hyv 3
      linarith [show ((1955 / 1000 : ℝ) ^ 2) ^ 3 = (1955 / 1000 : ℝ) ^ 6 by ring]
    dsimp only [F]
    rw [abs_mul, abs_of_pos hr.1]
    have hdiff : |(xFun r) ^ 3 - (yFun r) ^ 3| ≤ (1955 / 1000 : ℝ) ^ 6 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx_nn 3, pow_nonneg hy_nn 3]
    calc r * |(xFun r) ^ 3 - (yFun r) ^ 3| ≤ 1 * (1955 / 1000 : ℝ) ^ 6 :=
          mul_le_mul hr.2.le hdiff (abs_nonneg _) (by norm_num)
      _ = (1955 / 1000 : ℝ) ^ 6 := one_mul _
  -- Equal energies: EFun u = EFun v => AFun u = AFun v and BFun u = BFun v
  obtain ⟨_, _, _, _, hBu, _, _, hEu, _⟩ := ground_identities hu
  obtain ⟨_, _, _, _, hBv, _, _, hEv, _⟩ := ground_identities hv
  have hE_eq : EFun u = EFun v := le_antisymm (hu.2.2.2 v hv.1) (hv.2.2.2 u hu.1)
  have hA_eq : AFun u = AFun v := by linarith
  have hB_eq : BFun u = BFun v := by linarith
  have hint_x : IntegrableOn (fun r : ℝ => r ^ 2 * xFun r) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul hx_m).aestronglyMeasurable ((1955 / 1000 : ℝ) ^ 2)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))]
        have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 := (pointwise_profile_bounds hu hR rpu hr).2.1
        nlinarith [sq_nonneg (rpu.g (r * R))])))
  have hint_y : IntegrableOn (fun r : ℝ => r ^ 2 * yFun r) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul hy_m).aestronglyMeasurable ((1955 / 1000 : ℝ) ^ 2)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))]
        have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 := (pointwise_profile_bounds hv hR rpv hr).2.1
        nlinarith [sq_nonneg (rpv.g (r * R))])))
  have horth_a : ∫ r in Ioo (0 : ℝ) 1, (r * a_xy (xFun r) (yFun r)) * F r = 0 := by
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1, (r * a_xy (xFun r) (yFun r)) * F r = r ^ 2 * xFun r - r ^ 2 * yFun r := by
      intro r hr
      have hx_pos : 0 < xFun r := by
        have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
      have hy_pos : 0 < yFun r := by
        have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
      dsimp only [a_xy, F]
      have hden : xFun r ^ 2 + xFun r * yFun r + yFun r ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub hint_x hint_y]
    have hAu_sc : AFun u = 4 * Real.pi * R ^ 3 * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * xFun r := by
      rw [rpu.A_eq, rescaled_integral_eq hR (fun s => s ^ 2 * (rpu.g s) ^ (2 : ℕ))]
      have hrew : (fun r : ℝ => (r * R) ^ 2 * (rpu.g (r * R)) ^ (2 : ℕ)) = fun r => R ^ 2 * (r ^ 2 * xFun r) := by
        ext r; dsimp only [xFun]; ring
      rw [hrew, integral_const_mul]; ring
    have hAv_sc : AFun v = 4 * Real.pi * R ^ 3 * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * yFun r := by
      rw [rpv.A_eq, rescaled_integral_eq hR (fun s => s ^ 2 * (rpv.g s) ^ (2 : ℕ))]
      have hrew : (fun r : ℝ => (r * R) ^ 2 * (rpv.g (r * R)) ^ (2 : ℕ)) = fun r => R ^ 2 * (r ^ 2 * yFun r) := by
        ext r; dsimp only [yFun]; ring
      rw [hrew, integral_const_mul]; ring
    have hfac : 4 * Real.pi * R ^ 3 ≠ 0 := by positivity
    rw [hAu_sc, hAv_sc] at hA_eq
    have heq := mul_left_cancel₀ hfac hA_eq
    linarith
  have hint_x5 : IntegrableOn (fun r : ℝ => r ^ 2 * (xFun r) ^ 5) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (hx_m.pow_const 5)).aestronglyMeasurable ((1955 / 1000 : ℝ) ^ 10)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg (sq_nonneg _) 5))]
        have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 := pow_le_pow_left₀ (sq_nonneg _) (pointwise_profile_bounds hu hR rpu hr).2.1 5
        have h3 : ((1955 / 1000 : ℝ) ^ 2) ^ 5 = (1955 / 1000 : ℝ) ^ 10 := by ring
        nlinarith [pow_nonneg (sq_nonneg (rpu.g (r * R))) 5])))
  have hint_y5 : IntegrableOn (fun r : ℝ => r ^ 2 * (yFun r) ^ 5) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((continuous_id.pow 2).measurable.mul (hy_m.pow_const 5)).aestronglyMeasurable ((1955 / 1000 : ℝ) ^ 10)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg (sq_nonneg _) 5))]
        have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 := pow_le_pow_left₀ (sq_nonneg _) (pointwise_profile_bounds hv hR rpv hr).2.1 5
        have h3 : ((1955 / 1000 : ℝ) ^ 2) ^ 5 = (1955 / 1000 : ℝ) ^ 10 := by ring
        nlinarith [pow_nonneg (sq_nonneg (rpv.g (r * R))) 5])))
  have horth_b : ∫ r in Ioo (0 : ℝ) 1, (r * b_xy (xFun r) (yFun r)) * F r = 0 := by
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1, (r * b_xy (xFun r) (yFun r)) * F r = r ^ 2 * (xFun r) ^ 5 - r ^ 2 * (yFun r) ^ 5 := by
      intro r hr
      have hx_pos : 0 < xFun r := by
        have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
      have hy_pos : 0 < yFun r := by
        have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
      dsimp only [b_xy, F]
      have hden : xFun r ^ 2 + xFun r * yFun r + yFun r ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub hint_x5 hint_y5]
    have hBu_sc : BFun u = 4 * Real.pi * R ^ 3 * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * (xFun r) ^ 5 := by
      rw [rpu.B_eq, rescaled_integral_eq hR (fun s => s ^ 2 * (rpu.g s) ^ (10 : ℕ))]
      have hrew : (fun r : ℝ => (r * R) ^ 2 * (rpu.g (r * R)) ^ (10 : ℕ)) = fun r => R ^ 2 * (r ^ 2 * (xFun r) ^ 5) := by
        ext r; dsimp only [xFun]; ring
      rw [hrew, integral_const_mul]; ring
    have hBv_sc : BFun v = 4 * Real.pi * R ^ 3 * ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * (yFun r) ^ 5 := by
      rw [rpv.B_eq, rescaled_integral_eq hR (fun s => s ^ 2 * (rpv.g s) ^ (10 : ℕ))]
      have hrew : (fun r : ℝ => (r * R) ^ 2 * (rpv.g (r * R)) ^ (10 : ℕ)) = fun r => R ^ 2 * (r ^ 2 * (yFun r) ^ 5) := by
        ext r; dsimp only [yFun]; ring
      rw [hrew, integral_const_mul]; ring
    have hfac : 4 * Real.pi * R ^ 3 ≠ 0 := by positivity
    rw [hBu_sc, hBv_sc] at hB_eq
    have heq := mul_left_cancel₀ hfac hB_eq
    linarith
  -- Rescaled EL equation: m_xy (xFun r) (yFun r) * F r = R * T_op F r a.e. on Ioo 0 1
  have hel_diff : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
      m_xy (xFun r) (yFun r) * F r = R * T_op F r := by
    have hel_u := rescaled_ae_Ioo hR rpu.el_ae
    have hel_v := rescaled_ae_Ioo hR rpv.el_ae
    have hmem : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), r ∈ Ioo (0 : ℝ) 1 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun _ h => h))
    filter_upwards [hel_u, hel_v, hmem] with r hu_r hv_r hr
    have hx_pos : 0 < xFun r := by
      have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
    have hy_pos : 0 < yFun r := by
      have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
    have hpot_diff : r * (potRad rpu.g R (r * R) - potRad rpv.g R (r * R)) = R * T_op F r := by
      dsimp only [potRad, T_op]
      have hsc_u : ∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r * R + s) / (r * R - s)|) * (rpu.g s) ^ (6 : ℕ) =
          R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3) := by
        rw [rescaled_integral_eq hR (fun s => s * Real.log (|(r * R + s) / (r * R - s)|) * (rpu.g s) ^ (6 : ℕ))]
        have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
            (t * R) * Real.log (|(r * R + t * R) / (r * R - t * R)|) * (rpu.g (t * R)) ^ (6 : ℕ) =
              R * (Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3)) := by
          intro t _
          have hrat : (r * R + t * R) / (r * R - t * R) = (r + t) / (r - t) := by
            have h1 : r * R + t * R = (r + t) * R := by ring
            have h2 : r * R - t * R = (r - t) * R := by ring
            rw [h1, h2, mul_div_mul_right _ _ hR.ne']
          rw [hrat]; dsimp only [xFun]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]; ring
      have hsc_v : ∫ s in Ioo (0 : ℝ) R, s * Real.log (|(r * R + s) / (r * R - s)|) * (rpv.g s) ^ (6 : ℕ) =
          R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3) := by
        rw [rescaled_integral_eq hR (fun s => s * Real.log (|(r * R + s) / (r * R - s)|) * (rpv.g s) ^ (6 : ℕ))]
        have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
            (t * R) * Real.log (|(r * R + t * R) / (r * R - t * R)|) * (rpv.g (t * R)) ^ (6 : ℕ) =
              R * (Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3)) := by
          intro t _
          have hrat : (r * R + t * R) / (r * R - t * R) = (r + t) / (r - t) := by
            have h1 : r * R + t * R = (r + t) * R := by ring
            have h2 : r * R - t * R = (r - t) * R := by ring
            rw [h1, h2, mul_div_mul_right _ _ hR.ne']
          rw [hrat]; dsimp only [yFun]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]; ring
      have hint_u : IntegrableOn (fun t : ℝ => Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3)) (Ioo (0 : ℝ) 1) := by
        refine ((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1955 / 1000 : ℝ) ^ 6)
          (hx_m.pow_const 3).aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall (fun t => by ring))
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) 3)]
          have h1 := pow_le_pow_left₀ (sq_nonneg _) (pointwise_profile_bounds hu hR rpu ht).2.1 3
          linarith [show ((1955 / 1000 : ℝ) ^ 2) ^ 3 = (1955 / 1000 : ℝ) ^ 6 by ring])
      have hint_v : IntegrableOn (fun t : ℝ => Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3)) (Ioo (0 : ℝ) 1) := by
        refine ((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1955 / 1000 : ℝ) ^ 6)
          (hy_m.pow_const 3).aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall (fun t => by ring))
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) 3)]
          have h1 := pow_le_pow_left₀ (sq_nonneg _) (pointwise_profile_bounds hv hR rpv ht).2.1 3
          linarith [show ((1955 / 1000 : ℝ) ^ 2) ^ 3 = (1955 / 1000 : ℝ) ^ 6 by ring])
      rw [hsc_u, hsc_v]
      have hsub_int : (∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3)) -
          (∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3)) =
          ∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * F t := by
        rw [← integral_sub hint_u hint_v]
        refine setIntegral_congr_fun measurableSet_Ioo (fun t _ => by dsimp only [F]; ring)
      rw [show r * (1 / (Real.pi * (r * R)) * (R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3)) -
          1 / (Real.pi * (r * R)) * (R ^ 2 * ∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3))) =
          (R / Real.pi) * ((∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (xFun t) ^ 3)) -
            (∫ t in Ioo (0 : ℝ) 1, Real.log (|(r + t) / (r - t)|) * (t * (yFun t) ^ 3))) by
          field_simp [Real.pi_pos.ne', hr.1.ne', hR.ne'], hsub_int]
      ring
    rw [← hpot_diff, ← hu_r, ← hv_r]
    have hx4 : (rpu.g (r * R)) ^ (4 : ℕ) = (xFun r) ^ 2 := by dsimp only [xFun]; ring
    have hy4 : (rpv.g (r * R)) ^ (4 : ℕ) = (yFun r) ^ 2 := by dsimp only [yFun]; ring
    rw [hx4, hy4]
    dsimp only [m_xy, F]
    have hden1 : (xFun r) ^ 2 ≠ 0 := (pow_pos hx_pos 2).ne'
    have hden2 : (yFun r) ^ 2 ≠ 0 := (pow_pos hy_pos 2).ne'
    have hden3 : (xFun r) ^ 2 + xFun r * yFun r + (yFun r) ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2, hden3]; ring
  have hel_energy : ∫ r in Ioo (0 : ℝ) 1, m_xy (xFun r) (yFun r) * (F r) ^ 2 =
      R * ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [ae_restrict_iff' measurableSet_Ioo] at hel_diff
    filter_upwards [hel_diff] with r hr hmem
    have h1 : m_xy (xFun r) (yFun r) * (F r) ^ 2 = F r * (m_xy (xFun r) (yFun r) * F r) := by ring
    rw [h1, hr hmem]; ring
  exact ⟨hF_m, hF_bdd, horth_a, horth_b, hel_energy⟩

/-! ### Section 3: Pure-Int Scaled Interval Certificate Verifier -/

private def SInt : ℤ := 1000000
private def x0LoInt : ℤ := 1495348
private def M2UbInt : ℤ := 3822025
private def QDenInt : ℤ := 128000

private def q1Num (a : Fin 5) : ℤ :=
  match a.val with
  | 0 => 347758
  | 1 => -234360
  | 2 => -24444
  | 3 => 113256
  | _ => -72930

private def q2Num (a : Fin 5) : ℤ :=
  match a.val with
  | 0 => -931747
  | 1 => 4047380
  | 2 => -5278266
  | 3 => 3083652
  | _ => -790075

private lemma q1Num_eq_q1Q (a : Fin 5) : (q1Num a : ℚ) / (QDenInt : ℚ) = q1Q a := by
  fin_cases a <;> simp [q1Num, q1Q, QDenInt] <;> norm_num

private lemma q2Num_eq_q2Q (a : Fin 5) : (q2Num a : ℚ) / (QDenInt : ℚ) = q2Q a := by
  fin_cases a <;> simp [q2Num, q2Q, QDenInt] <;> norm_num

private def fdiv (a b : ℤ) : ℤ := Int.ediv a b
private def cdiv (a b : ℤ) : ℤ := Int.ediv (a + b - 1) b

private lemma fdiv_le_real {a b : ℤ} (hb : 0 < b) :
    ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : Int.ediv a b * b + Int.emod a b = a := Int.ediv_mul_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a hb.ne'
  have h3 : Int.ediv a b * b ≤ a := by linarith
  exact_mod_cast h3

private lemma real_le_cdiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : Int.ediv (a + b - 1) b * b + Int.emod (a + b - 1) b = a + b - 1 :=
    Int.ediv_mul_add_emod (a + b - 1) b
  have h2 : Int.emod (a + b - 1) b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have h3 : a ≤ Int.ediv (a + b - 1) b * b := by linarith
  exact_mod_cast h3

private def qBoundsInt (c : Fin 5 → ℤ) (k M_r : ℕ) : ℤ × ℤ :=
  let D : ℤ := 2 * (M_r : ℤ) * (M_r : ℤ)
  let tm : ℤ := (k : ℤ) * (k : ℤ) + ((k : ℤ) + 1) * ((k : ℤ) + 1)
  let ht : ℤ := 2 * (k : ℤ) + 1
  let D2 := D * D
  let D3 := D2 * D
  let D4 := D3 * D
  let tm2 := tm * tm
  let tm3 := tm2 * tm
  let tm4 := tm3 * tm
  let ht2 := ht * ht
  let ht3 := ht2 * ht
  let ht4 := ht3 * ht
  let c0 := c 0; let c1 := c 1; let c2 := c 2; let c3 := c 3; let c4 := c 4
  let n0 := c0 * D4 + c1 * tm * D3 + c2 * tm2 * D2 + c3 * tm3 * D + c4 * tm4
  let n1 := (c1 * D3 + 2 * c2 * tm * D2 + 3 * c3 * tm2 * D + 4 * c4 * tm3) * ht
  let n2 := (c2 * D2 + 3 * c3 * tm * D + 6 * c4 * tm2) * ht2
  let n3 := (c3 * D + 4 * c4 * tm) * ht3
  let n4 := c4 * ht4
  let err := |n1| + |n2| + |n3| + |n4|
  let den := QDenInt * D4
  (fdiv ((n0 - err) * SInt) den, cdiv ((n0 + err) * SInt) den)

private lemma qBoundsInt_sound (c : Fin 5 → ℤ) {k M_r : ℕ} (hMr : 0 < M_r)
    {r : ℝ} (hr_lo : (k : ℝ) / (M_r : ℝ) ≤ r) (hr_hi : r ≤ ((k : ℝ) + 1) / (M_r : ℝ)) :
    let bnd := qBoundsInt c k M_r
    (bnd.1 : ℝ) / (SInt : ℝ) ≤ ∑ a : Fin 5, ((c a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val ∧
    ∑ a : Fin 5, ((c a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val ≤ (bnd.2 : ℝ) / (SInt : ℝ) := by
  have hMrR : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hMr
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) / (M_r : ℝ) := by positivity
  have hr_nn : 0 ≤ r := le_trans hk_nn hr_lo
  set D : ℤ := 2 * (M_r : ℤ) * (M_r : ℤ)
  set tm : ℤ := (k : ℤ) * (k : ℤ) + ((k : ℤ) + 1) * ((k : ℤ) + 1)
  set ht : ℤ := 2 * (k : ℤ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hht_pos : (0 : ℝ) < (ht : ℝ) := by dsimp only [ht]; positivity
  set t : ℝ := r ^ 2
  set tmR : ℝ := (tm : ℝ) / (D : ℝ)
  set htR : ℝ := (ht : ℝ) / (D : ℝ)
  set δ : ℝ := t - tmR
  have hδ_le : |δ| ≤ htR := by
    have ht_lo : ((k : ℝ) / (M_r : ℝ)) ^ 2 ≤ t := pow_le_pow_left₀ hk_nn hr_lo 2
    have ht_hi : t ≤ (((k : ℝ) + 1) / (M_r : ℝ)) ^ 2 := pow_le_pow_left₀ hr_nn hr_hi 2
    have hlo_eq : tmR - htR = ((k : ℝ) / (M_r : ℝ)) ^ 2 := by
      dsimp only [tmR, htR, tm, ht, D]; push_cast; field_simp [hMrR.ne']; ring
    have hhi_eq : tmR + htR = (((k : ℝ) + 1) / (M_r : ℝ)) ^ 2 := by
      dsimp only [tmR, htR, tm, ht, D]; push_cast; field_simp [hMrR.ne']; ring
    rw [abs_le]; constructor <;> linarith
  have hQ_eq : ∑ a : Fin 5, ((c a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val =
      ((c 0 : ℝ) + (c 1 : ℝ) * tmR + (c 2 : ℝ) * tmR ^ 2 + (c 3 : ℝ) * tmR ^ 3 + (c 4 : ℝ) * tmR ^ 4 +
      ((c 1 : ℝ) + 2 * (c 2 : ℝ) * tmR + 3 * (c 3 : ℝ) * tmR ^ 2 + 4 * (c 4 : ℝ) * tmR ^ 3) * δ +
      ((c 2 : ℝ) + 3 * (c 3 : ℝ) * tmR + 6 * (c 4 : ℝ) * tmR ^ 2) * δ ^ 2 +
      ((c 3 : ℝ) + 4 * (c 4 : ℝ) * tmR) * δ ^ 3 +
      (c 4 : ℝ) * δ ^ 4) / (QDenInt : ℝ) := by
    have ht_eq : r ^ 2 = tmR + δ := by dsimp only [δ, t]; ring
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    change (c 0 : ℝ) / (QDenInt : ℝ) + ((c 1 : ℝ) / (QDenInt : ℝ)) * r ^ 2 +
      ((c 2 : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ 2 + ((c 3 : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ 3 +
      ((c 4 : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ 4 = _
    rw [ht_eq]; ring
  set n0 : ℤ := c 0 * (D * D * D * D) + c 1 * tm * (D * D * D) + c 2 * (tm * tm) * (D * D) +
      c 3 * (tm * tm * tm) * D + c 4 * (tm * tm * tm * tm)
  set n1 : ℤ := (c 1 * (D * D * D) + 2 * c 2 * tm * (D * D) + 3 * c 3 * (tm * tm) * D +
      4 * c 4 * (tm * tm * tm)) * ht
  set n2 : ℤ := (c 2 * (D * D) + 3 * c 3 * tm * D + 6 * c 4 * (tm * tm)) * (ht * ht)
  set n3 : ℤ := (c 3 * D + 4 * c 4 * tm) * (ht * ht * ht)
  set n4 : ℤ := c 4 * (ht * ht * ht * ht)
  set err : ℤ := |n1| + |n2| + |n3| + |n4|
  set den : ℤ := QDenInt * (D * D * D * D)
  have hden_pos : 0 < den := by dsimp only [den, QDenInt]; positivity
  have hQ_in : ((n0 - err : ℤ) : ℝ) / (den : ℝ) ≤ ∑ a : Fin 5, ((c a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val ∧
      ∑ a : Fin 5, ((c a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val ≤ ((n0 + err : ℤ) : ℝ) / (den : ℝ) := by
    rw [hQ_eq]
    set d0 := (c 0 : ℝ) + (c 1 : ℝ) * tmR + (c 2 : ℝ) * tmR ^ 2 + (c 3 : ℝ) * tmR ^ 3 + (c 4 : ℝ) * tmR ^ 4
    set d1 := (c 1 : ℝ) + 2 * (c 2 : ℝ) * tmR + 3 * (c 3 : ℝ) * tmR ^ 2 + 4 * (c 4 : ℝ) * tmR ^ 3
    set d2 := (c 2 : ℝ) + 3 * (c 3 : ℝ) * tmR + 6 * (c 4 : ℝ) * tmR ^ 2
    set d3 := (c 3 : ℝ) + 4 * (c 4 : ℝ) * tmR
    set d4 := (c 4 : ℝ)
    have hrem : |d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3 + d4 * δ ^ 4| ≤
        |d1| * htR + |d2| * htR ^ 2 + |d3| * htR ^ 3 + |d4| * htR ^ 4 := by
      have h1 : |d1 * δ| ≤ |d1| * htR := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδ_le (abs_nonneg _)
      have h2 : |d2 * δ ^ 2| ≤ |d2| * htR ^ 2 := by
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ_le 2) (abs_nonneg _)
      have h3 : |d3 * δ ^ 3| ≤ |d3| * htR ^ 3 := by
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ_le 3) (abs_nonneg _)
      have h4 : |d4 * δ ^ 4| ≤ |d4| * htR ^ 4 := by
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ_le 4) (abs_nonneg _)
      calc |d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3 + d4 * δ ^ 4|
          ≤ |d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3| + |d4 * δ ^ 4| := abs_add_le _ _
        _ ≤ |d1 * δ + d2 * δ ^ 2| + |d3 * δ ^ 3| + |d4 * δ ^ 4| := by linarith [abs_add_le (d1 * δ + d2 * δ ^ 2) (d3 * δ ^ 3)]
        _ ≤ |d1 * δ| + |d2 * δ ^ 2| + |d3 * δ ^ 3| + |d4 * δ ^ 4| := by linarith [abs_add_le (d1 * δ) (d2 * δ ^ 2)]
        _ ≤ |d1| * htR + |d2| * htR ^ 2 + |d3| * htR ^ 3 + |d4| * htR ^ 4 := by linarith
    have hhtR_pos : 0 < htR := div_pos (by exact_mod_cast hht_pos) hDR
    have hn0 : d0 / (QDenInt : ℝ) = (n0 : ℝ) / (den : ℝ) := by
      dsimp only [d0, tmR, n0, den]; push_cast; field_simp [hDR.ne', show (QDenInt : ℝ) ≠ 0 by dsimp only [QDenInt]; norm_num]
    have hn1 : |d1| * htR / (QDenInt : ℝ) = (|n1| : ℝ) / (den : ℝ) := by
      have h : d1 * htR = (n1 : ℝ) / ((D : ℝ) ^ 4) := by dsimp only [d1, tmR, htR, n1]; push_cast; field_simp [hDR.ne']
      have habs : |d1| * htR = |(n1 : ℝ)| / ((D : ℝ) ^ 4) := by
        rw [← abs_of_pos hhtR_pos, ← abs_mul, h, abs_div, abs_of_pos (pow_pos hDR 4)]
      rw [habs]; dsimp only [den]; push_cast; field_simp [hDR.ne', show (QDenInt : ℝ) ≠ 0 by dsimp only [QDenInt]; norm_num]
    have hn2 : |d2| * htR ^ 2 / (QDenInt : ℝ) = (|n2| : ℝ) / (den : ℝ) := by
      have h : d2 * htR ^ 2 = (n2 : ℝ) / ((D : ℝ) ^ 4) := by dsimp only [d2, tmR, htR, n2]; push_cast; field_simp [hDR.ne']
      have habs : |d2| * htR ^ 2 = |(n2 : ℝ)| / ((D : ℝ) ^ 4) := by
        rw [← abs_of_pos (pow_pos hhtR_pos 2), ← abs_mul, h, abs_div, abs_of_pos (pow_pos hDR 4)]
      rw [habs]; dsimp only [den]; push_cast; field_simp [hDR.ne', show (QDenInt : ℝ) ≠ 0 by dsimp only [QDenInt]; norm_num]
    have hn3 : |d3| * htR ^ 3 / (QDenInt : ℝ) = (|n3| : ℝ) / (den : ℝ) := by
      have h : d3 * htR ^ 3 = (n3 : ℝ) / ((D : ℝ) ^ 4) := by dsimp only [d3, tmR, htR, n3]; push_cast; field_simp [hDR.ne']
      have habs : |d3| * htR ^ 3 = |(n3 : ℝ)| / ((D : ℝ) ^ 4) := by
        rw [← abs_of_pos (pow_pos hhtR_pos 3), ← abs_mul, h, abs_div, abs_of_pos (pow_pos hDR 4)]
      rw [habs]; dsimp only [den]; push_cast; field_simp [hDR.ne', show (QDenInt : ℝ) ≠ 0 by dsimp only [QDenInt]; norm_num]
    have hn4 : |d4| * htR ^ 4 / (QDenInt : ℝ) = (|n4| : ℝ) / (den : ℝ) := by
      have h : d4 * htR ^ 4 = (n4 : ℝ) / ((D : ℝ) ^ 4) := by dsimp only [d4, htR, n4]; push_cast; field_simp [hDR.ne']
      have habs : |d4| * htR ^ 4 = |(n4 : ℝ)| / ((D : ℝ) ^ 4) := by
        rw [← abs_of_pos (pow_pos hhtR_pos 4), ← abs_mul, h, abs_div, abs_of_pos (pow_pos hDR 4)]
      rw [habs]; dsimp only [den]; push_cast; field_simp [hDR.ne', show (QDenInt : ℝ) ≠ 0 by dsimp only [QDenInt]; norm_num]
    have herr_eq : (|d1| * htR + |d2| * htR ^ 2 + |d3| * htR ^ 3 + |d4| * htR ^ 4) / (QDenInt : ℝ) = (err : ℝ) / (den : ℝ) := by
      rw [add_div, add_div, add_div, hn1, hn2, hn3, hn4]; dsimp only [err]; push_cast; ring
    have hrem_div : |(d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3 + d4 * δ ^ 4) / (QDenInt : ℝ)| ≤ (err : ℝ) / (den : ℝ) := by
      have hQpos : (0 : ℝ) < (QDenInt : ℝ) := by dsimp only [QDenInt]; norm_num
      rw [abs_div, abs_of_pos hQpos, ← herr_eq]
      exact div_le_div_of_nonneg_right hrem hQpos.le
    rw [abs_le] at hrem_div
    have hsplit : (d0 + d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3 + d4 * δ ^ 4) / (QDenInt : ℝ) =
        d0 / (QDenInt : ℝ) + (d1 * δ + d2 * δ ^ 2 + d3 * δ ^ 3 + d4 * δ ^ 4) / (QDenInt : ℝ) := by ring
    rw [hsplit, hn0]
    have hsub_cast : ((n0 - err : ℤ) : ℝ) / (den : ℝ) = (n0 : ℝ) / (den : ℝ) - (err : ℝ) / (den : ℝ) := by push_cast; ring
    have hadd_cast : ((n0 + err : ℤ) : ℝ) / (den : ℝ) = (n0 : ℝ) / (den : ℝ) + (err : ℝ) / (den : ℝ) := by push_cast; ring
    rw [hsub_cast, hadd_cast]
    constructor <;> linarith
  have hSpos : (0 : ℝ) < (SInt : ℝ) := by dsimp only [SInt]; norm_num
  have h1 := fdiv_le_real (a := (n0 - err) * SInt) (b := den) hden_pos
  have h2 := real_le_cdiv (a := (n0 + err) * SInt) (b := den) hden_pos
  have h1' : ((fdiv ((n0 - err) * SInt) den : ℤ) : ℝ) / (SInt : ℝ) ≤ ((n0 - err : ℤ) : ℝ) / (den : ℝ) := by
    rw [div_le_iff₀ hSpos]
    have : ((n0 - err : ℤ) : ℝ) / (den : ℝ) * (SInt : ℝ) = (((n0 - err) * SInt : ℤ) : ℝ) / (den : ℝ) := by push_cast; ring
    linarith
  have h2' : ((n0 + err : ℤ) : ℝ) / (den : ℝ) ≤ ((cdiv ((n0 + err) * SInt) den : ℤ) : ℝ) / (SInt : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have : ((n0 + err : ℤ) : ℝ) / (den : ℝ) * (SInt : ℝ) = (((n0 + err) * SInt : ℤ) : ℝ) / (den : ℝ) := by push_cast; ring
    linarith
  exact ⟨le_trans h1' hQ_in.1, le_trans hQ_in.2 h2'⟩

private def checkXub (x_ub : ℤ) (k M_r R_lo_m : ℕ) : Bool :=
  decide (x0LoInt + 10 ≤ x_ub) &&
  (decide (M2UbInt ≤ x_ub) ||
   (decide (0 < k) &&
     (decide (35 * M2UbInt * ((M_r : ℤ) ^ 3) * (SInt ^ 4) ≤ ((k : ℤ) ^ 3) * (x_ub ^ 5)) ||
      (decide (0 < R_lo_m) &&
       decide (3 * 35 * 528 * (10000000000000 : ℤ) * ((M_r : ℤ) ^ 3) * (SInt ^ 5) ≤
         4 * 3141592 * ((R_lo_m : ℤ) ^ 3) *
           (((k : ℤ) ^ 3) * (x_ub ^ 5) + (((M_r : ℤ) ^ 3) - ((k : ℤ) ^ 3)) * 5 * x0LoInt * (SInt ^ 4)))))))

private lemma checkXub_sound {u : X3 → ℝ} (hu : groundFun u) {R : ℝ} (hR : 0 < R) (rp : RadProfile u R)
    {x_ub : ℤ} {k M_r R_lo_m : ℕ} (hMr : 0 < M_r) (hk_lt : k < M_r)
    (hR_lo : (R_lo_m : ℝ) / 1000 ≤ R) (hok : checkXub x_ub k M_r R_lo_m = true)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr_lo : (k : ℝ) / (M_r : ℝ) ≤ r) :
    (rp.g (r * R)) ^ (2 : ℕ) ≤ (x_ub : ℝ) / (SInt : ℝ) := by
  set x := (rp.g (r * R)) ^ (2 : ℕ)
  obtain ⟨_, hx_M2, hx_sc, hx_en⟩ := pointwise_profile_bounds hu hR rp hr
  have hx_nn : 0 ≤ x := sq_nonneg _
  have hSpos : (0 : ℝ) < (SInt : ℝ) := by dsimp only [SInt]; norm_num
  have hMrR : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hMr
  dsimp only [checkXub] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hx_ub_pos_i, hcases⟩ := hok
  have hx_ub_nn : 0 ≤ (x_ub : ℝ) / (SInt : ℝ) := by
    have h1 : (0 : ℤ) ≤ x_ub := by dsimp only [x0LoInt] at hx_ub_pos_i; omega
    exact div_nonneg (by exact_mod_cast h1) hSpos.le
  rcases hcases with hM2 | ⟨hk_pos, hsc | ⟨hRlo_pos, hen⟩⟩
  · have h1 : (1955 / 1000 : ℝ) ^ 2 = (M2UbInt : ℝ) / (SInt : ℝ) := by dsimp only [M2UbInt, SInt]; norm_num
    have h2 : (M2UbInt : ℝ) ≤ (x_ub : ℝ) := by exact_mod_cast hM2
    linarith [div_le_div_of_nonneg_right h2 hSpos.le]
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hr3 : ((k : ℝ) / (M_r : ℝ)) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr_lo 3
    have h1 : ((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5 ≤ 35 * (1955 / 1000 : ℝ) ^ 2 := by
      exact le_trans (mul_le_mul_of_nonneg_right hr3 (pow_nonneg hx_nn 5)) hx_sc
    have h2 : 35 * (1955 / 1000 : ℝ) ^ 2 ≤ ((k : ℝ) / (M_r : ℝ)) ^ 3 * ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 := by
      have hcast : (35 * M2UbInt * ((M_r : ℤ) ^ 3) * (SInt ^ 4) : ℝ) ≤ ((k : ℤ) ^ 3 : ℝ) * ((x_ub : ℝ) ^ 5) := by
        exact_mod_cast hsc
      have hM2_eq : (1955 / 1000 : ℝ) ^ 2 = (M2UbInt : ℝ) / (SInt : ℝ) := by dsimp only [M2UbInt, SInt]; norm_num
      rw [hM2_eq, div_pow, div_pow]
      have hden : (0 : ℝ) < (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5 := by positivity
      rw [show 35 * ((M2UbInt : ℝ) / (SInt : ℝ)) = (35 * (M2UbInt : ℝ) * (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 4) /
          ((M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5) by field_simp [hMrR.ne', hSpos.ne'],
        show (k : ℝ) ^ 3 / (M_r : ℝ) ^ 3 * ((x_ub : ℝ) ^ 5 / (SInt : ℝ) ^ 5) =
          ((k : ℝ) ^ 3 * (x_ub : ℝ) ^ 5) / ((M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5) by ring]
      exact div_le_div_of_nonneg_right (by push_cast at hcast; exact hcast) hden.le
    have h5 : x ^ 5 ≤ ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 := by
      have hk3 : 0 < ((k : ℝ) / (M_r : ℝ)) ^ 3 := by positivity
      nlinarith
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge h5 (pow_lt_pow_left₀ hlt hx_ub_nn (by decide))
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hRloR : (0 : ℝ) < (R_lo_m : ℝ) / 1000 := by
      have : (0 : ℝ) < (R_lo_m : ℝ) := by exact_mod_cast hRlo_pos
      positivity
    have hr_lo_le1 : (k : ℝ) / (M_r : ℝ) ≤ 1 := by
      rw [div_le_one hMrR]; exact_mod_cast hk_lt.le
    have hx5_ge : 5 * x0Lo ≤ x ^ 5 := by
      have h8 := ground_maxwell_lb hu hR rp (r * R) ⟨mul_pos hr.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr.2⟩
      have h2 := x0Lo_le_g_sq hu hR rp ⟨mul_pos hr.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr.2⟩
      have h10 : x ^ 5 = (rp.g (r * R)) ^ (8 : ℕ) * x := by dsimp only [x]; ring
      rw [h10]; have hx0_nn : 0 ≤ x0Lo := by dsimp only [x0Lo]; norm_num
      nlinarith
    have hmono_r : ((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5 + (1 - ((k : ℝ) / (M_r : ℝ)) ^ 3) * (5 * x0Lo) ≤
        r ^ 3 * x ^ 5 + (1 - r ^ 3) * (5 * x0Lo) := by
      have hr3 : ((k : ℝ) / (M_r : ℝ)) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr_lo 3
      nlinarith
    have hR3 : ((R_lo_m : ℝ) / 1000) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hRloR.le hR_lo 3
    have hcomb1 : (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 *
        (((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5 + (1 - ((k : ℝ) / (M_r : ℝ)) ^ 3) * (5 * x0Lo)) ≤
        35 * (528 / 100 : ℝ) := by
      have hnn1 : 0 ≤ ((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5 + (1 - ((k : ℝ) / (M_r : ℝ)) ^ 3) * (5 * x0Lo) := by
        have h1 : 0 ≤ 1 - ((k : ℝ) / (M_r : ℝ)) ^ 3 := sub_nonneg.mpr (pow_le_one₀ (by positivity) hr_lo_le1)
        have hx0_nn : 0 ≤ x0Lo := by dsimp only [x0Lo]; norm_num
        positivity
      have hstep1 := mul_le_mul_of_nonneg_left hmono_r (by positivity : 0 ≤ (4 * (3.141592 : ℝ) / 3) * R ^ 3)
      have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR3 (by norm_num : (0 : ℝ) ≤ 4 * (3.141592 : ℝ) / 3)) hnn1
      linarith
    have hcomb2 : 35 * (528 / 100 : ℝ) ≤ (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 *
        (((k : ℝ) / (M_r : ℝ)) ^ 3 * ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 + (1 - ((k : ℝ) / (M_r : ℝ)) ^ 3) * (5 * x0Lo)) := by
      have hcast : (3 * 35 * 528 * (10000000000000 : ℤ) * ((M_r : ℤ) ^ 3) * (SInt ^ 5) : ℝ) ≤
          (4 * 3141592 * ((R_lo_m : ℤ) ^ 3) *
            (((k : ℤ) ^ 3) * (x_ub ^ 5) + (((M_r : ℤ) ^ 3) - ((k : ℤ) ^ 3)) * 5 * x0LoInt * (SInt ^ 4)) : ℝ) := by
        exact_mod_cast hen
      push_cast at hcast
      have hden : (0 : ℝ) < 3 * (1000000 : ℝ) * (1000 : ℝ) ^ 3 * (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5 := by positivity
      have hL : 35 * (528 / 100 : ℝ) = (3 * 35 * 528 * (10000000000000 : ℝ) * (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5) /
          (3 * (1000000 : ℝ) * (1000 : ℝ) ^ 3 * (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5) := by
        field_simp [hMrR.ne', hSpos.ne']; ring
      have hR_eq : (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 *
          (((k : ℝ) / (M_r : ℝ)) ^ 3 * ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 + (1 - ((k : ℝ) / (M_r : ℝ)) ^ 3) * (5 * x0Lo)) =
          (4 * 3141592 * (R_lo_m : ℝ) ^ 3 *
            ((k : ℝ) ^ 3 * (x_ub : ℝ) ^ 5 + ((M_r : ℝ) ^ 3 - (k : ℝ) ^ 3) * 5 * (x0LoInt : ℝ) * (SInt : ℝ) ^ 4)) /
          (3 * (1000000 : ℝ) * (1000 : ℝ) ^ 3 * (M_r : ℝ) ^ 3 * (SInt : ℝ) ^ 5) := by
        have hx0_eq : x0Lo = (x0LoInt : ℝ) / (SInt : ℝ) := by dsimp only [x0Lo, x0LoInt, SInt]; norm_num
        rw [hx0_eq]
        field_simp [hMrR.ne', hSpos.ne']; ring
      rw [hL, hR_eq]
      exact div_le_div_of_nonneg_right hcast hden.le
    have h5 : x ^ 5 ≤ ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 := by
      have hfac : 0 < (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 * ((k : ℝ) / (M_r : ℝ)) ^ 3 := by positivity
      have hle : ((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5 ≤ ((k : ℝ) / (M_r : ℝ)) ^ 3 * ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 := by
        have hsub : 0 ≤ (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 *
            (((k : ℝ) / (M_r : ℝ)) ^ 3 * ((x_ub : ℝ) / (SInt : ℝ)) ^ 5 - ((k : ℝ) / (M_r : ℝ)) ^ 3 * x ^ 5) := by
          linarith
        nlinarith [show 0 < (4 * (3.141592 : ℝ) / 3) * ((R_lo_m : ℝ) / 1000) ^ 3 by positivity]
      nlinarith [show 0 < ((k : ℝ) / (M_r : ℝ)) ^ 3 by positivity]
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge h5 (pow_lt_pow_left₀ hlt hx_ub_nn (by decide))

private def checkBox (x_lo x_hi y_lo y_hi q1_lo q1_hi q2_lo q2_hi
    R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ) : Bool :=
  let d_lo := x_lo * x_lo + x_lo * y_lo + y_lo * y_lo
  let d_hi := x_hi * x_hi + x_hi * y_hi + y_hi * y_hi
  let a_lo := fdiv (SInt * SInt * SInt) d_hi
  let a_hi := cdiv (SInt * SInt * SInt) d_lo
  let b_lo := fdiv (x_lo ^ 4 + x_lo ^ 3 * y_lo + x_lo ^ 2 * y_lo ^ 2 + x_lo * y_lo ^ 3 + y_lo ^ 4) (SInt * d_lo)
  let b_hi := cdiv (x_hi ^ 4 + x_hi ^ 3 * y_hi + x_hi ^ 2 * y_hi ^ 2 + x_hi * y_hi ^ 3 + y_hi ^ 4) (SInt * d_hi)
  let xh2 := x_hi * x_hi
  let yh2 := y_hi * y_hi
  let S4 := SInt * SInt * SInt * SInt
  let m_lo := fdiv (SInt * SInt * (x_hi + y_hi) * (xh2 * yh2 - S4)) (xh2 * yh2 * d_hi)
  let den := m_lo - R_hi_m * sig_m
  let l1 := fdiv (s1_c * (if 0 ≤ s1_c then a_lo else a_hi) + s2_c * (if 0 ≤ s2_c then b_lo else b_hi)) 100
  let u1 := cdiv (s1_c * (if 0 ≤ s1_c then a_hi else a_lo) + s2_c * (if 0 ≤ s2_c then b_hi else b_lo)) 100
  let d1 := max |q1_hi - l1| |q1_lo - u1|
  let l2 := fdiv (t1_c * (if 0 ≤ t1_c then a_lo else a_hi) + t2_c * (if 0 ≤ t2_c then b_lo else b_hi)) 100
  let u2 := cdiv (t1_c * (if 0 ≤ t1_c then a_hi else a_lo) + t2_c * (if 0 ≤ t2_c then b_hi else b_lo)) 100
  let d2 := max |q2_hi - l2| |q2_lo - u2|
  let num := R_hi_m * g1_m * (d1 * d1) + R_hi_m * g2_m * (d2 * d2)
  decide (0 < den) && decide (num ≤ Bk * den * SInt)

private lemma checkBox_sound
    {x_lo x_hi y_lo y_hi q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ}
    (hxlo_pos : 0 < x_lo) (hylo_pos : 0 < y_lo) (hx_ord : x_lo ≤ x_hi) (hy_ord : y_lo ≤ y_hi)
    (hRhi_nn : 0 ≤ R_hi_m) (hsig_nn : 0 ≤ sig_m) (hg1_nn : 0 ≤ g1_m) (hg2_nn : 0 ≤ g2_m) (hBk_nn : 0 ≤ Bk)
    (hok : checkBox x_lo x_hi y_lo y_hi q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk = true)
    {x y q1v q2v R : ℝ}
    (hx_in : (x_lo : ℝ) / (SInt : ℝ) ≤ x ∧ x ≤ (x_hi : ℝ) / (SInt : ℝ))
    (hy_in : (y_lo : ℝ) / (SInt : ℝ) ≤ y ∧ y ≤ (y_hi : ℝ) / (SInt : ℝ))
    (hx5 : (5 : ℝ) ≤ x ^ 4) (hy5 : (5 : ℝ) ≤ y ^ 4)
    (hq1_in : (q1_lo : ℝ) / (SInt : ℝ) ≤ q1v ∧ q1v ≤ (q1_hi : ℝ) / (SInt : ℝ))
    (hq2_in : (q2_lo : ℝ) / (SInt : ℝ) ≤ q2v ∧ q2v ≤ (q2_hi : ℝ) / (SInt : ℝ))
    (hR_pos : 0 < R) (hR_hi : R ≤ (R_hi_m : ℝ) / 1000) :
    0 < m_xy x y - R * ((sig_m : ℝ) / 1000) ∧
    R * ((g1_m : ℝ) / 1000) * (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 +
    R * ((g2_m : ℝ) / 1000) * (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
      ((Bk : ℝ) / (SInt : ℝ)) * (m_xy x y - R * ((sig_m : ℝ) / 1000)) := by
  have hSpos : (0 : ℝ) < (SInt : ℝ) := by dsimp only [SInt]; norm_num
  have hxloR : (0 : ℝ) < (x_lo : ℝ) / (SInt : ℝ) := div_pos (by exact_mod_cast hxlo_pos) hSpos
  have hyloR : (0 : ℝ) < (y_lo : ℝ) / (SInt : ℝ) := div_pos (by exact_mod_cast hylo_pos) hSpos
  have hx_pos : 0 < x := lt_of_lt_of_le hxloR hx_in.1
  have hy_pos : 0 < y := lt_of_lt_of_le hyloR hy_in.1
  have hxhi_pos : 0 < x_hi := lt_of_lt_of_le hxlo_pos hx_ord
  have hyhi_pos : 0 < y_hi := lt_of_lt_of_le hylo_pos hy_ord
  dsimp only [checkBox] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hden_pos_i, hnum_le_i⟩ := hok
  set d_lo : ℤ := x_lo * x_lo + x_lo * y_lo + y_lo * y_lo
  set d_hi : ℤ := x_hi * x_hi + x_hi * y_hi + y_hi * y_hi
  have hd_lo_pos : 0 < d_lo := by dsimp only [d_lo]; positivity
  have hd_hi_pos : 0 < d_hi := by dsimp only [d_hi]; positivity
  set a_lo : ℤ := fdiv (SInt * SInt * SInt) d_hi
  set a_hi : ℤ := cdiv (SInt * SInt * SInt) d_lo
  set b_lo : ℤ := fdiv (x_lo ^ 4 + x_lo ^ 3 * y_lo + x_lo ^ 2 * y_lo ^ 2 + x_lo * y_lo ^ 3 + y_lo ^ 4) (SInt * d_lo)
  set b_hi : ℤ := cdiv (x_hi ^ 4 + x_hi ^ 3 * y_hi + x_hi ^ 2 * y_hi ^ 2 + x_hi * y_hi ^ 3 + y_hi ^ 4) (SInt * d_hi)
  set m_lo : ℤ := fdiv (SInt * SInt * (x_hi + y_hi) * ((x_hi * x_hi) * (y_hi * y_hi) - SInt * SInt * SInt * SInt))
      ((x_hi * x_hi) * (y_hi * y_hi) * d_hi)
  have ha_lo_le : (a_lo : ℝ) / (SInt : ℝ) ≤ a_xy x y := by
    have h1 := a_xy_anti hx_pos hy_pos hx_in.2 hy_in.2
    have h2 : a_xy ((x_hi : ℝ) / (SInt : ℝ)) ((y_hi : ℝ) / (SInt : ℝ)) =
        (((SInt * SInt * SInt : ℤ) : ℝ) / (d_hi : ℝ)) / (SInt : ℝ) := by
      dsimp only [a_xy, d_hi]; push_cast; field_simp [hSpos.ne', (show (0 : ℝ) < (d_hi : ℝ) by exact_mod_cast hd_hi_pos).ne']
    have h3 := div_le_div_of_nonneg_right (fdiv_le_real (a := SInt * SInt * SInt) hd_hi_pos) hSpos.le
    linarith
  have ha_hi_ge : a_xy x y ≤ (a_hi : ℝ) / (SInt : ℝ) := by
    have h1 := a_xy_anti hxloR hyloR hx_in.1 hy_in.1
    have h2 : a_xy ((x_lo : ℝ) / (SInt : ℝ)) ((y_lo : ℝ) / (SInt : ℝ)) =
        (((SInt * SInt * SInt : ℤ) : ℝ) / (d_lo : ℝ)) / (SInt : ℝ) := by
      dsimp only [a_xy, d_lo]; push_cast; field_simp [hSpos.ne', (show (0 : ℝ) < (d_lo : ℝ) by exact_mod_cast hd_lo_pos).ne']
    have h3 := div_le_div_of_nonneg_right (real_le_cdiv (a := SInt * SInt * SInt) hd_lo_pos) hSpos.le
    linarith
  have hb_lo_le : (b_lo : ℝ) / (SInt : ℝ) ≤ b_xy x y := by
    have h1 := b_xy_mono hxloR hyloR hx_in.1 hy_in.1
    have hSd : 0 < SInt * d_lo := by dsimp only [SInt]; positivity
    have h2 : b_xy ((x_lo : ℝ) / (SInt : ℝ)) ((y_lo : ℝ) / (SInt : ℝ)) =
        (((x_lo ^ 4 + x_lo ^ 3 * y_lo + x_lo ^ 2 * y_lo ^ 2 + x_lo * y_lo ^ 3 + y_lo ^ 4 : ℤ) : ℝ) /
          ((SInt * d_lo : ℤ) : ℝ)) / (SInt : ℝ) := by
      dsimp only [b_xy, d_lo]; push_cast; field_simp [hSpos.ne', (show (0 : ℝ) < (d_lo : ℝ) by exact_mod_cast hd_lo_pos).ne']
    have h3 := div_le_div_of_nonneg_right
      (fdiv_le_real (a := x_lo ^ 4 + x_lo ^ 3 * y_lo + x_lo ^ 2 * y_lo ^ 2 + x_lo * y_lo ^ 3 + y_lo ^ 4) hSd) hSpos.le
    linarith
  have hb_hi_ge : b_xy x y ≤ (b_hi : ℝ) / (SInt : ℝ) := by
    have h1 := b_xy_mono hx_pos hy_pos hx_in.2 hy_in.2
    have hSd : 0 < SInt * d_hi := by dsimp only [SInt]; positivity
    have h2 : b_xy ((x_hi : ℝ) / (SInt : ℝ)) ((y_hi : ℝ) / (SInt : ℝ)) =
        (((x_hi ^ 4 + x_hi ^ 3 * y_hi + x_hi ^ 2 * y_hi ^ 2 + x_hi * y_hi ^ 3 + y_hi ^ 4 : ℤ) : ℝ) /
          ((SInt * d_hi : ℤ) : ℝ)) / (SInt : ℝ) := by
      dsimp only [b_xy, d_hi]; push_cast; field_simp [hSpos.ne', (show (0 : ℝ) < (d_hi : ℝ) by exact_mod_cast hd_hi_pos).ne']
    have h3 := div_le_div_of_nonneg_right
      (real_le_cdiv (a := x_hi ^ 4 + x_hi ^ 3 * y_hi + x_hi ^ 2 * y_hi ^ 2 + x_hi * y_hi ^ 3 + y_hi ^ 4) hSd) hSpos.le
    linarith
  have hm_lo_le : (m_lo : ℝ) / (SInt : ℝ) ≤ m_xy x y := by
    have h1 := m_xy_anti hx_pos hy_pos hx5 hy5 hx_in.2 hy_in.2
    have hmd_pos : 0 < (x_hi * x_hi) * (y_hi * y_hi) * d_hi := by positivity
    have h2 : m_xy ((x_hi : ℝ) / (SInt : ℝ)) ((y_hi : ℝ) / (SInt : ℝ)) =
        (((SInt * SInt * (x_hi + y_hi) * ((x_hi * x_hi) * (y_hi * y_hi) - SInt * SInt * SInt * SInt) : ℤ) : ℝ) /
          (((x_hi * x_hi) * (y_hi * y_hi) * d_hi : ℤ) : ℝ)) / (SInt : ℝ) := by
      dsimp only [m_xy, d_hi]; push_cast
      have hxhiR : (x_hi : ℝ) ≠ 0 := by exact_mod_cast hxhi_pos.ne'
      have hyhiR : (y_hi : ℝ) ≠ 0 := by exact_mod_cast hyhi_pos.ne'
      have hdhiR : (x_hi : ℝ) * (x_hi : ℝ) + (x_hi : ℝ) * (y_hi : ℝ) + (y_hi : ℝ) * (y_hi : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (d_hi : ℝ) := by exact_mod_cast hd_hi_pos
        dsimp only [d_hi] at this; push_cast at this; linarith
      field_simp [hSpos.ne', hxhiR, hyhiR, hdhiR]
    have h3 := div_le_div_of_nonneg_right
      (fdiv_le_real (a := SInt * SInt * (x_hi + y_hi) * ((x_hi * x_hi) * (y_hi * y_hi) - SInt * SInt * SInt * SInt)) hmd_pos) hSpos.le
    linarith
  set den : ℤ := m_lo - R_hi_m * sig_m
  have hden_R : (den : ℝ) / (SInt : ℝ) ≤ m_xy x y - R * ((sig_m : ℝ) / 1000) := by
    have hRmul : R * ((sig_m : ℝ) / 1000) ≤ ((R_hi_m : ℝ) / 1000) * ((sig_m : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right hR_hi (div_nonneg (by exact_mod_cast hsig_nn) (by norm_num))
    have hRsig : ((R_hi_m : ℝ) / 1000) * ((sig_m : ℝ) / 1000) = ((R_hi_m * sig_m : ℤ) : ℝ) / (SInt : ℝ) := by
      dsimp only [SInt]; push_cast; ring
    have hd_eq : (den : ℝ) / (SInt : ℝ) = (m_lo : ℝ) / (SInt : ℝ) - ((R_hi_m * sig_m : ℤ) : ℝ) / (SInt : ℝ) := by
      dsimp only [den]; push_cast; ring
    linarith
  have hden_pos_R : 0 < (den : ℝ) / (SInt : ℝ) := div_pos (by exact_mod_cast hden_pos_i) hSpos
  refine ⟨lt_of_lt_of_le hden_pos_R hden_R, ?_⟩
  -- Linear combination bounds
  have hlin_bound : ∀ (c1 c2 : ℤ) (qv : ℝ) (q_lo q_hi : ℤ),
      (q_lo : ℝ) / (SInt : ℝ) ≤ qv → qv ≤ (q_hi : ℝ) / (SInt : ℝ) →
      let l := fdiv (c1 * (if 0 ≤ c1 then a_lo else a_hi) + c2 * (if 0 ≤ c2 then b_lo else b_hi)) 100
      let u := cdiv (c1 * (if 0 ≤ c1 then a_hi else a_lo) + c2 * (if 0 ≤ c2 then b_hi else b_lo)) 100
      let d := max |q_hi - l| |q_lo - u|
      |qv - ((c1 : ℝ) / 100 * a_xy x y + (c2 : ℝ) / 100 * b_xy x y)| ≤ (d : ℝ) / (SInt : ℝ) := by
    intro c1 c2 qv q_lo q_hi hql hqh l u d
    have h1_lo : (c1 : ℝ) * ((if 0 ≤ c1 then (a_lo : ℝ) else (a_hi : ℝ)) / (SInt : ℝ)) ≤ (c1 : ℝ) * a_xy x y := by
      by_cases hc : 0 ≤ c1
      · rw [if_pos hc]; exact mul_le_mul_of_nonneg_left ha_lo_le (by exact_mod_cast hc)
      · rw [if_neg hc]; exact mul_le_mul_of_nonpos_left ha_hi_ge (by exact_mod_cast (le_of_lt (not_le.mp hc)))
    have h1_hi : (c1 : ℝ) * a_xy x y ≤ (c1 : ℝ) * ((if 0 ≤ c1 then (a_hi : ℝ) else (a_lo : ℝ)) / (SInt : ℝ)) := by
      by_cases hc : 0 ≤ c1
      · rw [if_pos hc]; exact mul_le_mul_of_nonneg_left ha_hi_ge (by exact_mod_cast hc)
      · rw [if_neg hc]; exact mul_le_mul_of_nonpos_left ha_lo_le (by exact_mod_cast (le_of_lt (not_le.mp hc)))
    have h2_lo : (c2 : ℝ) * ((if 0 ≤ c2 then (b_lo : ℝ) else (b_hi : ℝ)) / (SInt : ℝ)) ≤ (c2 : ℝ) * b_xy x y := by
      by_cases hc : 0 ≤ c2
      · rw [if_pos hc]; exact mul_le_mul_of_nonneg_left hb_lo_le (by exact_mod_cast hc)
      · rw [if_neg hc]; exact mul_le_mul_of_nonpos_left hb_hi_ge (by exact_mod_cast (le_of_lt (not_le.mp hc)))
    have h2_hi : (c2 : ℝ) * b_xy x y ≤ (c2 : ℝ) * ((if 0 ≤ c2 then (b_hi : ℝ) else (b_lo : ℝ)) / (SInt : ℝ)) := by
      by_cases hc : 0 ≤ c2
      · rw [if_pos hc]; exact mul_le_mul_of_nonneg_left hb_hi_ge (by exact_mod_cast hc)
      · rw [if_neg hc]; exact mul_le_mul_of_nonpos_left hb_lo_le (by exact_mod_cast (le_of_lt (not_le.mp hc)))
    have hl_le : (l : ℝ) / (SInt : ℝ) ≤ (c1 : ℝ) / 100 * a_xy x y + (c2 : ℝ) / 100 * b_xy x y := by
      have hf := div_le_div_of_nonneg_right (fdiv_le_real (a := c1 * (if 0 ≤ c1 then a_lo else a_hi) +
        c2 * (if 0 ≤ c2 then b_lo else b_hi)) (b := 100) (by norm_num)) hSpos.le
      push_cast at hf
      have hrew : ((c1 : ℝ) * (if 0 ≤ c1 then (a_lo : ℝ) else (a_hi : ℝ)) +
          (c2 : ℝ) * (if 0 ≤ c2 then (b_lo : ℝ) else (b_hi : ℝ))) / 100 / (SInt : ℝ) =
          ((c1 : ℝ) * ((if 0 ≤ c1 then (a_lo : ℝ) else (a_hi : ℝ)) / (SInt : ℝ)) +
           (c2 : ℝ) * ((if 0 ≤ c2 then (b_lo : ℝ) else (b_hi : ℝ)) / (SInt : ℝ))) / 100 := by ring
      rw [hrew] at hf
      linarith
    have hu_ge : (c1 : ℝ) / 100 * a_xy x y + (c2 : ℝ) / 100 * b_xy x y ≤ (u : ℝ) / (SInt : ℝ) := by
      have hc := div_le_div_of_nonneg_right (real_le_cdiv (a := c1 * (if 0 ≤ c1 then a_hi else a_lo) +
        c2 * (if 0 ≤ c2 then b_hi else b_lo)) (b := 100) (by norm_num)) hSpos.le
      push_cast at hc
      have hrew : ((c1 : ℝ) * (if 0 ≤ c1 then (a_hi : ℝ) else (a_lo : ℝ)) +
          (c2 : ℝ) * (if 0 ≤ c2 then (b_hi : ℝ) else (b_lo : ℝ))) / 100 / (SInt : ℝ) =
          ((c1 : ℝ) * ((if 0 ≤ c1 then (a_hi : ℝ) else (a_lo : ℝ)) / (SInt : ℝ)) +
           (c2 : ℝ) * ((if 0 ≤ c2 then (b_hi : ℝ) else (b_lo : ℝ)) / (SInt : ℝ))) / 100 := by ring
      rw [hrew] at hc
      linarith
    have hd1 : (q_hi : ℝ) / (SInt : ℝ) - (l : ℝ) / (SInt : ℝ) ≤ (d : ℝ) / (SInt : ℝ) := by
      have h : q_hi - l ≤ d := le_trans (le_abs_self _) (le_max_left _ _)
      have hR : ((q_hi - l : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
      push_cast at hR
      have hdiv := div_le_div_of_nonneg_right hR hSpos.le
      rwa [sub_div] at hdiv
    have hd2 : (u : ℝ) / (SInt : ℝ) - (q_lo : ℝ) / (SInt : ℝ) ≤ (d : ℝ) / (SInt : ℝ) := by
      have h : u - q_lo ≤ d := by
        have h1 : -(q_lo - u) ≤ |q_lo - u| := neg_le_abs _
        exact le_trans (by linarith) (le_max_right _ _)
      have hR : ((u - q_lo : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
      push_cast at hR
      have hdiv := div_le_div_of_nonneg_right hR hSpos.le
      rwa [sub_div] at hdiv
    rw [abs_le]; constructor <;> linarith
  have hb1 := hlin_bound s1_c s2_c q1v q1_lo q1_hi hq1_in.1 hq1_in.2
  have hb2 := hlin_bound t1_c t2_c q2v q2_lo q2_hi hq2_in.1 hq2_in.2
  set d1 : ℤ := max |q1_hi - fdiv (s1_c * (if 0 ≤ s1_c then a_lo else a_hi) + s2_c * (if 0 ≤ s2_c then b_lo else b_hi)) 100|
      |q1_lo - cdiv (s1_c * (if 0 ≤ s1_c then a_hi else a_lo) + s2_c * (if 0 ≤ s2_c then b_hi else b_lo)) 100|
  set d2 : ℤ := max |q2_hi - fdiv (t1_c * (if 0 ≤ t1_c then a_lo else a_hi) + t2_c * (if 0 ≤ t2_c then b_lo else b_hi)) 100|
      |q2_lo - cdiv (t1_c * (if 0 ≤ t1_c then a_hi else a_lo) + t2_c * (if 0 ≤ t2_c then b_hi else b_lo)) 100|
  have hsq1 : (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤ ((d1 : ℝ) / (SInt : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
  have hsq2 : (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤ ((d2 : ℝ) / (SInt : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb2 2
  have hL_le : R * ((g1_m : ℝ) / 1000) * (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 +
      R * ((g2_m : ℝ) / 1000) * (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
      (((R_hi_m * g1_m * (d1 * d1) + R_hi_m * g2_m * (d2 * d2) : ℤ) : ℝ)) / ((SInt : ℝ) ^ 3) := by
    have hg1R : (0 : ℝ) ≤ (g1_m : ℝ) / 1000 := div_nonneg (by exact_mod_cast hg1_nn) (by norm_num)
    have hg2R : (0 : ℝ) ≤ (g2_m : ℝ) / 1000 := div_nonneg (by exact_mod_cast hg2_nn) (by norm_num)
    have hR1 : R * ((g1_m : ℝ) / 1000) ≤ ((R_hi_m : ℝ) / 1000) * ((g1_m : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right hR_hi hg1R
    have hR2 : R * ((g2_m : ℝ) / 1000) ≤ ((R_hi_m : ℝ) / 1000) * ((g2_m : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right hR_hi hg2R
    have ht1 : R * ((g1_m : ℝ) / 1000) * (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
        ((R_hi_m : ℝ) / 1000) * ((g1_m : ℝ) / 1000) * ((d1 : ℝ) / (SInt : ℝ)) ^ 2 :=
      mul_le_mul hR1 hsq1 (sq_nonneg _) (mul_nonneg (div_nonneg (by exact_mod_cast hRhi_nn) (by norm_num)) hg1R)
    have ht2 : R * ((g2_m : ℝ) / 1000) * (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
        ((R_hi_m : ℝ) / 1000) * ((g2_m : ℝ) / 1000) * ((d2 : ℝ) / (SInt : ℝ)) ^ 2 :=
      mul_le_mul hR2 hsq2 (sq_nonneg _) (mul_nonneg (div_nonneg (by exact_mod_cast hRhi_nn) (by norm_num)) hg2R)
    have hrew : ((R_hi_m : ℝ) / 1000) * ((g1_m : ℝ) / 1000) * ((d1 : ℝ) / (SInt : ℝ)) ^ 2 +
        ((R_hi_m : ℝ) / 1000) * ((g2_m : ℝ) / 1000) * ((d2 : ℝ) / (SInt : ℝ)) ^ 2 =
        (((R_hi_m * g1_m * (d1 * d1) + R_hi_m * g2_m * (d2 * d2) : ℤ) : ℝ)) / ((SInt : ℝ) ^ 3) := by
      have hS1000 : (SInt : ℝ) = 1000 * 1000 := by dsimp only [SInt]; norm_num
      push_cast; rw [hS1000]; ring
    linarith
  have hnum_R : (((R_hi_m * g1_m * (d1 * d1) + R_hi_m * g2_m * (d2 * d2) : ℤ) : ℝ)) / ((SInt : ℝ) ^ 3) ≤
      ((Bk : ℝ) / (SInt : ℝ)) * ((den : ℝ) / (SInt : ℝ)) := by
    have hc : ((R_hi_m * g1_m * (d1 * d1) + R_hi_m * g2_m * (d2 * d2) : ℤ) : ℝ) ≤ ((Bk * den * SInt : ℤ) : ℝ) := by
      exact_mod_cast hnum_le_i
    have hdiv := div_le_div_of_nonneg_right hc (pow_nonneg hSpos.le 3)
    have hrew : ((Bk * den * SInt : ℤ) : ℝ) / (SInt : ℝ) ^ 3 = ((Bk : ℝ) / (SInt : ℝ)) * ((den : ℝ) / (SInt : ℝ)) := by
      push_cast; field_simp [hSpos.ne']
    linarith
  have hBkR : 0 ≤ (Bk : ℝ) / (SInt : ℝ) := div_nonneg (by exact_mod_cast hBk_nn) hSpos.le
  exact le_trans hL_le (le_trans hnum_R (mul_le_mul_of_nonneg_left hden_R hBkR))

private def mkGrid (x_ub : ℤ) (xf_pct : List ℤ) : List ℤ :=
  xf_pct.map (fun f => if f = 100 then x_ub else x0LoInt + fdiv (f * (x_ub - x0LoInt)) 100)

private def checkGridSorted : List ℤ → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && checkGridSorted (b :: rest)

private def checkBoxesFrom (x_lo x_hi : ℤ) (ys : List ℤ) (q1_lo q1_hi q2_lo q2_hi
    R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ) : Bool :=
  match ys with
  | y_lo :: y_hi :: rest =>
      checkBox x_lo x_hi y_lo y_hi q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk &&
      checkBoxesFrom x_lo x_hi (y_hi :: rest) q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk
  | _ => true

private def checkTriGrid (xs : List ℤ) (q1_lo q1_hi q2_lo q2_hi
    R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ) : Bool :=
  match xs with
  | x_lo :: x_hi :: rest =>
      checkBoxesFrom x_lo x_hi (x_lo :: x_hi :: rest) q1_lo q1_hi q2_lo q2_hi
        R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk &&
      checkTriGrid (x_hi :: rest) q1_lo q1_hi q2_lo q2_hi
        R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk
  | _ => true

private lemma checkBoxesFrom_sound_ge2 {x_lo x_hi y0 y1 : ℤ} {rest : List ℤ}
    {q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ}
    (hxlo_pos : 0 < x_lo) (hx_ord : x_lo ≤ x_hi)
    (hRhi_nn : 0 ≤ R_hi_m) (hsig_nn : 0 ≤ sig_m) (hg1_nn : 0 ≤ g1_m) (hg2_nn : 0 ≤ g2_m) (hBk_nn : 0 ≤ Bk)
    (hsort : checkGridSorted (y0 :: y1 :: rest) = true)
    (hpos : ∀ z ∈ (y0 :: y1 :: rest), 0 < z)
    (hok : checkBoxesFrom x_lo x_hi (y0 :: y1 :: rest) q1_lo q1_hi q2_lo q2_hi
      R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk = true)
    {y_last : ℤ} (hlast : (y0 :: y1 :: rest).getLast? = some y_last)
    {x y q1v q2v R : ℝ}
    (hx_in : (x_lo : ℝ) / (SInt : ℝ) ≤ x ∧ x ≤ (x_hi : ℝ) / (SInt : ℝ))
    (hy_in : (y0 : ℝ) / (SInt : ℝ) ≤ y ∧ y ≤ (y_last : ℝ) / (SInt : ℝ))
    (hx5 : (5 : ℝ) ≤ x ^ 4) (hy5 : (5 : ℝ) ≤ y ^ 4)
    (hq1_in : (q1_lo : ℝ) / (SInt : ℝ) ≤ q1v ∧ q1v ≤ (q1_hi : ℝ) / (SInt : ℝ))
    (hq2_in : (q2_lo : ℝ) / (SInt : ℝ) ≤ q2v ∧ q2v ≤ (q2_hi : ℝ) / (SInt : ℝ))
    (hR_pos : 0 < R) (hR_hi : R ≤ (R_hi_m : ℝ) / 1000) :
    0 < m_xy x y - R * ((sig_m : ℝ) / 1000) ∧
    R * ((g1_m : ℝ) / 1000) * (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 +
    R * ((g2_m : ℝ) / 1000) * (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
      ((Bk : ℝ) / (SInt : ℝ)) * (m_xy x y - R * ((sig_m : ℝ) / 1000)) := by
  induction rest generalizing y0 y1 with
  | nil =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    dsimp only [checkGridSorted, checkBoxesFrom] at hsort hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort hok
    exact checkBox_sound hxlo_pos (hpos y0 (by simp)) hx_ord hsort.1 hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn hok.1
      hx_in hy_in hx5 hy5 hq1_in hq2_in hR_pos hR_hi
  | cons y2 tl ih =>
    dsimp only [checkGridSorted, checkBoxesFrom] at hsort hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort hok
    rcases le_or_gt y ((y1 : ℝ) / (SInt : ℝ)) with hle | hgt
    · exact checkBox_sound hxlo_pos (hpos y0 (by simp)) hx_ord hsort.1 hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn hok.1
        hx_in ⟨hy_in.1, hle⟩ hx5 hy5 hq1_in hq2_in hR_pos hR_hi
    · have hlast' : (y1 :: y2 :: tl).getLast? = some y_last := by simpa using hlast
      have hsort' : checkGridSorted (y1 :: y2 :: tl) = true := by
        dsimp only [checkGridSorted]; simp [hsort.2]
      have hok' : checkBoxesFrom x_lo x_hi (y1 :: y2 :: tl) q1_lo q1_hi q2_lo q2_hi
          R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk = true := by
        dsimp only [checkBoxesFrom]; simp [hok.2]
      exact ih hsort' (fun z hz => hpos z (by simp [hz])) hok' hlast' ⟨hgt.le, hy_in.2⟩

private lemma checkTriGrid_sound {x0 x1 : ℤ} {rest : List ℤ}
    {q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk : ℤ}
    (hRhi_nn : 0 ≤ R_hi_m) (hsig_nn : 0 ≤ sig_m) (hg1_nn : 0 ≤ g1_m) (hg2_nn : 0 ≤ g2_m) (hBk_nn : 0 ≤ Bk)
    (hsort : checkGridSorted (x0 :: x1 :: rest) = true)
    (hpos : ∀ z ∈ (x0 :: x1 :: rest), 0 < z)
    (hok : checkTriGrid (x0 :: x1 :: rest) q1_lo q1_hi q2_lo q2_hi
      R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk = true)
    {x_last : ℤ} (hlast : (x0 :: x1 :: rest).getLast? = some x_last)
    {x y q1v q2v R : ℝ}
    (hx_in : (x0 : ℝ) / (SInt : ℝ) ≤ x ∧ x ≤ (x_last : ℝ) / (SInt : ℝ))
    (hy_in : (x0 : ℝ) / (SInt : ℝ) ≤ y ∧ y ≤ (x_last : ℝ) / (SInt : ℝ))
    (hxy : x ≤ y)
    (hx5 : (5 : ℝ) ≤ x ^ 4) (hy5 : (5 : ℝ) ≤ y ^ 4)
    (hq1_in : (q1_lo : ℝ) / (SInt : ℝ) ≤ q1v ∧ q1v ≤ (q1_hi : ℝ) / (SInt : ℝ))
    (hq2_in : (q2_lo : ℝ) / (SInt : ℝ) ≤ q2v ∧ q2v ≤ (q2_hi : ℝ) / (SInt : ℝ))
    (hR_pos : 0 < R) (hR_hi : R ≤ (R_hi_m : ℝ) / 1000) :
    0 < m_xy x y - R * ((sig_m : ℝ) / 1000) ∧
    R * ((g1_m : ℝ) / 1000) * (q1v - ((s1_c : ℝ) / 100 * a_xy x y + (s2_c : ℝ) / 100 * b_xy x y)) ^ 2 +
    R * ((g2_m : ℝ) / 1000) * (q2v - ((t1_c : ℝ) / 100 * a_xy x y + (t2_c : ℝ) / 100 * b_xy x y)) ^ 2 ≤
      ((Bk : ℝ) / (SInt : ℝ)) * (m_xy x y - R * ((sig_m : ℝ) / 1000)) := by
  induction rest generalizing x0 x1 with
  | nil =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    dsimp only [checkGridSorted, checkTriGrid, checkBoxesFrom] at hsort hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort hok
    exact checkBox_sound (hpos x0 (by simp)) (hpos x0 (by simp)) hsort.1 hsort.1
      hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn hok.1.1 hx_in hy_in hx5 hy5 hq1_in hq2_in hR_pos hR_hi
  | cons x2 tl ih =>
    dsimp only [checkGridSorted, checkTriGrid] at hsort hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort hok
    rcases le_or_gt x ((x1 : ℝ) / (SInt : ℝ)) with hle | hgt
    · exact checkBoxesFrom_sound_ge2 (hpos x0 (by simp)) hsort.1 hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn
        (by dsimp only [checkGridSorted]; simp [hsort.1, hsort.2]) hpos hok.1 hlast
        ⟨hx_in.1, hle⟩ hy_in hx5 hy5 hq1_in hq2_in hR_pos hR_hi
    · have hlast' : (x1 :: x2 :: tl).getLast? = some x_last := by simpa using hlast
      have hsort' : checkGridSorted (x1 :: x2 :: tl) = true := by
        dsimp only [checkGridSorted]; simp [hsort.2]
      have hok' : checkTriGrid (x1 :: x2 :: tl) q1_lo q1_hi q2_lo q2_hi
          R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk = true := by
        dsimp only [checkTriGrid]; simp [hok.2]
      exact ih hsort' (fun z hz => hpos z (by simp [hz])) hok' hlast'
        ⟨hgt.le, hx_in.2⟩ ⟨le_trans hgt.le hxy, hy_in.2⟩

private def checkSlice (k M_r R_lo_m : ℕ) (R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c x_ub Bk : ℤ)
    (xf_pct : List ℤ) : Bool :=
  let (q1_lo, q1_hi) := qBoundsInt q1Num k M_r
  let (q2_lo, q2_hi) := qBoundsInt q2Num k M_r
  let xs := mkGrid x_ub xf_pct
  decide (0 ≤ Bk) &&
  checkXub x_ub k M_r R_lo_m &&
  decide (xs.head? = some x0LoInt) &&
  decide (xs.getLast? = some x_ub) &&
  decide (2 ≤ xs.length) &&
  checkGridSorted xs &&
  xs.all (fun z => decide (0 < z)) &&
  checkTriGrid xs q1_lo q1_hi q2_lo q2_hi R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c Bk

private def checkRegime (M_r R_lo_m : ℕ) (R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c : ℤ)
    (xf_pct x_ubs B_list : List ℤ) : Bool :=
  decide (0 < M_r) &&
  decide (x_ubs.length = M_r) &&
  decide (B_list.length = M_r) &&
  ((List.range M_r).all (fun k =>
    checkSlice k M_r R_lo_m R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c
      (x_ubs.getD k 0) (B_list.getD k 0) xf_pct)) &&
  decide (((List.range M_r).foldl (fun (acc : ℤ) (k : ℕ) =>
    acc + ((((k : ℤ) + 1) ^ 3 - (k : ℤ) ^ 3) * (B_list.getD k 0))) (0 : ℤ)) <
    3 * ((M_r : ℤ) ^ 3) * SInt)

-- Delete unused checkBoxesFrom_sound? No, remove the broken draft above when editing!

/-! ### Section 4: Three Certified Regimes via Kernel Decide -/

private def xf8 : List ℤ := [0, 22, 40, 56, 70, 80, 88, 94, 100]
private def xf10 : List ℤ := [0, 18, 34, 48, 60, 70, 78, 85, 91, 96, 100]

private def xubs1 : List ℤ := [3822025, 3822025, 3822025, 3822025, 3822025, 3822025, 3617276, 3297718, 3043816, 2836135]
private def Blist1 : List ℤ := [6436780, 6241027, 5668501, 4810063, 3846439, 2791222, 1655515, 758063, 827299, 1370368]

private def xubs2 : List ℤ := [3822025, 3822025, 3822025, 3822025, 3822025, 3637712, 3266319, 2984775, 2763483, 2584975]
private def Blist2 : List ℤ := [7695165, 7443928, 6710886, 5724609, 9646481, 3085971, 1727912, 801745, 463271, 1014077]

private def xubs3 : List ℤ := [3822025, 3822025, 3822025, 3822025, 3822025, 3822025, 3822025, 3822025, 3719998, 3469259, 3260328, 3083239, 2931072, 2798853, 2682908, 2580451, 2489330, 2407852]
private def Blist3 : List ℤ := [37055993, 35755574, 31949241, 26332787, 19920913, 13871993, 9292072, 7198531, 5373125, 3693039, 2424879, 1533659, 1563509, 1510986, 1387747, 1245550, 1264367, 1396601]

set_option maxHeartbeats 800000 in
private lemma cert_regime1_ok :
    checkRegime 10 0 800 197 303 0 1024 9 0 0 xf8 xubs1 Blist1 = true := by decide

set_option maxHeartbeats 800000 in
private lemma cert_regime2_ok :
    checkRegime 10 800 860 197 303 0 883 10 0 0 xf8 xubs2 Blist2 = true := by decide

set_option maxHeartbeats 1600000 in
private lemma cert_regime3_ok :
    checkRegime 18 860 917 172 329 26 897 11 1787 (-12) xf10 xubs3 Blist3 = true := by decide

/-! ### Section 5: Regime Soundness and Main Uniqueness Theorem -/

private lemma foldl_add_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

set_option maxHeartbeats 800000 in
private lemma regime_uniqueness {u v : X3 → ℝ} (hu : groundFun u) (hv : groundFun v)
    {R : ℝ} (hR : 0 < R) (rpu : RadProfile u R) (rpv : RadProfile v R)
    {M_r R_lo_m : ℕ} {R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c : ℤ}
    {xf_pct x_ubs B_list : List ℤ}
    (hRhi_nn : 0 ≤ R_hi_m) (hsig_nn : 0 ≤ sig_m) (hg1_nn : 0 ≤ g1_m) (hg2_nn : 0 ≤ g2_m)
    (hR_lo : (R_lo_m : ℝ) / 1000 ≤ R) (hR_hi : R ≤ (R_hi_m : ℝ) / 1000)
    (hop : ∀ {F : ℝ → ℝ}, Measurable F → (∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ (1955 / 1000 : ℝ) ^ 6) →
      ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
        ((sig_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
        ((g1_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 +
        ((g2_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi2 r * F r) ^ 2)
    (hcert : checkRegime M_r R_lo_m R_hi_m sig_m g1_m g2_m s1_c s2_c t1_c t2_c xf_pct x_ubs B_list = true) :
    u =ᵐ[volume] v := by
  dsimp only [checkRegime] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  obtain ⟨⟨⟨⟨hMr_pos, _⟩, _⟩, hslices⟩, hsum_lt⟩ := hcert
  have hMrR : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hMr_pos
  have hSpos : (0 : ℝ) < (SInt : ℝ) := by dsimp only [SInt]; norm_num
  set xFun : ℝ → ℝ := fun r => (rpu.g (r * R)) ^ (2 : ℕ)
  set yFun : ℝ → ℝ := fun r => (rpv.g (r * R)) ^ (2 : ℕ)
  set F : ℝ → ℝ := fun r => r * ((xFun r) ^ 3 - (yFun r) ^ 3)
  obtain ⟨hF_m, hF_bdd, horth_a, horth_b, hel_energy⟩ := rescaled_identities hu hv hR rpu rpv
  set W : ℝ → ℝ := fun r => m_xy (xFun r) (yFun r) - R * ((sig_m : ℝ) / 1000)
  set q1f : ℝ → ℝ := fun r => ∑ a : Fin 5, ((q1Num a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val
  set q2f : ℝ → ℝ := fun r => ∑ a : Fin 5, ((q2Num a : ℝ) / (QDenInt : ℝ)) * (r ^ 2) ^ a.val
  have hphi1_eq : ∀ r : ℝ, phi1 r = r * q1f r := by
    intro r; rw [phi1_eq_r_mul_q1]; congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (q1Num_eq_q1Q a); push_cast at hq; rw [← hq]
  have hphi2_eq : ∀ r : ℝ, phi2 r = r * q2f r := by
    intro r; rw [phi2_eq_r_mul_q2]; congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (q2Num_eq_q2Q a); push_cast at hq; rw [← hq]
  set h1 : ℝ → ℝ := fun r => r * (q1f r - ((s1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (s2_c : ℝ) / 100 * b_xy (xFun r) (yFun r)))
  set h2 : ℝ → ℝ := fun r => r * (q2f r - ((t1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (t2_c : ℝ) / 100 * b_xy (xFun r) (yFun r)))
  -- Slicewise pointwise bound on Ioo (k/M_r) ((k+1)/M_r)
  have hslice_pt : ∀ k < M_r, ∀ r ∈ Ioo (0 : ℝ) 1,
      (k : ℝ) / (M_r : ℝ) ≤ r → r ≤ ((k : ℝ) + 1) / (M_r : ℝ) →
      0 < W r ∧
      R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2 ≤
        r ^ 2 * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)) * W r := by
    intro k hk r hr hr_lo hr_hi
    have hsl := hslices k hk
    dsimp only [checkSlice] at hsl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsl
    obtain ⟨⟨⟨⟨⟨⟨⟨hBk_nn, hxub_ok⟩, hhead⟩, hlast⟩, hlen⟩, hsort⟩, hpos⟩, htri⟩ := hsl
    set x_ub := x_ubs.getD k 0
    set xs := mkGrid x_ub xf_pct
    have hx_ub_r : xFun r ≤ (x_ub : ℝ) / (SInt : ℝ) := checkXub_sound hu hR rpu hMr_pos hk hR_lo hxub_ok hr hr_lo
    have hy_ub_r : yFun r ≤ (x_ub : ℝ) / (SInt : ℝ) := checkXub_sound hv hR rpv hMr_pos hk hR_lo hxub_ok hr hr_lo
    have hx_lb_r : (x0LoInt : ℝ) / (SInt : ℝ) ≤ xFun r := by
      have h := (pointwise_profile_bounds hu hR rpu hr).1
      have heq : x0Lo = (x0LoInt : ℝ) / (SInt : ℝ) := by dsimp only [x0Lo, x0LoInt, SInt]; norm_num
      linarith
    have hy_lb_r : (x0LoInt : ℝ) / (SInt : ℝ) ≤ yFun r := by
      have h := (pointwise_profile_bounds hv hR rpv hr).1
      have heq : x0Lo = (x0LoInt : ℝ) / (SInt : ℝ) := by dsimp only [x0Lo, x0LoInt, SInt]; norm_num
      linarith
    have hx5 : (5 : ℝ) ≤ (xFun r) ^ 4 := by
      have h := ground_maxwell_lb hu hR rpu (r * R) ⟨mul_pos hr.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr.2⟩
      dsimp only [xFun]; linarith [show ((rpu.g (r * R)) ^ (2 : ℕ)) ^ 4 = (rpu.g (r * R)) ^ (8 : ℕ) by ring]
    have hy5 : (5 : ℝ) ≤ (yFun r) ^ 4 := by
      have h := ground_maxwell_lb hv hR rpv (r * R) ⟨mul_pos hr.1 hR, (mul_lt_iff_lt_one_left hR).mpr hr.2⟩
      dsimp only [yFun]; linarith [show ((rpv.g (r * R)) ^ (2 : ℕ)) ^ 4 = (rpv.g (r * R)) ^ (8 : ℕ) by ring]
    have hq1 := qBoundsInt_sound q1Num hMr_pos hr_lo hr_hi
    have hq2 := qBoundsInt_sound q2Num hMr_pos hr_lo hr_hi
    -- Destructure xs as x0 :: x1 :: rest using hlen >= 2
    match hxs : xs with
    | [] => simp at hlen
    | [_] => simp at hlen
    | x0 :: x1 :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hsym_call : 0 < W r ∧
          R * ((g1_m : ℝ) / 1000) * (q1f r - ((s1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (s2_c : ℝ) / 100 * b_xy (xFun r) (yFun r))) ^ 2 +
          R * ((g2_m : ℝ) / 1000) * (q2f r - ((t1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (t2_c : ℝ) / 100 * b_xy (xFun r) (yFun r))) ^ 2 ≤
            (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)) * W r := by
        rcases le_total (xFun r) (yFun r) with hxy | hyx
        · exact checkTriGrid_sound hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn hsort hpos htri hlast
            ⟨hx_lb_r, hx_ub_r⟩ ⟨hy_lb_r, hy_ub_r⟩ hxy hx5 hy5 hq1 hq2 hR hR_hi
        · have h := checkTriGrid_sound hRhi_nn hsig_nn hg1_nn hg2_nn hBk_nn hsort hpos htri hlast
            ⟨hy_lb_r, hy_ub_r⟩ ⟨hx_lb_r, hx_ub_r⟩ hyx hy5 hx5 hq1 hq2 hR hR_hi
          rw [m_xy_symm, a_xy_symm, b_xy_symm] at h; exact h
      refine ⟨hsym_call.1, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hsym_call.2 (sq_nonneg r)
      have hL : R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2 =
          r ^ 2 * (R * ((g1_m : ℝ) / 1000) * (q1f r - ((s1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (s2_c : ℝ) / 100 * b_xy (xFun r) (yFun r))) ^ 2 +
            R * ((g2_m : ℝ) / 1000) * (q2f r - ((t1_c : ℝ) / 100 * a_xy (xFun r) (yFun r) + (t2_c : ℝ) / 100 * b_xy (xFun r) (yFun r))) ^ 2) := by
        dsimp only [h1, h2]; ring
      linarith
  have hW_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < W r := by
    intro r hr
    set k : ℕ := Nat.floor (r * (M_r : ℝ))
    have hk_lt : k < M_r := by
      have h1 : r * (M_r : ℝ) < (M_r : ℝ) := by nlinarith [hr.2]
      exact (Nat.floor_lt (mul_nonneg hr.1.le hMrR.le)).mpr h1
    have hlo : (k : ℝ) / (M_r : ℝ) ≤ r := by
      rw [div_le_iff₀ hMrR]; exact Nat.floor_le (mul_nonneg hr.1.le hMrR.le)
    have hhi : r ≤ ((k : ℝ) + 1) / (M_r : ℝ) := by
      rw [le_div_iff₀ hMrR]; exact (Nat.lt_floor_add_one (r * (M_r : ℝ))).le
    exact (hslice_pt k hk_lt r hr hlo hhi).1
  -- Bound B_max = max_k |B_list[k]| for uniform integrability of ratio / W
  have hB_max : ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r ≤ Bmax := by
    refine ⟨∑ k ∈ Finset.range M_r, (|(B_list.getD k 0 : ℤ)| : ℝ) / (SInt : ℝ),
      Finset.sum_nonneg (fun k _ => by positivity), fun r hr => ?_⟩
    set k : ℕ := Nat.floor (r * (M_r : ℝ))
    have hk_lt : k < M_r := (Nat.floor_lt (mul_nonneg hr.1.le hMrR.le)).mpr (by nlinarith [hr.2])
    have hlo : (k : ℝ) / (M_r : ℝ) ≤ r := by rw [div_le_iff₀ hMrR]; exact Nat.floor_le (mul_nonneg hr.1.le hMrR.le)
    have hhi : r ≤ ((k : ℝ) + 1) / (M_r : ℝ) := by rw [le_div_iff₀ hMrR]; exact (Nat.lt_floor_add_one _).le
    have hpt := hslice_pt k hk_lt r hr hlo hhi
    rw [div_le_iff₀ hpt.1]
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have hterm : ((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ) ≤ ∑ j ∈ Finset.range M_r, (|(B_list.getD j 0 : ℤ)| : ℝ) / (SInt : ℝ) := by
      have hmem : k ∈ Finset.range M_r := Finset.mem_range.mpr hk_lt
      have hle : ((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ) ≤ (|(B_list.getD k 0 : ℤ)| : ℝ) / (SInt : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_abs_self _) hSpos.le
      exact le_trans hle (Finset.single_le_sum (fun j _ => div_nonneg (by positivity) hSpos.le) hmem)
    have hBk_nn : (0 : ℝ) ≤ ((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ) := by
      have hsl := hslices k hk_lt; dsimp only [checkSlice] at hsl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsl
      exact div_nonneg (by exact_mod_cast hsl.1.1.1.1.1.1.1) hSpos.le
    calc R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2
        ≤ r ^ 2 * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)) * W r := hpt.2
      _ ≤ 1 * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)) * W r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hBk_nn) hpt.1.le
      _ ≤ (∑ j ∈ Finset.range M_r, (|(B_list.getD j 0 : ℤ)| : ℝ) / (SInt : ℝ)) * W r := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hterm hpt.1.le
  obtain ⟨Bmax, hBmax_nn, hratio_bdd⟩ := hB_max
  -- Measurability & integrability of h1, h2, W, F^2, ratio
  have hx_m : Measurable xFun := (rpu.g_meas.comp (measurable_id.mul measurable_const)).pow_const 2
  have hy_m : Measurable yFun := (rpv.g_meas.comp (measurable_id.mul measurable_const)).pow_const 2
  have ha_m : Measurable (fun r : ℝ => a_xy (xFun r) (yFun r)) := by dsimp only [a_xy]; fun_prop
  have hb_m : Measurable (fun r : ℝ => b_xy (xFun r) (yFun r)) := by dsimp only [b_xy]; fun_prop
  have hm_m : Measurable (fun r : ℝ => m_xy (xFun r) (yFun r)) := by dsimp only [m_xy]; fun_prop
  have hW_m : Measurable W := hm_m.sub measurable_const
  have hq1_c : Continuous q1f := continuous_finset_sum_aux Finset.univ (fun a _ => continuous_const.mul ((continuous_id.pow 2).pow _))
  have hq2_c : Continuous q2f := continuous_finset_sum_aux Finset.univ (fun a _ => continuous_const.mul ((continuous_id.pow 2).pow _))
  have hh1_m : Measurable h1 := measurable_id.mul (hq1_c.measurable.sub ((measurable_const.mul ha_m).add (measurable_const.mul hb_m)))
  have hh2_m : Measurable h2 := measurable_id.mul (hq2_c.measurable.sub ((measurable_const.mul ha_m).add (measurable_const.mul hb_m)))
  have hF2_int : IntegrableOn (fun r : ℝ => (F r) ^ 2) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hF_m.pow_const 2).aestronglyMeasurable (((1955 / 1000 : ℝ) ^ 6) ^ 2)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd r hr) 2)))
  have hm_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |m_xy (xFun r) (yFun r)| ≤ 2 := by
    intro r hr
    have hx_lb : 1 < xFun r := by have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
    have hy_lb : 1 < yFun r := by have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
    have hxy2 : 1 ≤ (xFun r) ^ 2 * (yFun r) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx_lb.le) (one_le_pow₀ hy_lb.le)
    have hm_nn : 0 ≤ m_xy (xFun r) (yFun r) := by
      dsimp only [m_xy]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    rw [abs_of_nonneg hm_nn]
    dsimp only [m_xy]
    rw [div_le_iff₀ (by positivity)]
    have h1 : xFun r + yFun r ≤ 2 * ((xFun r) ^ 2 + xFun r * yFun r + (yFun r) ^ 2) := by nlinarith
    have h2 : (xFun r) ^ 2 * (yFun r) ^ 2 - 1 ≤ (xFun r) ^ 2 * (yFun r) ^ 2 := by linarith
    have hmul := mul_le_mul h1 h2 (by linarith) (by positivity)
    linarith
  have hmF2_int : IntegrableOn (fun r : ℝ => m_xy (xFun r) (yFun r) * (F r) ^ 2) (Ioo (0 : ℝ) 1) :=
    (hF2_int.bdd_mul (c := (2 : ℝ)) hm_m.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall (fun r hr => by rw [Real.norm_eq_abs]; exact hm_bdd r hr)))).congr
      (Filter.Eventually.of_forall (fun r => by ring))
  have hWF2_int : IntegrableOn (fun r : ℝ => W r * (F r) ^ 2) (Ioo (0 : ℝ) 1) := by
    have hrew : (fun r : ℝ => W r * (F r) ^ 2) = fun r => m_xy (xFun r) (yFun r) * (F r) ^ 2 - (R * ((sig_m : ℝ) / 1000)) * (F r) ^ 2 := by
      ext r; dsimp only [W]; ring
    rw [hrew]; exact int_sub_pt hmF2_int (hF2_int.const_mul _)
  -- Integrability of (r*a)*F, (r*b)*F, phi1*F, phi2*F, h1*F, h2*F
  have ha_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |a_xy (xFun r) (yFun r)| ≤ 1 := by
    intro r hr
    have hx_lb : 1 < xFun r := by have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
    have hy_lb : 1 < yFun r := by have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
    dsimp only [a_xy]; rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  have hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |b_xy (xFun r) (yFun r)| ≤ 50 := by
    intro r hr
    have hx_lb : 1 < xFun r := by have := (pointwise_profile_bounds hu hR rpu hr).1; dsimp only [x0Lo] at this; linarith
    have hy_lb : 1 < yFun r := by have := (pointwise_profile_bounds hv hR rpv hr).1; dsimp only [x0Lo] at this; linarith
    have hx_ub : xFun r ≤ 4 := by have := (pointwise_profile_bounds hu hR rpu hr).2.1; linarith [show (1955 / 1000 : ℝ) ^ 2 ≤ 4 by norm_num]
    have hy_ub : yFun r ≤ 4 := by have := (pointwise_profile_bounds hv hR rpv hr).2.1; linarith [show (1955 / 1000 : ℝ) ^ 2 ≤ 4 by norm_num]
    dsimp only [b_xy]; rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : (xFun r) ^ 4 + (xFun r) ^ 3 * yFun r + (xFun r) ^ 2 * (yFun r) ^ 2 + xFun r * (yFun r) ^ 3 + (yFun r) ^ 4 ≤
        ((xFun r) ^ 2 + (yFun r) ^ 2) * ((xFun r) ^ 2 + xFun r * yFun r + (yFun r) ^ 2) := by
      nlinarith [sq_nonneg (xFun r * yFun r)]
    have h2 : (xFun r) ^ 2 + (yFun r) ^ 2 ≤ 50 := by nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      hF_m.aestronglyMeasurable ((1955 / 1000 : ℝ) ^ 6)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by rw [Real.norm_eq_abs]; exact hF_bdd r hr)))
  have hraF_int : IntegrableOn (fun r : ℝ => (r * a_xy (xFun r) (yFun r)) * F r) (Ioo (0 : ℝ) 1) := by
    refine hF_int.bdd_mul (c := (1 : ℝ)) (show Measurable (fun r : ℝ => r * a_xy (xFun r) (yFun r)) by fun_prop).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact mul_le_one₀ hr.2.le (abs_nonneg _) (ha_bdd r hr))
  have hrbF_int : IntegrableOn (fun r : ℝ => (r * b_xy (xFun r) (yFun r)) * F r) (Ioo (0 : ℝ) 1) := by
    refine hF_int.bdd_mul (c := (50 : ℝ)) (show Measurable (fun r : ℝ => r * b_xy (xFun r) (yFun r)) by fun_prop).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      calc r * |b_xy (xFun r) (yFun r)| ≤ 1 * 50 := mul_le_mul hr.2.le (hb_bdd r hr) (abs_nonneg _) (by norm_num)
        _ = 50 := one_mul 50)
  have hphi1F_int : IntegrableOn (fun r : ℝ => phi1 r * F r) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous phi1 := continuous_finset_sum_aux Finset.univ (fun i _ => continuous_const.mul (continuous_P_odd i))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine (hF_int.bdd_mul (c := B) hc.aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall (fun r => by ring))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => hB r (Ioo_subset_Icc_self hr))
  have hphi2F_int : IntegrableOn (fun r : ℝ => phi2 r * F r) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous phi2 := continuous_finset_sum_aux Finset.univ (fun i _ => continuous_const.mul (continuous_P_odd i))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine (hF_int.bdd_mul (c := B) hc.aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall (fun r => by ring))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => hB r (Ioo_subset_Icc_self hr))
  have hh1F_eq : ∫ r in Ioo (0 : ℝ) 1, phi1 r * F r = ∫ r in Ioo (0 : ℝ) 1, h1 r * F r := by
    have hrew : (fun r : ℝ => h1 r * F r) = fun r => phi1 r * F r -
        (((s1_c : ℝ) / 100) * ((r * a_xy (xFun r) (yFun r)) * F r) +
         ((s2_c : ℝ) / 100) * ((r * b_xy (xFun r) (yFun r)) * F r)) := by
      ext r; dsimp only [h1]; rw [hphi1_eq]; ring
    rw [hrew, integral_sub hphi1F_int (int_add_pt (hraF_int.const_mul _) (hrbF_int.const_mul _)),
      integral_add (hraF_int.const_mul _) (hrbF_int.const_mul _),
      integral_const_mul, integral_const_mul, horth_a, horth_b]; ring
  have hh2F_eq : ∫ r in Ioo (0 : ℝ) 1, phi2 r * F r = ∫ r in Ioo (0 : ℝ) 1, h2 r * F r := by
    have hrew : (fun r : ℝ => h2 r * F r) = fun r => phi2 r * F r -
        (((t1_c : ℝ) / 100) * ((r * a_xy (xFun r) (yFun r)) * F r) +
         ((t2_c : ℝ) / 100) * ((r * b_xy (xFun r) (yFun r)) * F r)) := by
      ext r; dsimp only [h2]; rw [hphi2_eq]; ring
    rw [hrew, integral_sub hphi2F_int (int_add_pt (hraF_int.const_mul _) (hrbF_int.const_mul _)),
      integral_add (hraF_int.const_mul _) (hrbF_int.const_mul _),
      integral_const_mul, integral_const_mul, horth_a, horth_b]; ring
  have hh1F_int : IntegrableOn (fun r : ℝ => h1 r * F r) (Ioo (0 : ℝ) 1) := by
    have hrew : (fun r : ℝ => h1 r * F r) = fun r => phi1 r * F r -
        (((s1_c : ℝ) / 100) * ((r * a_xy (xFun r) (yFun r)) * F r) +
         ((s2_c : ℝ) / 100) * ((r * b_xy (xFun r) (yFun r)) * F r)) := by
      ext r; dsimp only [h1]; rw [hphi1_eq]; ring
    rw [hrew]; exact int_sub_pt hphi1F_int (int_add_pt (hraF_int.const_mul _) (hrbF_int.const_mul _))
  have hh2F_int : IntegrableOn (fun r : ℝ => h2 r * F r) (Ioo (0 : ℝ) 1) := by
    have hrew : (fun r : ℝ => h2 r * F r) = fun r => phi2 r * F r -
        (((t1_c : ℝ) / 100) * ((r * a_xy (xFun r) (yFun r)) * F r) +
         ((t2_c : ℝ) / 100) * ((r * b_xy (xFun r) (yFun r)) * F r)) := by
      ext r; dsimp only [h2]; rw [hphi2_eq]; ring
    rw [hrew]; exact int_sub_pt hphi2F_int (int_add_pt (hraF_int.const_mul _) (hrbF_int.const_mul _))
  -- Main energy inequality: I_W <= (∫ ratio / W) * I_W
  set I_W : ℝ := ∫ r in Ioo (0 : ℝ) 1, W r * (F r) ^ 2
  have hIW_nn : 0 ≤ I_W := setIntegral_nonneg measurableSet_Ioo (fun r hr => mul_nonneg (hW_pos r hr).le (sq_nonneg _))
  have hIW_le1 : I_W ≤ R * ((g1_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, h1 r * F r) ^ 2 +
      R * ((g2_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, h2 r * F r) ^ 2 := by
    have hopF := hop hF_m hF_bdd
    have hmul := mul_le_mul_of_nonneg_left hopF hR.le
    rw [← hel_energy] at hmul
    have hIW_eq : I_W = (∫ r in Ioo (0 : ℝ) 1, m_xy (xFun r) (yFun r) * (F r) ^ 2) -
        R * ((sig_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) := by
      dsimp only [I_W]
      have hrew : (fun r : ℝ => W r * (F r) ^ 2) = fun r => m_xy (xFun r) (yFun r) * (F r) ^ 2 -
          (R * ((sig_m : ℝ) / 1000)) * (F r) ^ 2 := by ext r; dsimp only [W]; ring
      rw [hrew, integral_sub hmF2_int (hF2_int.const_mul _), integral_const_mul]
    rw [hIW_eq, ← hh1F_eq, ← hh2F_eq]
    linarith
  -- Apply weighted Cauchy-Schwarz (guarding g1_m = 0 or g2_m = 0!)
  have hg1R_nn : 0 ≤ R * ((g1_m : ℝ) / 1000) := mul_nonneg hR.le (div_nonneg (by exact_mod_cast hg1_nn) (by norm_num))
  have hg2R_nn : 0 ≤ R * ((g2_m : ℝ) / 1000) := mul_nonneg hR.le (div_nonneg (by exact_mod_cast hg2_nn) (by norm_num))
  have hratio_int : IntegrableOn (fun r : ℝ =>
      (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) (Ioo (0 : ℝ) 1) := by
    have hm : Measurable (fun r : ℝ =>
        (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) :=
      ((measurable_const.mul (hh1_m.pow_const 2)).add (measurable_const.mul (hh2_m.pow_const 2))).div hW_m
    exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      hm.aestronglyMeasurable Bmax ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hW_pos r hr).le)]
        exact hratio_bdd r hr)))
  have hterm1_int : IntegrableOn (fun r : ℝ => (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2) / W r) (Ioo (0 : ℝ) 1) := by
    refine hratio_int.mono' ((measurable_const.mul (hh1_m.pow_const 2)).div hW_m).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hW_pos r hr).le)]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2 by positivity]) (hW_pos r hr).le)
  have hterm2_int : IntegrableOn (fun r : ℝ => (R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) (Ioo (0 : ℝ) 1) := by
    refine hratio_int.mono' ((measurable_const.mul (hh2_m.pow_const 2)).div hW_m).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hW_pos r hr).le)]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 by positivity]) (hW_pos r hr).le)
  have hcs1 : R * ((g1_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, h1 r * F r) ^ 2 ≤
      (∫ r in Ioo (0 : ℝ) 1, (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2) / W r) * I_W := by
    set c1 : ℝ := R * ((g1_m : ℝ) / 1000)
    rcases eq_or_lt_of_le hg1R_nn with h0 | hpos
    · rw [← h0]; simp
    · have hh1_div : IntegrableOn (fun r : ℝ => (h1 r) ^ 2 / W r) (Ioo (0 : ℝ) 1) := by
        refine (hterm1_int.const_mul c1⁻¹).congr (Filter.Eventually.of_forall (fun r => ?_))
        change c1⁻¹ * (c1 * (h1 r) ^ 2 / W r) = (h1 r) ^ 2 / W r
        rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hcs := weighted_cauchy_schwarz hW_pos hh1_div hh1F_int hWF2_int
      have hmul := mul_le_mul_of_nonneg_left hcs hpos.le
      have heq : c1 * (∫ r in Ioo (0 : ℝ) 1, (h1 r) ^ 2 / W r) =
          ∫ r in Ioo (0 : ℝ) 1, (c1 * (h1 r) ^ 2) / W r := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by rw [mul_div_assoc])
      rw [← mul_assoc, heq] at hmul
      exact hmul
  have hcs2 : R * ((g2_m : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, h2 r * F r) ^ 2 ≤
      (∫ r in Ioo (0 : ℝ) 1, (R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) * I_W := by
    set c2 : ℝ := R * ((g2_m : ℝ) / 1000)
    rcases eq_or_lt_of_le hg2R_nn with h0 | hpos
    · rw [← h0]; simp
    · have hh2_div : IntegrableOn (fun r : ℝ => (h2 r) ^ 2 / W r) (Ioo (0 : ℝ) 1) := by
        refine (hterm2_int.const_mul c2⁻¹).congr (Filter.Eventually.of_forall (fun r => ?_))
        change c2⁻¹ * (c2 * (h2 r) ^ 2 / W r) = (h2 r) ^ 2 / W r
        rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hcs := weighted_cauchy_schwarz hW_pos hh2_div hh2F_int hWF2_int
      have hmul := mul_le_mul_of_nonneg_left hcs hpos.le
      have heq : c2 * (∫ r in Ioo (0 : ℝ) 1, (h2 r) ^ 2 / W r) =
          ∫ r in Ioo (0 : ℝ) 1, (c2 * (h2 r) ^ 2) / W r := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by rw [mul_div_assoc])
      rw [← mul_assoc, heq] at hmul
      exact hmul
  have hratio_lt1 : ∫ r in Ioo (0 : ℝ) 1,
      (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r < 1 := by
    -- Partition (0, 1) into M_r intervals [k/M_r, (k+1)/M_r)
    let gRatio : ℝ → ℝ := fun r =>
      (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r
    have hpart : ∀ n ≤ M_r, ∫ r in Ioo (0 : ℝ) ((n : ℝ) / (M_r : ℝ)), gRatio r =
        ∑ k ∈ Finset.range n, ∫ r in Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ)), gRatio r := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
        have hn1 : (n : ℝ) + 1 ≤ (M_r : ℝ) := by
          have h : ((n + 1 : ℕ) : ℝ) ≤ (M_r : ℝ) := by exact_mod_cast hn
          push_cast at h; exact h
        have hsub1 : Ioo (0 : ℝ) ((n : ℝ) / (M_r : ℝ)) ⊆ Ioo (0 : ℝ) 1 :=
          Ioo_subset_Ioo_right ((div_le_one hMrR).mpr (by exact_mod_cast (Nat.le_of_succ_le hn)))
        have hsub2 : Ioo ((n : ℝ) / (M_r : ℝ)) (((n : ℝ) + 1) / (M_r : ℝ)) ⊆ Ioo (0 : ℝ) 1 := by
          intro r hr; exact ⟨lt_of_le_of_lt (by positivity) hr.1, lt_of_lt_of_le hr.2 ((div_le_one hMrR).mpr hn1)⟩
        have hle0 : (0 : ℝ) ≤ (n : ℝ) / (M_r : ℝ) := by positivity
        have hle1 : (0 : ℝ) ≤ ((n : ℝ) + 1) / (M_r : ℝ) := by positivity
        have hle2 : (n : ℝ) / (M_r : ℝ) ≤ ((n : ℝ) + 1) / (M_r : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hMrR.le
        have hint1 : IntervalIntegrable gRatio volume (0 : ℝ) ((n : ℝ) / (M_r : ℝ)) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hle0).mpr (hratio_int.mono_set hsub1)
        have hint2 : IntervalIntegrable gRatio volume ((n : ℝ) / (M_r : ℝ)) (((n : ℝ) + 1) / (M_r : ℝ)) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hle2).mpr (hratio_int.mono_set hsub2)
        have hcast : ((n + 1 : ℕ) : ℝ) / (M_r : ℝ) = ((n : ℝ) + 1) / (M_r : ℝ) := by push_cast; rfl
        rw [hcast, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hle1,
          ← intervalIntegral.integral_of_le hle0,
          ← intervalIntegral.integral_of_le hle2,
          intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hfull := hpart M_r (le_refl M_r)
    rw [div_self hMrR.ne'] at hfull
    rw [hfull]
    have hslice_int : ∀ k ∈ Finset.range M_r,
        ∫ r in Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ)), gRatio r ≤
          ((((k : ℝ) + 1) ^ 3 - (k : ℝ) ^ 3) / (3 * (M_r : ℝ) ^ 3)) * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)) := by
      intro k hk
      have hk_lt : k < M_r := Finset.mem_range.mp hk
      have hsub : Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ)) ⊆ Ioo (0 : ℝ) 1 := by
        intro r hr
        have hk1 : (k : ℝ) + 1 ≤ (M_r : ℝ) := by
          have h : ((k + 1 : ℕ) : ℝ) ≤ (M_r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
          push_cast at h; exact h
        exact ⟨lt_of_le_of_lt (by positivity) hr.1,
          lt_of_lt_of_le hr.2 ((div_le_one hMrR).mpr hk1)⟩
      have hc : IntegrableOn (fun r : ℝ => r ^ 2 * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ)))
          (Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ))) :=
        (show Continuous (fun r : ℝ => r ^ 2 * (((B_list.getD k 0 : ℤ) : ℝ) / (SInt : ℝ))) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hm := setIntegral_mono_on (hratio_int.mono_set hsub) hc measurableSet_Ioo (fun r hr => by
        have hpt := hslice_pt k hk_lt r (hsub hr) hr.1.le hr.2.le
        rw [div_le_iff₀ hpt.1]; exact hpt.2)
      have hr2_val : ∫ r in Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ)), r ^ 2 =
          (((k : ℝ) + 1) ^ 3 - (k : ℝ) ^ 3) / (3 * (M_r : ℝ) ^ 3) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hMrR.le), integral_pow]
        rw [div_pow, div_pow, ← sub_div, div_div]; ring
      rw [integral_mul_const, hr2_val] at hm; exact hm
    have hsum_le : ∑ k ∈ Finset.range M_r, ∫ r in Ioo ((k : ℝ) / (M_r : ℝ)) (((k : ℝ) + 1) / (M_r : ℝ)), gRatio r ≤
        (∑ k ∈ Finset.range M_r, ((((k : ℝ) + 1) ^ 3 - (k : ℝ) ^ 3) * ((B_list.getD k 0 : ℤ) : ℝ))) /
          (3 * (M_r : ℝ) ^ 3 * (SInt : ℝ)) := by
      have h1 := Finset.sum_le_sum hslice_int
      refine le_trans h1 (le_of_eq ?_)
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun k _ => by ring)
    have hlt_R : (∑ k ∈ Finset.range M_r, ((((k : ℝ) + 1) ^ 3 - (k : ℝ) ^ 3) * ((B_list.getD k 0 : ℤ) : ℝ))) <
        3 * (M_r : ℝ) ^ 3 * (SInt : ℝ) := by
      rw [foldl_add_eq_finset_sum] at hsum_lt
      have hcast : ((∑ k ∈ Finset.range M_r, (((k : ℤ) + 1) ^ 3 - (k : ℤ) ^ 3) * B_list.getD k 0 : ℤ) : ℝ) <
          ((3 * (M_r : ℤ) ^ 3 * SInt : ℤ) : ℝ) := by exact_mod_cast hsum_lt
      push_cast at hcast; exact hcast
    have hlt1 : (∑ k ∈ Finset.range M_r, ((((k : ℝ) + 1) ^ 3 - (k : ℝ) ^ 3) * ((B_list.getD k 0 : ℤ) : ℝ))) /
        (3 * (M_r : ℝ) ^ 3 * (SInt : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr hlt_R
    linarith
  have hsum_cs : (∫ r in Ioo (0 : ℝ) 1, (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2) / W r) +
      (∫ r in Ioo (0 : ℝ) 1, (R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) =
      ∫ r in Ioo (0 : ℝ) 1, (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r := by
    rw [← integral_add hterm1_int hterm2_int]
    refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => by ring)
  have hIW_0 : I_W = 0 := by
    have hle : I_W ≤ (∫ r in Ioo (0 : ℝ) 1,
        (R * ((g1_m : ℝ) / 1000) * (h1 r) ^ 2 + R * ((g2_m : ℝ) / 1000) * (h2 r) ^ 2) / W r) * I_W := by
      nlinarith [hIW_le1, hcs1, hcs2, hsum_cs]
    nlinarith
  -- Deduce F = 0 a.e. on Ioo 0 1, hence u = v a.e. on X3
  have hae_WF2 : (fun r : ℝ => W r * (F r) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall (fun r hr => mul_nonneg (hW_pos r hr).le (sq_nonneg _)))) hWF2_int).mp hIW_0
  have hae_g_scaled : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), rpu.g (r * R) = rpv.g (r * R) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_WF2
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_WF2] with r hr hmem
    have h0 := hr hmem
    simp only [Pi.zero_apply] at h0
    have hF0 : F r = 0 := by
      rcases mul_eq_zero.mp h0 with hW0 | hF20
      · exfalso; linarith [hW_pos r hmem]
      · exact sq_eq_zero_iff.mp hF20
    have hcub : (xFun r) ^ 3 = (yFun r) ^ 3 := by
      dsimp only [F] at hF0
      rcases mul_eq_zero.mp hF0 with hr0 | hsub0
      · exfalso; linarith [hmem.1]
      · linarith
    have hxy : xFun r = yFun r := by
      rcases lt_trichotomy (xFun r) (yFun r) with hlt | heq | hgt
      · exfalso; exact ne_of_lt (pow_lt_pow_left₀ hlt (sq_nonneg _) (by decide)) hcub
      · exact heq
      · exfalso; exact ne_of_gt (pow_lt_pow_left₀ hgt (sq_nonneg _) (by decide)) hcub
    dsimp only [xFun, yFun] at hxy
    have h1 := rpu.g_nn (r * R)
    have h2 := rpv.g_nn (r * R)
    nlinarith
  have hae_g_Ioi : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), rpu.g s = rpv.g s := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_g_scaled
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    let S1 : Set ℝ := {r : ℝ | ¬ (r ∈ Ioo (0 : ℝ) 1 → rpu.g (r * R) = rpv.g (r * R))}
    have hsub : {s : ℝ | ¬ (s ∈ Ioi (0 : ℝ) → rpu.g s = rpv.g s)} ⊆ (fun s : ℝ => R⁻¹ * s) ⁻¹' S1 := by
      intro s hs
      simp only [Set.mem_setOf_eq, not_forall] at hs
      obtain ⟨hs0, hne⟩ := hs
      have hs_lt : s < R := by
        by_contra hge; push Not at hge
        exact hne (by rw [rpu.g_zero s hge, rpv.g_zero s hge])
      change ¬ (R⁻¹ * s ∈ Ioo (0 : ℝ) 1 → rpu.g ((R⁻¹ * s) * R) = rpv.g ((R⁻¹ * s) * R))
      have hmul : (R⁻¹ * s) * R = s := by field_simp [hR.ne']
      rw [hmul]
      intro hp; exact hne (hp ⟨mul_pos (inv_pos.mpr hR) hs0, by
        rw [inv_mul_eq_div, div_lt_one hR]; exact hs_lt⟩)
    have hpre0 : volume ((fun s : ℝ => R⁻¹ * s) ⁻¹' S1) = 0 := by
      have hsm : (fun s : ℝ => R⁻¹ * s) = fun s => R⁻¹ • s := rfl
      rw [hsm, Measure.addHaar_preimage_smul volume (inv_ne_zero hR.ne'), hae_g_scaled, mul_zero]
    exact measure_mono_null hsub hpre0
  have hae_X : ∀ᵐ x : X3 ∂volume, ‖x‖ ∈ {s : ℝ | rpu.g s = rpv.g s} :=
    ae_X3_of_ae_radial (measurableSet_eq_fun rpu.g_meas rpv.g_meas) hae_g_Ioi
  filter_upwards [rpu.ae_eq, rpv.ae_eq, hae_X] with x hxu hxv hgx
  rw [hxu, hxv]; exact hgx

theorem tf078_uniqueness
    (u v : X3 → ℝ)
    (hu : groundFun u) (hv : groundFun v)
    (hcu : centeredFun u) (hcv : centeredFun v)
    (R : ℝ) (hR : 0 < R)
    (hsu : ∀ᵐ x ∂volume, (0 < u x ↔ ‖x‖ < R))
    (hsv : ∀ᵐ x ∂volume, (0 < v x ↔ ‖x‖ < R)) :
    u =ᵐ[volume] v := by
  obtain ⟨rpu⟩ := exists_radProfile hu hcu hR hsu
  obtain ⟨rpv⟩ := exists_radProfile hv hcv hR hsv
  have hR_ub : R ≤ 917 / 1000 := (ground_M_and_R_bounds hu hR rpu).2
  have hopA : ∀ {F : ℝ → ℝ}, Measurable F → (∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ (1955 / 1000 : ℝ) ^ 6) →
      ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
        (((197 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
        (((303 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 +
        (((0 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi2 r * F r) ^ 2 := by
    intro F hFm hFb
    have h := operator_bound_A hFm hFb
    norm_num at h ⊢; linarith
  have hopB : ∀ {F : ℝ → ℝ}, Measurable F → (∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ (1955 / 1000 : ℝ) ^ 6) →
      ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
        (((172 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
        (((329 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 +
        (((26 : ℤ) : ℝ) / 1000) * (∫ r in Ioo (0 : ℝ) 1, phi2 r * F r) ^ 2 := by
    intro F hFm hFb
    have h := operator_bound_B hFm hFb
    norm_num at h ⊢; linarith
  by_cases h1 : R ≤ 80 / 100
  · exact regime_uniqueness hu hv hR rpu rpv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) hopA cert_regime1_ok
  · push Not at h1
    by_cases h2 : R ≤ 86 / 100
    · exact regime_uniqueness hu hv hR rpu rpv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith) hopA cert_regime2_ok
    · push Not at h2
      exact regime_uniqueness hu hv hR rpu rpv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith) hopB cert_regime3_ok

end Tf078Helpers
