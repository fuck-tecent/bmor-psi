import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.BlockArith

namespace GouLegendre

noncomputable section

/-- A negative power of a number of size at least `N^2/2`. -/
theorem fa_neg_pow {N a d : ℝ} (hN : 0 < N) (ha : N ^ 2 / 2 ≤ a) (hd : 1 / 2 < d) (hd1 : d < 1) :
    a ^ (d - 1) ≤ 2 * N ^ (2 * d - 2) := by
  have hN2 : 0 < N ^ 2 / 2 := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le hN2 ha
  have h1 : a ^ (d - 1) ≤ (N ^ 2 / 2) ^ (d - 1) :=
    (Real.rpow_le_rpow_iff_of_neg ha0 hN2 (by linarith)).mpr ha
  have h2 : (N ^ 2 / 2) ^ (d - 1) = (N ^ 2) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by norm_num)]
  have h3 : (N ^ 2) ^ (d - 1) = N ^ (2 * d - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have h4 : (1 / 2 : ℝ) ^ (d - 1) ≤ 2 := by
    have h5 : (1 / 2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ (1 - d) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1
      ring
    rw [h5]
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 - d ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have h6 : 0 ≤ N ^ (2 * d - 2) := Real.rpow_nonneg hN.le _
  calc a ^ (d - 1) ≤ (N ^ 2) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) := h1.trans_eq h2
    _ = N ^ (2 * d - 2) * (1 / 2 : ℝ) ^ (d - 1) := by rw [h3]
    _ ≤ N ^ (2 * d - 2) * 2 := mul_le_mul_of_nonneg_left h4 h6
    _ = 2 * N ^ (2 * d - 2) := by ring

/-- A positive power of a number of size at most `2 N^2`. -/
theorem fa_pos_pow {N x p : ℝ} (hN : 0 < N) (hx0 : 0 ≤ x) (hx : x ≤ 2 * N ^ 2) (hp0 : 0 ≤ p)
    (hp2 : p ≤ 2) : x ^ p ≤ 4 * N ^ (2 * p) := by
  have h1 : x ^ p ≤ (2 * N ^ 2) ^ p := Real.rpow_le_rpow hx0 hx hp0
  have h2 : (2 * N ^ 2) ^ p = (2 : ℝ) ^ p * (N ^ 2) ^ p :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h3 : (N ^ 2) ^ p = N ^ (2 * p) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hN.le]
  have h4 : (2 : ℝ) ^ p ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hp2
    have h9 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have h5 : 0 ≤ N ^ (2 * p) := Real.rpow_nonneg hN.le _
  calc x ^ p ≤ (2 : ℝ) ^ p * (N ^ 2) ^ p := h1.trans_eq h2
    _ = (2 : ℝ) ^ p * N ^ (2 * p) := by rw [h3]
    _ ≤ 4 * N ^ (2 * p) := mul_le_mul_of_nonneg_right h4 h5

theorem fa_sqrt_rpow {N p : ℝ} (hN : 0 < N) : Real.sqrt (N ^ p) = N ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
  congr 1
  ring

/-- The range `[0, T₀]`. -/
theorem fa_small {N e ω CF T₀ Θ a₁ b₁ : ℝ} (hN : 1 ≤ N) (he0 : 0 < e) (he1 : e ≤ 1)
    (hω2 : ω ≤ 1 / 2) (hCF : 0 ≤ CF) (hT₀0 : 0 ≤ T₀) (hT₀ : T₀ ≤ 2 * N ^ (2 / 5 : ℝ))
    (hΘ : 0 ≤ Θ) (ha : N ^ 2 / 2 ≤ a₁) (hab0 : 0 ≤ b₁ - a₁) (hab : b₁ - a₁ ≤ 4 * N) :
    T₀ * (CF * (1 + T₀) ^ (e / 8) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1))) ≤
      Θ * (48 * CF) * N ^ (1 - ω / 3 + e / 2) := by
  have hN0 : 0 < N := by linarith
  have hp : (1 : ℝ) ≤ N ^ (2 / 5 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h1 : (1 + T₀) ^ (e / 8) ≤ 3 * N ^ ((2 / 5 : ℝ) * (e / 8)) := by
    have h2 : (1 + T₀) ^ (e / 8) ≤ (3 * N ^ (2 / 5 : ℝ)) ^ (e / 8) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h3 : (3 * N ^ (2 / 5 : ℝ)) ^ (e / 8) = (3 : ℝ) ^ (e / 8) * (N ^ (2 / 5 : ℝ)) ^ (e / 8) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h4 : (3 : ℝ) ^ (e / 8) ≤ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
        (show e / 8 ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have h5 : (N ^ (2 / 5 : ℝ)) ^ (e / 8) = N ^ ((2 / 5 : ℝ) * (e / 8)) := by
      rw [← Real.rpow_mul hN0.le]
    have h6 : 0 ≤ N ^ ((2 / 5 : ℝ) * (e / 8)) := Real.rpow_nonneg hN0.le _
    calc (1 + T₀) ^ (e / 8) ≤ (3 : ℝ) ^ (e / 8) * (N ^ (2 / 5 : ℝ)) ^ (e / 8) := h2.trans_eq h3
      _ = (3 : ℝ) ^ (e / 8) * N ^ ((2 / 5 : ℝ) * (e / 8)) := by rw [h5]
      _ ≤ 3 * N ^ ((2 / 5 : ℝ) * (e / 8)) := mul_le_mul_of_nonneg_right h4 h6
  have h7 : a₁ ^ ((1 / 2 + e / 100) - 1) ≤ 2 * N ^ (2 * (1 / 2 + e / 100) - 2) :=
    fa_neg_pow hN0 ha (by linarith) (by linarith)
  have hA : 0 ≤ a₁ ^ ((1 / 2 + e / 100) - 1) :=
    Real.rpow_nonneg (le_trans (by positivity) ha) _
  have h8 : T₀ * (1 + T₀) ^ (e / 8) ≤ 2 * N ^ (2 / 5 : ℝ) * (3 * N ^ ((2 / 5 : ℝ) * (e / 8))) :=
    mul_le_mul hT₀ h1 (Real.rpow_nonneg (by linarith) _) (by positivity)
  have h9 : (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1) ≤
      4 * N * (2 * N ^ (2 * (1 / 2 + e / 100) - 2)) :=
    mul_le_mul hab h7 hA (by positivity)
  have h10 : (T₀ * (1 + T₀) ^ (e / 8)) * ((b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) ≤
      (2 * N ^ (2 / 5 : ℝ) * (3 * N ^ ((2 / 5 : ℝ) * (e / 8)))) *
        (4 * N * (2 * N ^ (2 * (1 / 2 + e / 100) - 2))) :=
    mul_le_mul h8 h9 (mul_nonneg hab0 hA) (by positivity)
  have h11 : N ^ (2 / 5 : ℝ) * N ^ ((2 / 5 : ℝ) * (e / 8)) * N ^ (1 : ℝ) *
      N ^ (2 * (1 / 2 + e / 100) - 2) ≤ N ^ (1 - ω / 3 + e / 2) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have h12 : (0 : ℝ) ≤ Θ * CF := mul_nonneg hΘ hCF
  calc T₀ * (CF * (1 + T₀) ^ (e / 8) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)))
      = Θ * CF * ((T₀ * (1 + T₀) ^ (e / 8)) * ((b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1))) := by
        ring
    _ ≤ Θ * CF * ((2 * N ^ (2 / 5 : ℝ) * (3 * N ^ ((2 / 5 : ℝ) * (e / 8)))) *
          (4 * N * (2 * N ^ (2 * (1 / 2 + e / 100) - 2)))) := mul_le_mul_of_nonneg_left h10 h12
    _ = Θ * CF * 48 * (N ^ (2 / 5 : ℝ) * N ^ ((2 / 5 : ℝ) * (e / 8)) * N ^ (1 : ℝ) *
          N ^ (2 * (1 / 2 + e / 100) - 2)) := by
        rw [Real.rpow_one]
        ring
    _ ≤ Θ * CF * 48 * N ^ (1 - ω / 3 + e / 2) := mul_le_mul_of_nonneg_left h11 (by positivity)
    _ = Θ * (48 * CF) * N ^ (1 - ω / 3 + e / 2) := by ring

/-- A low block. -/
theorem fa_low {N e ω CB H Θ a₁ b₁ : ℝ} (hN : 1 ≤ N) (he0 : 0 < e) (he1 : e ≤ 1) (hω : 0 < ω)
    (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB) (hH1 : 1 ≤ H) (hHN : H ≤ N) (hΘ : 0 ≤ Θ)
    (ha : N ^ 2 / 2 ≤ a₁) (hba0 : 0 ≤ b₁ + Θ - a₁) (hba : b₁ + Θ - a₁ ≤ 5 * N)
    (hb0 : 0 ≤ b₁ + Θ) (hb : b₁ + Θ ≤ 2 * N ^ 2) :
    Θ * a₁ ^ ((1 / 2 + e / 100) - 1) *
        Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4)))) ≤
      Θ * (2 * Real.sqrt (10 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have h7 : a₁ ^ ((1 / 2 + e / 100) - 1) ≤ 2 * N ^ (2 * (1 / 2 + e / 100) - 2) :=
    fa_neg_pow hN0 ha (by linarith) (by linarith)
  have hHp : H ^ (1 - ω + e / 4) ≤ N ^ (1 - ω + e / 4) :=
    Real.rpow_le_rpow hH0.le hHN (by linarith)
  have hHp0 : 0 ≤ H ^ (1 - ω + e / 4) := Real.rpow_nonneg hH0.le _
  have h1 : (b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4))) ≤
      (5 * N) * ((2 * N ^ 2) * (CB * N ^ (1 - ω + e / 4))) := by
    apply mul_le_mul hba _ (by positivity) (by positivity)
    apply mul_le_mul hb _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hHp hCB
  have h2 : (5 * N) * ((2 * N ^ 2) * (CB * N ^ (1 - ω + e / 4))) =
      (10 * CB) * N ^ (4 - ω + e / 4) := by
    have : N ^ (4 - ω + e / 4) = N ^ (1 : ℝ) * N ^ (2 : ℝ) * N ^ (1 - ω + e / 4) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    rw [this, Real.rpow_one, Real.rpow_two]
    ring
  have h3 : Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4)))) ≤
      Real.sqrt (10 * CB) * N ^ ((4 - ω + e / 4) / 2) := by
    have h4 : Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4)))) ≤
        Real.sqrt ((10 * CB) * N ^ (4 - ω + e / 4)) := Real.sqrt_le_sqrt (h1.trans_eq h2)
    have hs : Real.sqrt ((10 * CB) * N ^ (4 - ω + e / 4)) =
        Real.sqrt (10 * CB) * N ^ ((4 - ω + e / 4) / 2) := by
      rw [Real.sqrt_mul (by positivity), fa_sqrt_rpow hN0]
    exact h4.trans_eq hs
  have hA : 0 ≤ a₁ ^ ((1 / 2 + e / 100) - 1) :=
    Real.rpow_nonneg (le_trans (by positivity) ha) _
  have h5 : a₁ ^ ((1 / 2 + e / 100) - 1) *
      Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4)))) ≤
      (2 * N ^ (2 * (1 / 2 + e / 100) - 2)) * (Real.sqrt (10 * CB) * N ^ ((4 - ω + e / 4) / 2)) :=
    mul_le_mul h7 h3 (Real.sqrt_nonneg _) (by positivity)
  have h6 : N ^ (2 * (1 / 2 + e / 100) - 2) * N ^ ((4 - ω + e / 4) / 2) ≤
      N ^ (1 - ω / 3 + e / 4) := by
    apply rpow_mul_le_of_add_le hN
    nlinarith
  calc Θ * a₁ ^ ((1 / 2 + e / 100) - 1) *
        Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4))))
      = Θ * (a₁ ^ ((1 / 2 + e / 100) - 1) *
        Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * (CB * H ^ (1 - ω + e / 4))))) := by ring
    _ ≤ Θ * ((2 * N ^ (2 * (1 / 2 + e / 100) - 2)) *
          (Real.sqrt (10 * CB) * N ^ ((4 - ω + e / 4) / 2))) := mul_le_mul_of_nonneg_left h5 hΘ
    _ = Θ * (2 * Real.sqrt (10 * CB)) *
          (N ^ (2 * (1 / 2 + e / 100) - 2) * N ^ ((4 - ω + e / 4) / 2)) := by ring
    _ ≤ Θ * (2 * Real.sqrt (10 * CB)) * N ^ (1 - ω / 3 + e / 4) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)

/-- A high block (one endpoint). -/
theorem fa_high {N e ω CB H b : ℝ} (hN : 1 ≤ N) (he0 : 0 < e) (he1 : e ≤ 1) (hω : 0 < ω)
    (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB) (hNH : N ≤ H)
    (hb0 : 0 ≤ b + N ^ (1 - ω / 3)) (hb : b + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    (b + N ^ (1 - ω / 3)) ^ (1 / 2 + e / 100) *
        Real.sqrt (N ^ (1 - ω / 3) * ((b + N ^ (1 - ω / 3)) * (CB * H ^ (1 - ω + e / 4)))) / H ≤
      N ^ (1 - ω / 3) * (4 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have h1 : (b + Θ) ^ (1 / 2 + e / 100) ≤ 4 * N ^ (2 * (1 / 2 + e / 100)) :=
    fa_pos_pow hN0 hb0 hb (by linarith) (by linarith)
  have hHp0 : 0 ≤ H ^ (1 - ω + e / 4) := Real.rpow_nonneg hH0.le _
  have h2 : Θ * ((b + Θ) * (CB * H ^ (1 - ω + e / 4))) ≤
      (2 * CB) * (Θ * N ^ (2 : ℝ) * H ^ (1 - ω + e / 4)) := by
    have h3 : (b + Θ) * (CB * H ^ (1 - ω + e / 4)) ≤ (2 * N ^ 2) * (CB * H ^ (1 - ω + e / 4)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hΘ0.le
    rw [Real.rpow_two]
    calc Θ * ((b + Θ) * (CB * H ^ (1 - ω + e / 4)))
        ≤ Θ * ((2 * N ^ 2) * (CB * H ^ (1 - ω + e / 4))) := h4
      _ = (2 * CB) * (Θ * N ^ 2 * H ^ (1 - ω + e / 4)) := by ring
  have h5 : Real.sqrt (Θ * ((b + Θ) * (CB * H ^ (1 - ω + e / 4)))) ≤
      Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) * H ^ ((1 - ω + e / 4) / 2)) := by
    have h6 := Real.sqrt_le_sqrt h2
    have hs : Real.sqrt ((2 * CB) * (Θ * N ^ (2 : ℝ) * H ^ (1 - ω + e / 4))) =
        Real.sqrt (2 * CB) *
          (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) * H ^ ((1 - ω + e / 4) / 2)) := by
      have h7 : N ^ ((2 : ℝ) / 2) = N ^ (1 : ℝ) := by norm_num
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * CB by positivity)
          (Θ * N ^ (2 : ℝ) * H ^ (1 - ω + e / 4)),
        Real.sqrt_mul (show (0 : ℝ) ≤ Θ * N ^ (2 : ℝ) by positivity) (H ^ (1 - ω + e / 4)),
        Real.sqrt_mul hΘ0.le (N ^ (2 : ℝ)), hΘdef, fa_sqrt_rpow hN0, fa_sqrt_rpow hN0,
        fa_sqrt_rpow hH0, h7]
    exact h6.trans_eq hs
  have h8 : H ^ ((1 - ω + e / 4) / 2) / H ≤ N ^ ((1 - ω + e / 4) / 2 - 1) := by
    have h9 : H ^ ((1 - ω + e / 4) / 2) / H = H ^ ((1 - ω + e / 4) / 2 - 1) := by
      rw [Real.rpow_sub hH0, Real.rpow_one]
    rw [h9]
    exact (Real.rpow_le_rpow_iff_of_neg hH0 hN0 (by linarith)).mpr hNH
  have h10 : (b + Θ) ^ (1 / 2 + e / 100) *
      Real.sqrt (Θ * ((b + Θ) * (CB * H ^ (1 - ω + e / 4)))) / H ≤
      (4 * N ^ (2 * (1 / 2 + e / 100))) *
        (Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
          N ^ ((1 - ω + e / 4) / 2 - 1))) := by
    have h11 : (b + Θ) ^ (1 / 2 + e / 100) *
        Real.sqrt (Θ * ((b + Θ) * (CB * H ^ (1 - ω + e / 4)))) / H ≤
        (4 * N ^ (2 * (1 / 2 + e / 100))) *
          (Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
            H ^ ((1 - ω + e / 4) / 2))) / H := by
      apply div_le_div_of_nonneg_right _ hH0.le
      exact mul_le_mul h1 h5 (Real.sqrt_nonneg _) (by positivity)
    have h13 : (4 * N ^ (2 * (1 / 2 + e / 100))) *
          (Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
            H ^ ((1 - ω + e / 4) / 2))) / H =
        (4 * N ^ (2 * (1 / 2 + e / 100))) *
          (Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
            (H ^ ((1 - ω + e / 4) / 2) / H))) := by
      ring
    rw [h13] at h11
    refine h11.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have h12 : N ^ (2 * (1 / 2 + e / 100)) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
      N ^ ((1 - ω + e / 4) / 2 - 1)) ≤ N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  refine h10.trans ?_
  calc (4 * N ^ (2 * (1 / 2 + e / 100))) *
        (Real.sqrt (2 * CB) * (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) *
          N ^ ((1 - ω + e / 4) / 2 - 1)))
      = (4 * Real.sqrt (2 * CB)) * (N ^ (2 * (1 / 2 + e / 100)) *
        (N ^ ((1 - ω / 3) / 2) * N ^ (1 : ℝ) * N ^ ((1 - ω + e / 4) / 2 - 1))) := by ring
    _ ≤ (4 * Real.sqrt (2 * CB)) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4)) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = Θ * (4 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
        rw [hΘdef]
        ring

/-- The tail beyond `T = N^(7/5)`. -/
theorem fa_tail {N e ω CF x : ℝ} (hN : 1 ≤ N) (he0 : 0 < e) (he1 : e ≤ 1) (hω : 0 < ω)
    (hω2 : ω ≤ 1 / 2) (hCF : 0 ≤ CF) (hx0 : 0 ≤ x) (hx : x ≤ 2 * N ^ 2) :
    16 * CF * x ^ ((1 / 2 + e / 100) + 1) * (N ^ (7 / 5 : ℝ)) ^ (e / 8 - 1) ≤
      N ^ (1 - ω / 3) * (64 * CF) * N ^ (1 - ω / 3 + e / 2) := by
  have hN0 : 0 < N := by linarith
  have h1 : x ^ ((1 / 2 + e / 100) + 1) ≤ 4 * N ^ (2 * ((1 / 2 + e / 100) + 1)) :=
    fa_pos_pow hN0 hx0 hx (by linarith) (by linarith)
  have h2 : (N ^ (7 / 5 : ℝ)) ^ (e / 8 - 1) = N ^ ((7 / 5 : ℝ) * (e / 8 - 1)) := by
    rw [← Real.rpow_mul hN0.le]
  have h3 : N ^ (2 * ((1 / 2 + e / 100) + 1)) * N ^ ((7 / 5 : ℝ) * (e / 8 - 1)) ≤
      N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 2) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have h4 : 0 ≤ N ^ ((7 / 5 : ℝ) * (e / 8 - 1)) := Real.rpow_nonneg hN0.le _
  rw [h2]
  calc 16 * CF * x ^ ((1 / 2 + e / 100) + 1) * N ^ ((7 / 5 : ℝ) * (e / 8 - 1))
      ≤ 16 * CF * (4 * N ^ (2 * ((1 / 2 + e / 100) + 1))) * N ^ ((7 / 5 : ℝ) * (e / 8 - 1)) := by
        apply mul_le_mul_of_nonneg_right _ h4
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (64 * CF) * (N ^ (2 * ((1 / 2 + e / 100) + 1)) * N ^ ((7 / 5 : ℝ) * (e / 8 - 1))) := by
        ring
    _ ≤ (64 * CF) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = N ^ (1 - ω / 3) * (64 * CF) * N ^ (1 - ω / 3 + e / 2) := by ring

/-- The number of dyadic blocks is at most a small power of `N`. -/
theorem fa_J {n J : ℕ} {e : ℝ} (hn : 1 ≤ n) (he0 : 0 < e) (hJ : 2 ^ J ≤ n) :
    (J : ℝ) ≤ 16 / e * (n : ℝ) ^ (e / 8) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((2 : ℝ) ^ J) ≤ n := by exact_mod_cast hJ
  have h2 : (J : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have h3 : Real.log n ≤ (n : ℝ) ^ (e / 8) / (e / 8) :=
    Real.log_le_rpow_div hn0.le (by positivity)
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h5 : (J : ℝ) * (1 / 2) ≤ (n : ℝ) ^ (e / 8) / (e / 8) := by
    have h6 : (J : ℝ) * (1 / 2) ≤ (J : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg J)
    linarith
  have h7 : (n : ℝ) ^ (e / 8) / (e / 8) = 8 / e * (n : ℝ) ^ (e / 8) := by
    field_simp
  rw [h7] at h5
  have h8 : 16 / e * (n : ℝ) ^ (e / 8) = 2 * (8 / e * (n : ℝ) ^ (e / 8)) := by ring
  rw [h8]
  linarith

/-- The pole term. -/
theorem fa_D2J {N e ω a₁ b₁ : ℝ} (hN : 1 ≤ N) (he0 : 0 < e) (he1 : e ≤ 1) (hω : 0 < ω)
    (hω2 : ω ≤ 1 / 2) (ha : N ^ 2 / 2 ≤ a₁) (hab0 : 0 ≤ b₁ - a₁) (hab : b₁ - a₁ ≤ 4 * N)
    (hb0 : 0 ≤ b₁ + N ^ (1 - ω / 3)) (hb : b₁ + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    1 / (2 * Real.pi) *
        (2 * N ^ (3 / 4 : ℝ) * (N ^ (1 - ω / 3) * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) /
            (1 - (1 / 2 + e / 100)) +
          4 * (b₁ + N ^ (1 - ω / 3)) ^ ((1 / 2 + e / 100) + 1) / (N ^ (3 / 4 : ℝ)) ^ 2) ≤
      N ^ (1 - ω / 3) * 80 * N ^ (1 - ω / 3 + e / 2) := by
  have hN0 : 0 < N := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have h7 : a₁ ^ ((1 / 2 + e / 100) - 1) ≤ 2 * N ^ (2 * (1 / 2 + e / 100) - 2) :=
    fa_neg_pow hN0 ha (by linarith) (by linarith)
  have hA : 0 ≤ a₁ ^ ((1 / 2 + e / 100) - 1) :=
    Real.rpow_nonneg (le_trans (by positivity) ha) _
  have h1 : (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1) ≤
      4 * N * (2 * N ^ (2 * (1 / 2 + e / 100) - 2)) :=
    mul_le_mul hab h7 hA (by positivity)
  have hden : (1 / 4 : ℝ) ≤ 1 - (1 / 2 + e / 100) := by linarith
  have hden0 : (0 : ℝ) < 1 - (1 / 2 + e / 100) := by linarith
  have hT : 0 < N ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN0 _
  -- first term
  have hfirst : 2 * N ^ (3 / 4 : ℝ) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) /
      (1 - (1 / 2 + e / 100)) ≤ Θ * 64 * N ^ (1 - ω / 3 + e / 2) := by
    rw [div_le_iff₀ hden0]
    have h2 : N ^ (3 / 4 : ℝ) * N ^ (1 : ℝ) * N ^ (2 * (1 / 2 + e / 100) - 2) ≤
        N ^ (1 - ω / 3 + e / 2) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      nlinarith
    have hγ : 0 ≤ N ^ (1 - ω / 3 + e / 2) := Real.rpow_nonneg hN0.le _
    calc 2 * N ^ (3 / 4 : ℝ) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1))
        = 2 * N ^ (3 / 4 : ℝ) * Θ * ((b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) := by ring
      _ ≤ 2 * N ^ (3 / 4 : ℝ) * Θ * (4 * N * (2 * N ^ (2 * (1 / 2 + e / 100) - 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Θ * 16 * (N ^ (3 / 4 : ℝ) * N ^ (1 : ℝ) * N ^ (2 * (1 / 2 + e / 100) - 2)) := by
          rw [Real.rpow_one]
          ring
      _ ≤ Θ * 16 * N ^ (1 - ω / 3 + e / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Θ * 64 * N ^ (1 - ω / 3 + e / 2) * (1 - (1 / 2 + e / 100)) := by
          have h3 : 0 ≤ Θ * N ^ (1 - ω / 3 + e / 2) := mul_nonneg hΘ0.le hγ
          nlinarith
  -- second term
  have hsecond : 4 * (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) / (N ^ (3 / 4 : ℝ)) ^ 2 ≤
      Θ * 16 * N ^ (1 - ω / 3 + e / 2) := by
    have h4 : (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) ≤ 4 * N ^ (2 * ((1 / 2 + e / 100) + 1)) :=
      fa_pos_pow hN0 hb0 hb (by linarith) (by linarith)
    have h5 : (N ^ (3 / 4 : ℝ)) ^ 2 = N ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    rw [h5, div_le_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    have h6 : N ^ (2 * ((1 / 2 + e / 100) + 1)) ≤
        N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 2) * N ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      nlinarith
    calc 4 * (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1)
        ≤ 4 * (4 * N ^ (2 * ((1 / 2 + e / 100) + 1))) := by linarith
      _ = 16 * N ^ (2 * ((1 / 2 + e / 100) + 1)) := by ring
      _ ≤ 16 * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 2) * N ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = Θ * 16 * N ^ (1 - ω / 3 + e / 2) * N ^ (3 / 2 : ℝ) := by
          rw [hΘdef]
          ring
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Real.pi_gt_three
    linarith
  have hsum0 : 0 ≤ 2 * N ^ (3 / 4 : ℝ) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) /
      (1 - (1 / 2 + e / 100)) +
      4 * (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) / (N ^ (3 / 4 : ℝ)) ^ 2 := by
    have hx1 : 0 ≤ (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) := Real.rpow_nonneg hb0 _
    positivity
  calc 1 / (2 * Real.pi) *
        (2 * N ^ (3 / 4 : ℝ) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) /
            (1 - (1 / 2 + e / 100)) +
          4 * (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) / (N ^ (3 / 4 : ℝ)) ^ 2)
      ≤ 1 * (2 * N ^ (3 / 4 : ℝ) * (Θ * (b₁ - a₁) * a₁ ^ ((1 / 2 + e / 100) - 1)) /
            (1 - (1 / 2 + e / 100)) +
          4 * (b₁ + Θ) ^ ((1 / 2 + e / 100) + 1) / (N ^ (3 / 4 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hpi hsum0
    _ ≤ Θ * 80 * N ^ (1 - ω / 3 + e / 2) := by
        rw [one_mul]
        linarith

end

end GouLegendre
