import Mathlib

namespace GouLegendre

noncomputable section

theorem rpow_mul_le_of_add_le {H p q s : ℝ} (hH : 1 ≤ H) (h : p + q ≤ s) :
    H ^ p * H ^ q ≤ H ^ s := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hH h

theorem sq_mul_exp_le_one {M : ℝ} : M ^ 2 * Real.exp (-M ^ 2 / 2) ≤ 1 := by
  have h1 : 1 + M ^ 2 / 4 ≤ Real.exp (M ^ 2 / 4) := by
    have := Real.add_one_le_exp (M ^ 2 / 4)
    linarith
  have h2 : Real.exp (M ^ 2 / 2) = Real.exp (M ^ 2 / 4) * Real.exp (M ^ 2 / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : M ^ 2 ≤ Real.exp (M ^ 2 / 2) := by
    rw [h2]
    have h0 : (0 : ℝ) ≤ 1 + M ^ 2 / 4 := by positivity
    have h4 : (1 + M ^ 2 / 4) * (1 + M ^ 2 / 4) ≤ Real.exp (M ^ 2 / 4) * Real.exp (M ^ 2 / 4) :=
      mul_le_mul h1 h1 h0 (Real.exp_pos _).le
    nlinarith [sq_nonneg (1 - M ^ 2 / 4)]
  have h5 : Real.exp (-M ^ 2 / 2) = (Real.exp (M ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h5, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h3

theorem two_mul_rpow_le {H₂ H p : ℝ} (hH : 0 < H) (hH₂ : 0 < H₂) (h2 : H₂ ≤ 2 * H) (hp0 : 0 ≤ p)
    (hp2 : p ≤ 2) : H₂ ^ p ≤ 4 * H ^ p := by
  have h6 : H₂ ^ p ≤ (2 * H) ^ p := Real.rpow_le_rpow hH₂.le h2 hp0
  have h7 : (2 * H) ^ p = (2 : ℝ) ^ p * H ^ p := Real.mul_rpow (by norm_num) hH.le
  have h8 : (2 : ℝ) ^ p ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hp2
    have h9 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have h10 : 0 ≤ H ^ p := Real.rpow_nonneg hH.le _
  rw [h7] at h6
  exact h6.trans (mul_le_mul_of_nonneg_right h8 h10)

theorem M_rpow_le {M H ω a : ℝ} (hH : 1 ≤ H) (hω2 : ω ≤ 1 / 2) (hM0 : 0 ≤ M) (hMω : M ≤ H ^ ω)
    (ha : 0 ≤ a) : M ^ a ≤ H ^ (a / 2) := by
  have hMhalf : M ≤ H ^ (1 / 2 : ℝ) := hMω.trans (Real.rpow_le_rpow_of_exponent_le hH hω2)
  calc M ^ a ≤ (H ^ (1 / 2 : ℝ)) ^ a := Real.rpow_le_rpow hM0 hMhalf ha
    _ = H ^ (a / 2) := by
        rw [← Real.rpow_mul (by linarith)]
        congr 1
        ring

/-- term 1 -/
theorem arith_T1 {Cm H H₂ e : ℝ} (hCm : 0 ≤ Cm) (hH : 1 ≤ H) (hH2 : H₂ ≤ 2 * H) (he : 0 ≤ e) :
    Cm * H₂ ≤ 2 * Cm * H ^ (1 + e) := by
  have h1 : H ≤ H ^ (1 + e) := by
    have := Real.rpow_le_rpow_of_exponent_le hH (show (1 : ℝ) ≤ 1 + e by linarith)
    rwa [Real.rpow_one] at this
  calc Cm * H₂ ≤ Cm * (2 * H) := mul_le_mul_of_nonneg_left hH2 hCm
    _ ≤ Cm * (2 * H ^ (1 + e)) := by gcongr
    _ = 2 * Cm * H ^ (1 + e) := by ring

/-- term 2 -/
theorem arith_T2 {Cm H H₂ M E0 ω e : ℝ} (hCm : 0 ≤ Cm) (hH : 1 ≤ H) (hH₂ : 0 < H₂)
    (hH2 : H₂ ≤ 2 * H) (hω2 : ω ≤ 1 / 2) (hM0 : 0 ≤ M) (hMω : M ≤ H ^ ω) (he : 0 ≤ e)
    (hE0 : 0 ≤ E0) (hE : E0 ≤ H ^ (-(8 / 15) : ℝ)) :
    Cm * (E0 * (H₂ * M ^ (1 + e / 4))) ≤ 2 * Cm * H ^ (1 + e) := by
  have hH0 : 0 < H := by linarith
  have h1 : M ^ (1 + e / 4) ≤ H ^ ((1 + e / 4) / 2) := M_rpow_le hH hω2 hM0 hMω (by linarith)
  have h2 : H₂ * M ^ (1 + e / 4) ≤ 2 * H * H ^ ((1 + e / 4) / 2) :=
    mul_le_mul hH2 h1 (Real.rpow_nonneg hM0 _) (by positivity)
  have h3 : E0 * (H₂ * M ^ (1 + e / 4)) ≤
      H ^ (-(8 / 15) : ℝ) * (2 * H * H ^ ((1 + e / 4) / 2)) :=
    mul_le_mul hE h2 (mul_nonneg hH₂.le (Real.rpow_nonneg hM0 _)) (Real.rpow_nonneg hH0.le _)
  have h4 : H ^ (-(8 / 15) : ℝ) * (2 * H * H ^ ((1 + e / 4) / 2)) =
      2 * (H ^ (-(8 / 15) : ℝ) * H ^ (1 : ℝ) * H ^ ((1 + e / 4) / 2)) := by
    rw [Real.rpow_one]
    ring
  have h5 : H ^ (-(8 / 15) : ℝ) * H ^ (1 : ℝ) * H ^ ((1 + e / 4) / 2) ≤ H ^ (1 + e) := by
    rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH
    linarith
  calc Cm * (E0 * (H₂ * M ^ (1 + e / 4)))
      ≤ Cm * (H ^ (-(8 / 15) : ℝ) * (2 * H * H ^ ((1 + e / 4) / 2))) :=
        mul_le_mul_of_nonneg_left h3 hCm
    _ = 2 * Cm * (H ^ (-(8 / 15) : ℝ) * H ^ (1 : ℝ) * H ^ ((1 + e / 4) / 2)) := by
        rw [h4]
        ring
    _ ≤ 2 * Cm * H ^ (1 + e) := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- term 3 -/
theorem arith_T3 {Cm H H₂ M E0 ω e : ℝ} (hCm : 0 ≤ Cm) (hH : 1 ≤ H) (hH₂ : 0 < H₂)
    (hH2 : H₂ ≤ 2 * H) (hω2 : ω ≤ 1 / 2) (hM0 : 0 ≤ M) (hMω : M ≤ H ^ ω) (he : 0 ≤ e)
    (hE0 : 0 ≤ E0) (hE : E0 ≤ H ^ (-(8 / 15) : ℝ)) :
    Cm * (E0 * (H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) ≤ 4 * Cm * H ^ (1 + e) := by
  have hH0 : 0 < H := by linarith
  have h1 : M ^ (e / 4) ≤ H ^ (e / 4 / 2) := M_rpow_le hH hω2 hM0 hMω (by linarith)
  have h2 : H₂ ^ (1 + 2 / 5 : ℝ) ≤ 4 * H ^ (1 + 2 / 5 : ℝ) :=
    two_mul_rpow_le hH0 hH₂ hH2 (by norm_num) (by norm_num)
  have h3 : H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4) ≤ 4 * H ^ (1 + 2 / 5 : ℝ) * H ^ (e / 4 / 2) :=
    mul_le_mul h2 h1 (Real.rpow_nonneg hM0 _) (by positivity)
  have h4 : E0 * (H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4)) ≤
      H ^ (-(8 / 15) : ℝ) * (4 * H ^ (1 + 2 / 5 : ℝ) * H ^ (e / 4 / 2)) :=
    mul_le_mul hE h3 (mul_nonneg (Real.rpow_nonneg hH₂.le _) (Real.rpow_nonneg hM0 _))
      (Real.rpow_nonneg hH0.le _)
  have h5 : H ^ (-(8 / 15) : ℝ) * H ^ (1 + 2 / 5 : ℝ) * H ^ (e / 4 / 2) ≤ H ^ (1 + e) := by
    rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH
    linarith
  calc Cm * (E0 * (H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4)))
      ≤ Cm * (H ^ (-(8 / 15) : ℝ) * (4 * H ^ (1 + 2 / 5 : ℝ) * H ^ (e / 4 / 2))) :=
        mul_le_mul_of_nonneg_left h4 hCm
    _ = 4 * Cm * (H ^ (-(8 / 15) : ℝ) * H ^ (1 + 2 / 5 : ℝ) * H ^ (e / 4 / 2)) := by ring
    _ ≤ 4 * Cm * H ^ (1 + e) := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- the square of the sup bound -/
theorem arith_AA {A CF H e : ℝ} (hCF : 0 ≤ CF) (hH : 1 ≤ H) (hA0 : 0 ≤ A)
    (hAle : A ≤ 4 * CF * H ^ (e / 8)) : A * A ≤ 16 * CF ^ 2 * H ^ (2 * (e / 8)) := by
  have hH0 : 0 < H := by linarith
  have h0 : 0 ≤ 4 * CF * H ^ (e / 8) := by positivity
  have h1 : A * A ≤ (4 * CF * H ^ (e / 8)) * (4 * CF * H ^ (e / 8)) :=
    mul_le_mul hAle hAle hA0 h0
  have h2 : H ^ (e / 8) * H ^ (e / 8) = H ^ (2 * (e / 8)) := by
    rw [← Real.rpow_add hH0]
    congr 1
    ring
  calc A * A ≤ (4 * CF * H ^ (e / 8)) * (4 * CF * H ^ (e / 8)) := h1
    _ = 16 * CF ^ 2 * (H ^ (e / 8) * H ^ (e / 8)) := by ring
    _ = 16 * CF ^ 2 * H ^ (2 * (e / 8)) := by rw [h2]

/-- term 4 -/
theorem arith_T4 {A CF C₁ Ck H M ω e : ℝ} (hCF : 0 ≤ CF) (hC₁ : 0 ≤ C₁) (hCk : 0 ≤ Ck)
    (hH : 1 ≤ H) (hω2 : ω ≤ 1 / 2) (hM0 : 0 ≤ M) (hMω : M ≤ H ^ ω) (he : 0 ≤ e) (hA0 : 0 ≤ A)
    (hAA : A * A ≤ 16 * CF ^ 2 * H ^ (2 * (e / 8))) :
    (2 * (A * A) + C₁) * (Ck * M ^ (1 + (1 + e / 4))) ≤ (32 * CF ^ 2 + C₁) * Ck * H ^ (1 + e) := by
  have hH0 : 0 < H := by linarith
  have hH2ε : (1 : ℝ) ≤ H ^ (2 * (e / 8)) := Real.one_le_rpow hH (by positivity)
  have h1 : M ^ (1 + (1 + e / 4)) ≤ H ^ ((1 + (1 + e / 4)) / 2) :=
    M_rpow_le hH hω2 hM0 hMω (by linarith)
  have h2 : 2 * (A * A) + C₁ ≤ (32 * CF ^ 2 + C₁) * H ^ (2 * (e / 8)) := by
    have h3 : C₁ ≤ C₁ * H ^ (2 * (e / 8)) := le_mul_of_one_le_right hC₁ hH2ε
    linarith
  have h3 : (2 * (A * A) + C₁) * (Ck * M ^ (1 + (1 + e / 4))) ≤
      ((32 * CF ^ 2 + C₁) * H ^ (2 * (e / 8))) * (Ck * H ^ ((1 + (1 + e / 4)) / 2)) := by
    apply mul_le_mul h2 _ (mul_nonneg hCk (Real.rpow_nonneg hM0 _)) (by positivity)
    exact mul_le_mul_of_nonneg_left h1 hCk
  have h4 : H ^ (2 * (e / 8)) * H ^ ((1 + (1 + e / 4)) / 2) ≤ H ^ (1 + e) := by
    apply rpow_mul_le_of_add_le hH
    linarith
  have h5 : (0 : ℝ) ≤ (32 * CF ^ 2 + C₁) * Ck := by positivity
  calc (2 * (A * A) + C₁) * (Ck * M ^ (1 + (1 + e / 4)))
      ≤ ((32 * CF ^ 2 + C₁) * H ^ (2 * (e / 8))) * (Ck * H ^ ((1 + (1 + e / 4)) / 2)) := h3
    _ = (32 * CF ^ 2 + C₁) * Ck * (H ^ (2 * (e / 8)) * H ^ ((1 + (1 + e / 4)) / 2)) := by ring
    _ ≤ (32 * CF ^ 2 + C₁) * Ck * H ^ (1 + e) := mul_le_mul_of_nonneg_left h4 h5

/-- term 5 -/
theorem arith_T5 {C₁ Ck H H₂ M ω e : ℝ} (hC₁ : 0 ≤ C₁) (hCk : 0 ≤ Ck) (hH : 1 ≤ H)
    (hH₂ : 0 < H₂) (hH2 : H₂ ≤ 2 * H) (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hMω : M ≤ H ^ ω) (he : 0 ≤ e) (he1 : e ≤ 1) :
    C₁ * H₂ ^ (1 - ω + e / 4) * (Ck * M ^ (1 + (0 : ℝ))) ≤ 4 * C₁ * Ck * H ^ (1 + e) := by
  have hH0 : 0 < H := by linarith
  have h1 : M ^ (1 + (0 : ℝ)) ≤ H ^ ω := by
    rw [add_zero, Real.rpow_one]
    exact hMω
  have h2 : H₂ ^ (1 - ω + e / 4) ≤ 4 * H ^ (1 - ω + e / 4) :=
    two_mul_rpow_le hH0 hH₂ hH2 (by linarith) (by linarith)
  have h3 : H ^ (1 - ω + e / 4) * H ^ ω ≤ H ^ (1 + e) := by
    apply rpow_mul_le_of_add_le hH
    linarith
  have h4 : H₂ ^ (1 - ω + e / 4) * M ^ (1 + (0 : ℝ)) ≤ 4 * H ^ (1 - ω + e / 4) * H ^ ω :=
    mul_le_mul h2 h1 (Real.rpow_nonneg hM0 _) (by positivity)
  have h5 : (0 : ℝ) ≤ C₁ * Ck := by positivity
  calc C₁ * H₂ ^ (1 - ω + e / 4) * (Ck * M ^ (1 + (0 : ℝ)))
      = C₁ * Ck * (H₂ ^ (1 - ω + e / 4) * M ^ (1 + (0 : ℝ))) := by ring
    _ ≤ C₁ * Ck * (4 * H ^ (1 - ω + e / 4) * H ^ ω) := mul_le_mul_of_nonneg_left h4 h5
    _ = 4 * C₁ * Ck * (H ^ (1 - ω + e / 4) * H ^ ω) := by ring
    _ ≤ 4 * C₁ * Ck * H ^ (1 + e) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- term 6 -/
theorem arith_T6 {A CF C₃ Ck H H₁ H₂ M e : ℝ} (hCF : 0 ≤ CF) (hC₃ : 0 ≤ C₃) (hCk : 0 ≤ Ck)
    (hH : 1 ≤ H) (hH1 : H ≤ H₁) (h12 : H₁ ≤ H₂) (hH2 : H₂ ≤ 2 * H) (hM1 : 1 ≤ M) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hA0 : 0 ≤ A) (hAA : A * A ≤ 16 * CF ^ 2 * H ^ (2 * (e / 8))) :
    ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) * (Ck * M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2)) ≤
      (16 * CF ^ 2 + 2 * C₃) * Ck * H ^ (1 + e) := by
  have hH0 : 0 < H := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hH2ε : (1 : ℝ) ≤ H ^ (2 * (e / 8)) := Real.one_le_rpow hH (by positivity)
  have h1 : M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2) ≤ 1 := by
    have h2 : M ^ (1 + e / 4) ≤ M ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h3 : M ^ (2 : ℝ) = M ^ 2 := by norm_num
    have h4 := sq_mul_exp_le_one (M := M)
    have h5 : 0 ≤ Real.exp (-M ^ 2 / 2) := (Real.exp_pos _).le
    calc M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2) ≤ M ^ (2 : ℝ) * Real.exp (-M ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h2 h5
      _ = M ^ 2 * Real.exp (-M ^ 2 / 2) := by rw [h3]
      _ ≤ 1 := h4
  have h6 : H₂ - H₁ ≤ H := by linarith
  have h7 : 0 ≤ H₂ - H₁ := by linarith
  have hAA0 : 0 ≤ A * A := mul_nonneg hA0 hA0
  have h8 : (H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃ ≤
      (16 * CF ^ 2 + 2 * C₃) * (H * H ^ (2 * (e / 8))) := by
    have h9 : (H₂ - H₁) * (A * A) ≤ H * (16 * CF ^ 2 * H ^ (2 * (e / 8))) :=
      mul_le_mul h6 hAA hAA0 hH0.le
    have h10 : 2 * (H₂ - H₁) * C₃ ≤ 2 * H * C₃ := by
      have := mul_le_mul_of_nonneg_right h6 hC₃
      linarith
    have h11 : 2 * H * C₃ ≤ 2 * C₃ * (H * H ^ (2 * (e / 8))) := by
      have h12 : H ≤ H * H ^ (2 * (e / 8)) := le_mul_of_one_le_right hH0.le hH2ε
      have := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * C₃ by positivity)
      linarith
    linarith
  have h11 : H * H ^ (2 * (e / 8)) ≤ H ^ (1 + e) := by
    have h12 : H ^ (1 : ℝ) * H ^ (2 * (e / 8)) ≤ H ^ (1 + e) := by
      apply rpow_mul_le_of_add_le hH
      linarith
    rwa [Real.rpow_one] at h12
  have h13 : 0 ≤ (H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃ := by positivity
  calc ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) * (Ck * M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2))
      = ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) * Ck *
          (M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2)) := by ring
    _ ≤ ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) * Ck * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ((16 * CF ^ 2 + 2 * C₃) * (H * H ^ (2 * (e / 8)))) * Ck * 1 := by
        gcongr
    _ = (16 * CF ^ 2 + 2 * C₃) * Ck * (H * H ^ (2 * (e / 8))) := by ring
    _ ≤ (16 * CF ^ 2 + 2 * C₃) * Ck * H ^ (1 + e) := mul_le_mul_of_nonneg_left h11 (by positivity)

/-- The sup bound in terms of a power of `H`. -/
theorem arith_A {CF H e : ℝ} (hCF : 0 ≤ CF) (hH : 1 ≤ H) (he : 0 ≤ e) (he1 : e ≤ 1) :
    CF * (1 + 3 * H) ^ (e / 8) ≤ 4 * CF * H ^ (e / 8) := by
  have hH0 : 0 < H := by linarith
  have h1 : (1 + 3 * H) ^ (e / 8) ≤ (4 * H) ^ (e / 8) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h2 : (4 * H) ^ (e / 8) = (4 : ℝ) ^ (e / 8) * H ^ (e / 8) :=
    Real.mul_rpow (by norm_num) hH0.le
  have h3 : (4 : ℝ) ^ (e / 8) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
      (show e / 8 ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have h4 : 0 < H ^ (e / 8) := Real.rpow_pos_of_pos hH0 _
  calc CF * (1 + 3 * H) ^ (e / 8) ≤ CF * ((4 : ℝ) ^ (e / 8) * H ^ (e / 8)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hCF
    _ ≤ CF * (4 * H ^ (e / 8)) := by
        apply mul_le_mul_of_nonneg_left _ hCF
        exact mul_le_mul_of_nonneg_right h3 h4.le
    _ = 4 * CF * H ^ (e / 8) := by ring

/-- The exponential factor is a negative power of `H`. -/
theorem arith_E {H η τ₀ : ℝ} (hH : 1 ≤ H) (hη : 0 ≤ η) (hτ : H ^ (4 / 3 : ℝ) ≤ Real.exp τ₀) :
    Real.exp (-(2 * η + 2 / 5) * τ₀) ≤ H ^ (-(8 / 15) : ℝ) := by
  have hH0 : 0 < H := by linarith
  have h1 : Real.exp (-(2 * η + 2 / 5) * τ₀) = (Real.exp τ₀) ^ (-(2 * η + 2 / 5)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h2 : (Real.exp τ₀) ^ (-(2 * η + 2 / 5)) ≤ (H ^ (4 / 3 : ℝ)) ^ (-(2 * η + 2 / 5)) :=
    (Real.rpow_le_rpow_iff_of_neg (Real.exp_pos _) (Real.rpow_pos_of_pos hH0 _)
      (by linarith)).mpr hτ
  have h3 : (H ^ (4 / 3 : ℝ)) ^ (-(2 * η + 2 / 5)) = H ^ ((4 / 3 : ℝ) * (-(2 * η + 2 / 5))) := by
    rw [← Real.rpow_mul hH0.le]
  have h4 : H ^ ((4 / 3 : ℝ) * (-(2 * η + 2 / 5))) ≤ H ^ (-(8 / 15) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  rw [h1]
  exact h2.trans (h3 ▸ h4)

/-- Final conversion from `H^(1+e)/M` to the target power. -/
theorem arith_fin {Ctot H ω e ε : ℝ} (hC : 0 ≤ Ctot) (hH : 1 ≤ H) (heε : e ≤ ε) :
    6 / (H ^ ω / 100) * (2 * Real.pi * (Ctot * H ^ (1 + e))) ≤
      1200 * Real.pi * Ctot * H ^ (1 - ω + ε) := by
  have hH0 : 0 < H := by linarith
  have h1 : 6 / (H ^ ω / 100) = 600 * H ^ (-ω) := by
    rw [Real.rpow_neg hH0.le]
    have := Real.rpow_pos_of_pos hH0 ω
    field_simp
    norm_num
  have h2 : H ^ (-ω) * H ^ (1 + e) ≤ H ^ (1 - ω + ε) := by
    apply rpow_mul_le_of_add_le hH
    linarith
  rw [h1]
  have h3 : (0 : ℝ) ≤ 1200 * Real.pi * Ctot := by positivity
  calc 600 * H ^ (-ω) * (2 * Real.pi * (Ctot * H ^ (1 + e)))
      = 1200 * Real.pi * Ctot * (H ^ (-ω) * H ^ (1 + e)) := by ring
    _ ≤ 1200 * Real.pi * Ctot * H ^ (1 - ω + ε) := mul_le_mul_of_nonneg_left h2 h3

end

end GouLegendre
