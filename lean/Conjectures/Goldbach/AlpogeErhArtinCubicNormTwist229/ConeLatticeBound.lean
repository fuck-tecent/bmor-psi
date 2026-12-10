import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229

namespace AlpogeCubic229

open scoped BigOperators Classical

noncomputable section

/-! ### Linear embedding `Φ : ℝ^3 → ℝ^3` and log-coordinates for the unit cone -/

/-- The `3 × 3` Vandermonde matrix mapping `ℤ`-coordinates `(c0, c1, c2)` to real embeddings. -/
def MΦ : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, r1, r1 ^ 2], ![1, r2, r2 ^ 2], ![1, r3, r3 ^ 2]]

theorem MΦ_det_ne_zero : MΦ.det ≠ 0 := by
  have hdet : MΦ.det = (r2 - r1) * (r3 - r1) * (r3 - r2) := by
    rw [Matrix.det_fin_three]
    simp only [MΦ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet]
  obtain ⟨_, hr1b, hr2a, hr2b, hr3a, _, _, _, _⟩ := roots_spec
  have h1 : r2 - r1 ≠ 0 := by linarith
  have h2 : r3 - r1 ≠ 0 := by linarith
  have h3 : r3 - r2 ≠ 0 := by linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

theorem MΦ_isUnit_det : IsUnit MΦ.det := isUnit_iff_ne_zero.mpr MΦ_det_ne_zero

def Φ (x : Fin 3 → ℝ) : Fin 3 → ℝ := MΦ.mulVec x
def Φinv (y : Fin 3 → ℝ) : Fin 3 → ℝ := MΦ⁻¹.mulVec y

theorem Φ_Φinv (y : Fin 3 → ℝ) : Φ (Φinv y) = y := by
  dsimp [Φ, Φinv]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MΦ MΦ_isUnit_det, Matrix.one_mulVec]

theorem Φinv_Φ (x : Fin 3 → ℝ) : Φinv (Φ x) = x := by
  dsimp [Φ, Φinv]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MΦ MΦ_isUnit_det, Matrix.one_mulVec]

theorem Φ_smul (c : ℝ) (x : Fin 3 → ℝ) : Φ (fun i => c * x i) = fun i => c * Φ x i := by
  ext i
  simp only [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem Φ_sub (x y : Fin 3 → ℝ) : Φ (fun i => x i - y i) = fun i => Φ x i - Φ y i := by
  ext i
  simp only [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem Φ_apply_zero (x : Fin 3 → ℝ) : Φ x 0 = x 0 + r1 * x 1 + r1 ^ 2 * x 2 := by
  simp only [Φ, MΦ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem Φ_apply_one (x : Fin 3 → ℝ) : Φ x 1 = x 0 + r2 * x 1 + r2 ^ 2 * x 2 := by
  simp only [Φ, MΦ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem Φ_apply_two (x : Fin 3 → ℝ) : Φ x 2 = x 0 + r3 * x 1 + r3 ^ 2 * x 2 := by
  simp only [Φ, MΦ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Operator norm bound for `Φ`: `|Φ(x)_i| ≤ 15 * max_j |x_j|`. -/
theorem abs_Φ_le (x : Fin 3 → ℝ) (B : ℝ) (hB : ∀ j : Fin 3, |x j| ≤ B) (i : Fin 3) :
    |Φ x i| ≤ 15 * B := by
  obtain ⟨hr1a, hr1b, hr2a, hr2b, hr3a, hr3b, _, _, _⟩ := roots_spec
  have hB0 : 0 ≤ B := (abs_nonneg (x 0)).trans (hB 0)
  have hx0 := hB 0
  have hx1 := hB 1
  have hx2 := hB 2
  fin_cases i
  · change |Φ x 0| ≤ 15 * B
    rw [Φ_apply_zero]
    have hr1 : |r1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have h1 : |x 0 + r1 * x 1 + r1 ^ 2 * x 2| ≤ |x 0| + |r1| * |x 1| + |r1| ^ 2 * |x 2| := by
      calc |x 0 + r1 * x 1 + r1 ^ 2 * x 2|
          ≤ |x 0 + r1 * x 1| + |r1 ^ 2 * x 2| := abs_add_le _ _
        _ ≤ |x 0| + |r1 * x 1| + |r1 ^ 2 * x 2| := by linarith [abs_add_le (x 0) (r1 * x 1)]
        _ = |x 0| + |r1| * |x 1| + |r1| ^ 2 * |x 2| := by rw [abs_mul, abs_mul, abs_pow]
    have hsq : |r1| ^ 2 ≤ 9 := by nlinarith [abs_nonneg r1]
    nlinarith [abs_nonneg (x 1), abs_nonneg (x 2)]
  · change |Φ x 1| ≤ 15 * B
    rw [Φ_apply_one]
    have hr2 : |r2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1 : |x 0 + r2 * x 1 + r2 ^ 2 * x 2| ≤ |x 0| + |r2| * |x 1| + |r2| ^ 2 * |x 2| := by
      calc |x 0 + r2 * x 1 + r2 ^ 2 * x 2|
          ≤ |x 0 + r2 * x 1| + |r2 ^ 2 * x 2| := abs_add_le _ _
        _ ≤ |x 0| + |r2 * x 1| + |r2 ^ 2 * x 2| := by linarith [abs_add_le (x 0) (r2 * x 1)]
        _ = |x 0| + |r2| * |x 1| + |r2| ^ 2 * |x 2| := by rw [abs_mul, abs_mul, abs_pow]
    have hsq : |r2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg r2]
    nlinarith [abs_nonneg (x 1), abs_nonneg (x 2)]
  · change |Φ x 2| ≤ 15 * B
    rw [Φ_apply_two]
    have hr3 : |r3| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have h1 : |x 0 + r3 * x 1 + r3 ^ 2 * x 2| ≤ |x 0| + |r3| * |x 1| + |r3| ^ 2 * |x 2| := by
      calc |x 0 + r3 * x 1 + r3 ^ 2 * x 2|
          ≤ |x 0 + r3 * x 1| + |r3 ^ 2 * x 2| := abs_add_le _ _
        _ ≤ |x 0| + |r3 * x 1| + |r3 ^ 2 * x 2| := by linarith [abs_add_le (x 0) (r3 * x 1)]
        _ = |x 0| + |r3| * |x 1| + |r3| ^ 2 * |x 2| := by rw [abs_mul, abs_mul, abs_pow]
    have hsq : |r3| ^ 2 ≤ 4 := by nlinarith [abs_nonneg r3]
    nlinarith [abs_nonneg (x 1), abs_nonneg (x 2)]

def Cinv : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |MΦ⁻¹ i j|

theorem Cinv_pos : 0 < Cinv := by
  have h0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |MΦ⁻¹ i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold Cinv; linarith

theorem abs_Φinv_le (y : Fin 3 → ℝ) (B : ℝ) (hB : ∀ j : Fin 3, |y j| ≤ B) (i : Fin 3) :
    |Φinv y i| ≤ Cinv * B := by
  have hB0 : 0 ≤ B := (abs_nonneg (y 0)).trans (hB 0)
  have h1 : |Φinv y i| ≤ ∑ j : Fin 3, |MΦ⁻¹ i j| * |y j| := by
    dsimp [Φinv, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 3, MΦ⁻¹ i j * y j|
        ≤ ∑ j : Fin 3, |MΦ⁻¹ i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |MΦ⁻¹ i j| * |y j| := by simp [abs_mul]
  have h2 : ∑ j : Fin 3, |MΦ⁻¹ i j| * |y j| ≤ (∑ j : Fin 3, |MΦ⁻¹ i j|) * B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  have h3 : ∑ j : Fin 3, |MΦ⁻¹ i j| ≤ Cinv := by
    unfold Cinv
    have hi : ∑ j : Fin 3, |MΦ⁻¹ i j| ≤ ∑ k : Fin 3, ∑ j : Fin 3, |MΦ⁻¹ k j| :=
      Finset.single_le_sum (f := fun k => ∑ j : Fin 3, |MΦ⁻¹ k j|)
        (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hB0))

/-! ### Log-coordinates and fundamental cone for the totally positive unit subgroup `⟨u1^2, u2^2⟩` -/

def logVec (y : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun i => Real.log |y i.castSucc| - (1 / 3 : ℝ) * Real.log (|y 0| * |y 1| * |y 2|)

/-- `2 × 2` regulator matrix of `(u1^2, u2^2)` in log-space. -/
def Mlog : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2 * Real.log |r1|, 2 * Real.log |r1 + 2|],
    ![2 * Real.log |r2|, 2 * Real.log |r2 + 2|]]

theorem Mlog_det_ne_zero : Mlog.det ≠ 0 := by
  have hdet : Mlog.det = 4 * (Real.log |r1| * Real.log |r2 + 2| - Real.log |r2| * Real.log |r1 + 2|) := by
    rw [Matrix.det_fin_two]
    simp only [Mlog, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) log_units_det_ne_zero

theorem Mlog_isUnit_det : IsUnit Mlog.det := isUnit_iff_ne_zero.mpr Mlog_det_ne_zero

def logCoords (y : Fin 3 → ℝ) : Fin 2 → ℝ := Mlog⁻¹.mulVec (logVec y)

/-- Explicit linear form `logCoords y m = ∑_i α_{m,i} log |y i|` with `∑_i α_{m,i} = 0`. -/
def logCoeff (m : Fin 2) (i : Fin 3) : ℝ :=
  match i with
  | 0 => Mlog⁻¹ m 0 - (1 / 3 : ℝ) * (Mlog⁻¹ m 0 + Mlog⁻¹ m 1)
  | 1 => Mlog⁻¹ m 1 - (1 / 3 : ℝ) * (Mlog⁻¹ m 0 + Mlog⁻¹ m 1)
  | 2 => -(1 / 3 : ℝ) * (Mlog⁻¹ m 0 + Mlog⁻¹ m 1)

theorem logCoords_eq_linear (y : Fin 3 → ℝ) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) (hy2 : y 2 ≠ 0)
    (m : Fin 2) :
    logCoords y m =
      logCoeff m 0 * Real.log |y 0| + logCoeff m 1 * Real.log |y 1| + logCoeff m 2 * Real.log |y 2| := by
  have hlog_prod : Real.log (|y 0| * |y 1| * |y 2|) =
      Real.log |y 0| + Real.log |y 1| + Real.log |y 2| := by
    rw [Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr hy1)) (abs_ne_zero.mpr hy2),
      Real.log_mul (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr hy1)]
  dsimp [logCoords, Matrix.mulVec, dotProduct, logVec, logCoeff]
  rw [Fin.sum_univ_two, hlog_prod]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  ring

theorem logCoeff_sum_zero (m : Fin 2) : logCoeff m 0 + logCoeff m 1 + logCoeff m 2 = 0 := by
  dsimp [logCoeff]; ring

theorem logCoeff_ne_zero (m : Fin 2) :
    logCoeff m 0 ≠ 0 ∨ logCoeff m 1 ≠ 0 ∨ logCoeff m 2 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  dsimp [logCoeff] at h0 h1 h2
  have hm0 : Mlog⁻¹ m 0 = 0 := by linarith
  have hm1 : Mlog⁻¹ m 1 = 0 := by linarith
  have hdet0 : Mlog⁻¹.det = 0 := by
    rw [Matrix.det_fin_two]
    fin_cases m
    · change Mlog⁻¹ 0 0 = 0 at hm0
      change Mlog⁻¹ 0 1 = 0 at hm1
      rw [hm0, hm1]; ring
    · change Mlog⁻¹ 1 0 = 0 at hm0
      change Mlog⁻¹ 1 1 = 0 at hm1
      rw [hm0, hm1]; ring
  have h1 : (Mlog⁻¹ * Mlog).det = 1 := by
    rw [Matrix.nonsing_inv_mul Mlog Mlog_isUnit_det, Matrix.det_one]
  rw [Matrix.det_mul, hdet0, zero_mul] at h1
  norm_num at h1

theorem logCoords_smul (c : ℝ) (hc : 0 < c) (y : Fin 3 → ℝ)
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) (hy2 : y 2 ≠ 0) :
    logCoords (fun i => c * y i) = logCoords y := by
  ext m
  rw [logCoords_eq_linear _ (mul_ne_zero hc.ne' hy0) (mul_ne_zero hc.ne' hy1) (mul_ne_zero hc.ne' hy2),
    logCoords_eq_linear _ hy0 hy1 hy2]
  have habs : ∀ i : Fin 3, Real.log |c * y i| = Real.log c + Real.log |y i| := fun i => by
    rw [abs_mul, abs_of_pos hc, Real.log_mul hc.ne' (abs_ne_zero.mpr (by fin_cases i <;> assumption))]
  rw [habs 0, habs 1, habs 2]
  linear_combination Real.log c * logCoeff_sum_zero m

/-- Fundamental cone in `y`-space: positive product `y0 * y1 * y2 > 0` and `logCoords y ∈ [0, 1)^2`. -/
def inConeY (y : Fin 3 → ℝ) : Prop :=
  0 < y 0 * y 1 * y 2 ∧
  0 ≤ logCoords y 0 ∧ logCoords y 0 < 1 ∧
  0 ≤ logCoords y 1 ∧ logCoords y 1 < 1

/-- Fundamental cone in `x`-space with norm bound `≤ R^3`. -/
def inConeR (R : ℝ) (x : Fin 3 → ℝ) : Prop :=
  inConeY (Φ x) ∧ Φ x 0 * Φ x 1 * Φ x 2 ≤ R ^ 3

theorem inConeY_ne_zero {y : Fin 3 → ℝ} (hy : inConeY y) :
    y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 := by
  have hpos := hy.1
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> rw [h0] at hpos <;> simp at hpos

theorem inConeR_scale {R : ℝ} (hR : 0 < R) (x : Fin 3 → ℝ) :
    inConeR R x ↔ inConeR 1 (fun i => R⁻¹ * x i) := by
  constructor
  · intro ⟨hcone, hnorm⟩
    obtain ⟨hy0, hy1, hy2⟩ := inConeY_ne_zero hcone
    have hΦ : Φ (fun i => R⁻¹ * x i) = fun i => R⁻¹ * Φ x i := Φ_smul R⁻¹ x
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hΦ]
      have : (R⁻¹ * Φ x 0) * (R⁻¹ * Φ x 1) * (R⁻¹ * Φ x 2) = (R⁻¹) ^ 3 * (Φ x 0 * Φ x 1 * Φ x 2) := by ring
      rw [this]
      exact mul_pos (pow_pos (inv_pos.mpr hR) 3) hcone.1
    · rw [hΦ, logCoords_smul R⁻¹ (inv_pos.mpr hR) (Φ x) hy0 hy1 hy2]; exact hcone.2.1
    · rw [hΦ, logCoords_smul R⁻¹ (inv_pos.mpr hR) (Φ x) hy0 hy1 hy2]; exact hcone.2.2.1
    · rw [hΦ, logCoords_smul R⁻¹ (inv_pos.mpr hR) (Φ x) hy0 hy1 hy2]; exact hcone.2.2.2.1
    · rw [hΦ, logCoords_smul R⁻¹ (inv_pos.mpr hR) (Φ x) hy0 hy1 hy2]; exact hcone.2.2.2.2
    · rw [hΦ, one_pow]
      have : (R⁻¹ * Φ x 0) * (R⁻¹ * Φ x 1) * (R⁻¹ * Φ x 2) = (R ^ 3)⁻¹ * (Φ x 0 * Φ x 1 * Φ x 2) := by
        rw [← inv_pow]; ring
      rw [this]
      calc (R ^ 3)⁻¹ * (Φ x 0 * Φ x 1 * Φ x 2) ≤ (R ^ 3)⁻¹ * R ^ 3 :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (pow_nonneg hR.le 3))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hR.ne')
  · intro ⟨hcone, hnorm⟩
    obtain ⟨hy0, hy1, hy2⟩ := inConeY_ne_zero hcone
    have hΦ : Φ x = fun i => R * Φ (fun j => R⁻¹ * x j) i := by
      rw [Φ_smul]
      ext i
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hΦ]
      have : (R * Φ (fun j => R⁻¹ * x j) 0) * (R * Φ (fun j => R⁻¹ * x j) 1) *
          (R * Φ (fun j => R⁻¹ * x j) 2) = R ^ 3 * (Φ (fun j => R⁻¹ * x j) 0 *
          Φ (fun j => R⁻¹ * x j) 1 * Φ (fun j => R⁻¹ * x j) 2) := by ring
      dsimp only
      rw [this]
      exact mul_pos (pow_pos hR 3) hcone.1
    · rw [hΦ, logCoords_smul R hR _ hy0 hy1 hy2]; exact hcone.2.1
    · rw [hΦ, logCoords_smul R hR _ hy0 hy1 hy2]; exact hcone.2.2.1
    · rw [hΦ, logCoords_smul R hR _ hy0 hy1 hy2]; exact hcone.2.2.2.1
    · rw [hΦ, logCoords_smul R hR _ hy0 hy1 hy2]; exact hcone.2.2.2.2
    · rw [hΦ]
      have : (R * Φ (fun j => R⁻¹ * x j) 0) * (R * Φ (fun j => R⁻¹ * x j) 1) *
          (R * Φ (fun j => R⁻¹ * x j) 2) = R ^ 3 * (Φ (fun j => R⁻¹ * x j) 0 *
          Φ (fun j => R⁻¹ * x j) 1 * Φ (fun j => R⁻¹ * x j) 2) := by ring
      dsimp only
      rw [this]
      rw [one_pow] at hnorm
      calc R ^ 3 * (Φ (fun j => R⁻¹ * x j) 0 * Φ (fun j => R⁻¹ * x j) 1 * Φ (fun j => R⁻¹ * x j) 2)
          ≤ R ^ 3 * 1 := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hR.le 3)
        _ = R ^ 3 := mul_one _

/-- Uniform log-bound `Bcone` on `inConeY`: all three `|y_i|` are comparable up to `exp (2 * Bcone)`. -/
def Bcone : ℝ := 1 + 2 * (∑ i : Fin 2, ∑ j : Fin 2, |Mlog i j|)

theorem Bcone_pos : 0 < Bcone := by
  have h0 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, |Mlog i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold Bcone; linarith

theorem inConeY_coord_bounds {y : Fin 3 → ℝ} (hy : inConeY y) :
    ∀ i : Fin 3,
      Real.exp (-Bcone) * (y 0 * y 1 * y 2) ^ (1 / 3 : ℝ) ≤ |y i| ∧
      |y i| ≤ Real.exp Bcone * (y 0 * y 1 * y 2) ^ (1 / 3 : ℝ) := by
  obtain ⟨hprod_pos, ht0a, ht0b, ht1a, ht1b⟩ := hy
  obtain ⟨hy0, hy1, hy2⟩ := inConeY_ne_zero ⟨hprod_pos, ht0a, ht0b, ht1a, ht1b⟩
  have hlv : logVec y = Mlog.mulVec (logCoords y) := by
    dsimp [logCoords]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mlog Mlog_isUnit_det, Matrix.one_mulVec]
  have hlv_bnd : ∀ k : Fin 2, |logVec y k| ≤ ∑ i : Fin 2, ∑ j : Fin 2, |Mlog i j| := fun k => by
    rw [hlv]
    dsimp [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 2, Mlog k j * logCoords y j|
        ≤ ∑ j : Fin 2, |Mlog k j * logCoords y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 2, |Mlog k j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hlj : |logCoords y j| ≤ 1 := by
            fin_cases j
            · change |logCoords y 0| ≤ 1; rw [abs_le]; constructor <;> linarith
            · change |logCoords y 1| ≤ 1; rw [abs_le]; constructor <;> linarith
          calc |Mlog k j| * |logCoords y j| ≤ |Mlog k j| * 1 :=
                mul_le_mul_of_nonneg_left hlj (abs_nonneg _)
            _ = |Mlog k j| := mul_one _
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |Mlog i j| :=
          Finset.single_le_sum (f := fun i => ∑ j : Fin 2, |Mlog i j|)
            (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have habs_prod : |y 0| * |y 1| * |y 2| = y 0 * y 1 * y 2 := by
    rw [← abs_mul, ← abs_mul, abs_of_pos hprod_pos]
  have hlog_sum : Real.log |y 0| + Real.log |y 1| + Real.log |y 2| =
      Real.log (y 0 * y 1 * y 2) := by
    rw [← habs_prod, Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr hy1))
      (abs_ne_zero.mpr hy2), Real.log_mul (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr hy1)]
  have hdiff_bnd : ∀ i : Fin 3, |Real.log |y i| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)| ≤ Bcone := by
    intro i
    have h0 := hlv_bnd 0
    have h1 := hlv_bnd 1
    dsimp [logVec] at h0 h1
    simp only [habs_prod] at h0 h1
    fin_cases i
    · change |Real.log |y 0| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)| ≤ Bcone
      unfold Bcone; linarith [abs_nonneg (Real.log |y 0| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2))]
    · change |Real.log |y 1| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)| ≤ Bcone
      unfold Bcone; linarith [abs_nonneg (Real.log |y 1| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2))]
    · change |Real.log |y 2| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)| ≤ Bcone
      have h2eq : Real.log |y 2| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2) =
          -((Real.log |y 0| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)) +
            (Real.log |y 1| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2))) := by linarith
      rw [h2eq, abs_neg]
      have htri := abs_add_le (Real.log |y 0| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2))
        (Real.log |y 1| - (1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2))
      unfold Bcone; linarith
  intro i
  have hdi := abs_le.mp (hdiff_bnd i)
  have hrpow : (y 0 * y 1 * y 2) ^ (1 / 3 : ℝ) = Real.exp ((1 / 3 : ℝ) * Real.log (y 0 * y 1 * y 2)) := by
    rw [Real.rpow_def_of_pos hprod_pos, mul_comm]
  have hyi_pos : 0 < |y i| := abs_pos.mpr (by fin_cases i <;> assumption)
  rw [hrpow, ← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hyi_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hyi_pos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem inConeY_ratio_le {y : Fin 3 → ℝ} (hy : inConeY y) (i j : Fin 3) :
    |y i| ≤ Real.exp (2 * Bcone) * |y j| := by
  have hi := (inConeY_coord_bounds hy i).2
  have hj := (inConeY_coord_bounds hy j).1
  have h1 : Real.exp Bcone = Real.exp (2 * Bcone) * Real.exp (-Bcone) := by
    rw [← Real.exp_add]; ring_nf
  calc |y i| ≤ Real.exp Bcone * (y 0 * y 1 * y 2) ^ (1 / 3 : ℝ) := hi
    _ = Real.exp (2 * Bcone) * (Real.exp (-Bcone) * (y 0 * y 1 * y 2) ^ (1 / 3 : ℝ)) := by
        rw [h1, mul_assoc]
    _ ≤ Real.exp (2 * Bcone) * |y j| :=
        mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le

theorem inConeR_y_le {R : ℝ} (hR : 0 < R) {x : Fin 3 → ℝ} (hx : inConeR R x) (i : Fin 3) :
    |Φ x i| ≤ Real.exp Bcone * R := by
  have hi := (inConeY_coord_bounds hx.1 i).2
  have hpow : (Φ x 0 * Φ x 1 * Φ x 2) ^ (1 / 3 : ℝ) ≤ R := by
    calc (Φ x 0 * Φ x 1 * Φ x 2) ^ (1 / 3 : ℝ)
        ≤ (R ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hx.1.1.le hx.2 (by norm_num)
      _ = R := by
          rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le]
          norm_num
  exact hi.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)

def Rbox : ℝ := Cinv * Real.exp Bcone

theorem Rbox_pos : 0 < Rbox := mul_pos Cinv_pos (Real.exp_pos _)

theorem inConeR_x_le {R : ℝ} (hR : 0 < R) {x : Fin 3 → ℝ} (hx : inConeR R x) (i : Fin 3) :
    |x i| ≤ Rbox * R := by
  have hx' : x = Φinv (Φ x) := (Φinv_Φ x).symm
  rw [hx']
  have h1 := abs_Φinv_le (Φ x) (Real.exp Bcone * R) (fun j => inConeR_y_le hR hx j) i
  simpa [Rbox, mul_assoc] using h1

/-! ### Elementary 3D boundary cube bound `B(R) ≤ C_B * (R^2 + 1)` -/

/-- A unit cube `k + [0, 1)^3` straddles `inConeR R` if it contains a point inside and a point outside. -/
def isStraddling (R : ℝ) (k : Fin 3 → ℤ) : Prop :=
  (∃ x : Fin 3 → ℝ, (∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1) ∧ inConeR R x) ∧
  (∃ x' : Fin 3 → ℝ, (∀ i, (k i : ℝ) ≤ x' i ∧ x' i < (k i : ℝ) + 1) ∧ ¬ inConeR R x')

/-- Explicit finite box `[-N, N]^3` containing every straddling cube `k`. -/
def intBox (N : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem mem_intBox_iff (N : ℕ) (k : Fin 3 → ℤ) :
    k ∈ intBox N ↔ ∀ i : Fin 3, -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
  simp [intBox, Fintype.mem_piFinset, Finset.mem_Icc]

theorem isStraddling_mem_intBox {R : ℝ} (hR : 0 < R) {k : Fin 3 → ℤ} (hk : isStraddling R k) :
    k ∈ intBox (Nat.ceil (Rbox * R) + 2) := by
  obtain ⟨⟨x, hkx, hxin⟩, _⟩ := hk
  rw [mem_intBox_iff]
  intro i
  have hxi := abs_le.mp (inConeR_x_le hR hxin i)
  have hceil : Rbox * R ≤ (Nat.ceil (Rbox * R) : ℝ) := Nat.le_ceil _
  have h1 : (k i : ℝ) ≤ (Nat.ceil (Rbox * R) : ℝ) + 2 := by linarith [(hkx i).1]
  have h2 : -((Nat.ceil (Rbox * R) : ℝ) + 2) ≤ (k i : ℝ) := by linarith [(hkx i).2]
  constructor
  · exact_mod_cast (show -(((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) ≤ (k i : ℝ) by push_cast; linarith)
  · exact_mod_cast (show (k i : ℝ) ≤ (((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)

/-- Helper: counting integers in an interval `[a, a + L]` is at most `L + 2`. -/
theorem card_int_in_interval (S : Finset ℤ) (a : ℝ) (L : ℕ)
    (hS : ∀ z ∈ S, a ≤ (z : ℝ) ∧ (z : ℝ) ≤ a + (L : ℝ)) : S.card ≤ L + 2 := by
  have hsub : S ⊆ Finset.Icc ⌊a⌋ (⌊a⌋ + (L : ℤ) + 1) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hS z hz
    rw [Finset.mem_Icc]
    have hf1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    have hf2 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
    constructor
    · exact_mod_cast (show (⌊a⌋ : ℝ) ≤ (z : ℝ) by linarith)
    · have : (z : ℝ) < ((⌊a⌋ + (L : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hlt : z < ⌊a⌋ + (L : ℤ) + 1 := by exact_mod_cast this
      omega
  calc S.card ≤ (Finset.Icc ⌊a⌋ (⌊a⌋ + (L : ℤ) + 1)).card := Finset.card_le_card hsub
    _ = L + 2 := by
        rw [Int.card_Icc]
        omega

/-- Helper: counting pairs/triples in `intBox M` where coordinate `i0` lies in an interval of length `≤ L`
depending on the other two coordinates has cardinality `≤ (L + 2) * (2 M + 1)^2`. -/
theorem card_slice_bound (M L : ℕ) (i0 : Fin 3) (S : Finset (Fin 3 → ℤ))
    (hsub : S ⊆ intBox M)
    (hslice : ∀ j1 j2 : ℤ,
      ∃ a : ℝ, ∀ j ∈ S,
        j ((i0 + 1) : Fin 3) = j1 → j ((i0 + 2) : Fin 3) = j2 →
        a ≤ (j i0 : ℝ) ∧ (j i0 : ℝ) ≤ a + (L : ℝ)) :
    S.card ≤ (L + 2) * (2 * M + 1) ^ 2 := by
  classical
  let proj : (Fin 3 → ℤ) → ℤ × ℤ := fun j => (j (i0 + 1), j (i0 + 2))
  let B2 : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hmaps : ∀ j ∈ S, proj j ∈ B2 := fun j hj => by
    have hM := (mem_intBox_iff M j).mp (hsub hj)
    simp only [B2, proj, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hM (i0 + 1), hM (i0 + 2)⟩
  have hfiber : ∀ p ∈ B2, (S.filter (fun j => proj j = p)).card ≤ L + 2 := fun ⟨j1, j2⟩ _ => by
    obtain ⟨a, ha⟩ := hslice j1 j2
    let T : Finset ℤ := (S.filter (fun j => proj j = (j1, j2))).image (fun j => j i0)
    have hinj : Set.InjOn (fun j : Fin 3 → ℤ => j i0) (S.filter (fun j => proj j = (j1, j2))) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, proj, Prod.mk.injEq] at hx hy
      ext k
      fin_cases i0 <;> fin_cases k <;> simp_all
    rw [← Finset.card_image_of_injOn hinj]
    refine card_int_in_interval T a L ?_
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_filter, proj, Prod.mk.injEq] at hj
    exact ha j hj.1 hj.2.1 hj.2.2
  calc S.card = ∑ p ∈ B2, (S.filter (fun j => proj j = p)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _p ∈ B2, (L + 2) := Finset.sum_le_sum hfiber
    _ = B2.card * (L + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (L + 2) * (2 * M + 1) ^ 2 := by
        rw [Finset.card_product, Int.card_Icc, mul_comm, sq]
        have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
        rw [this]

/-- Elementary log Lipschitz bound: if `u > 0`, `v > 0`, `|v - u| ≤ δ`, and `2 δ ≤ u`,
then `|log v - log u| ≤ 2 δ / u`. -/
theorem abs_log_sub_le {u v δ : ℝ} (hu : 0 < u) (hδ0 : 0 ≤ δ) (huv : |v - u| ≤ δ) (h2 : 2 * δ ≤ u) :
    |Real.log v - Real.log u| ≤ 2 * δ / u := by
  have hv_pos : 0 < v := by linarith [(abs_le.mp huv).1]
  have h1 : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv_pos.ne' hu.ne').symm
  rw [h1, abs_le]
  constructor
  · have hvu : u / v ≤ 1 + 2 * δ / u := by
      have hv_ge : u / 2 ≤ v := by linarith [(abs_le.mp huv).1]
      have hsub : u - v ≤ δ := by linarith [(abs_le.mp huv).1]
      rw [div_le_iff₀ hv_pos]
      have hmul : (2 * δ / u) * v ≥ δ := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hu]
        nlinarith
      linarith
    have hlog_inv : Real.log (u / v) ≤ 2 * δ / u := by
      calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv_pos)
        _ ≤ 2 * δ / u := by linarith
    have hneg : Real.log (u / v) = -Real.log (v / u) := by
      rw [Real.log_div hu.ne' hv_pos.ne', Real.log_div hv_pos.ne' hu.ne']; ring
    linarith
  · calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu)
      _ = (v - u) / u := by field_simp
      _ ≤ δ / u := div_le_div_of_nonneg_right (abs_le.mp huv).2 hu.le
      _ ≤ 2 * δ / u := div_le_div_of_nonneg_right (by linarith) hu.le

/-- Elementary exp Lipschitz bound: if `|a - b| ≤ δ` with `δ ≤ D`, then `|exp a - exp b| ≤ exp D * exp b * δ`. -/
theorem abs_exp_sub_le {a b δ D : ℝ} (hδ0 : 0 ≤ δ) (hab : |a - b| ≤ δ) (hδD : δ ≤ D) :
    |Real.exp a - Real.exp b| ≤ Real.exp D * Real.exp b * δ := by
  have hfact : Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos b)]
  have hexp : |Real.exp (a - b) - 1| ≤ Real.exp D * δ := by
    have hD0 : 0 ≤ D := hδ0.trans hδD
    rw [abs_le]
    constructor
    · have h1 : Real.exp (-(a - b)) ≥ 1 - (a - b) := by
        have := Real.add_one_le_exp (-(a - b)); linarith
      have h2 : 1 - Real.exp (a - b) ≤ -(a - b) := by
        have := Real.add_one_le_exp (a - b); linarith
      have h3 : -(a - b) ≤ δ := by linarith [(abs_le.mp hab).1]
      have h4 : 1 ≤ Real.exp D := Real.one_le_exp hD0
      nlinarith
    · have hab' : a - b ≤ δ := (abs_le.mp hab).2
      -- For t ≤ D, exp t - 1 ≤ exp D * t (when t ≥ 0); for t < 0, exp t - 1 < 0 ≤ exp D * δ!
      by_cases ht : a - b ≤ 0
      · have h1 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr ht
        nlinarith [Real.exp_pos D]
      · push Not at ht
        have h1 : Real.exp (-(a - b)) ≥ 1 - (a - b) := by
          have := Real.add_one_le_exp (-(a - b)); linarith
        have h2 : Real.exp (a - b) - 1 = Real.exp (a - b) * (1 - Real.exp (-(a - b))) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h3 : 1 - Real.exp (-(a - b)) ≤ a - b := by linarith
        have h4 : Real.exp (a - b) ≤ Real.exp D := Real.exp_le_exp.mpr (hab'.trans hδD)
        rw [h2]
        calc Real.exp (a - b) * (1 - Real.exp (-(a - b)))
            ≤ Real.exp (a - b) * (a - b) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ ≤ Real.exp D * δ := mul_le_mul h4 hab' ht.le (Real.exp_pos D).le
  calc Real.exp b * |Real.exp (a - b) - 1|
      ≤ Real.exp b * (Real.exp D * δ) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos b).le
    _ = Real.exp D * Real.exp b * δ := by ring

/-- Number of unit cubes straddling `inConeR R`. -/
def straddlingCount (R : ℝ) : ℕ :=
  ((intBox (Nat.ceil (Rbox * R) + 2)).filter (isStraddling R)).card

set_option maxHeartbeats 800000 in
/-- **Main 3D boundary lattice bound**: the number of unit cubes `k + [0, 1)^3` straddling
`inConeR R` is `O(R^2 + 1)`. -/
theorem exists_straddling_bound :
    ∃ CB : ℝ, 0 < CB ∧ ∀ R : ℝ, 0 < R →
      (straddlingCount R : ℝ) ≤ CB * (R ^ 2 + 1) := by
  -- Map each straddling k to j = (⌊Φ(x)_0⌋, ⌊Φ(x)_1⌋, ⌊Φ(x)_2⌋) for a witness x ∈ Q_k ∩ inConeR R.
  -- Each j has at most Mfib preimages k, and j falls into one of 6 O(R^2+1) slices!
  let Mfib : ℕ := (2 * (Nat.ceil (Cinv * 17) + 2) + 1) ^ 3
  -- Constants for the 4 log-cone faces and hyperboloid face:
  let αSum : Fin 2 → ℝ := fun m => |logCoeff m 0| + |logCoeff m 1| + |logCoeff m 2|
  -- Pick a nonzero index i0(m) for each m ∈ Fin 2:
  have hex_i0 : ∀ m : Fin 2, ∃ i0 : Fin 3, logCoeff m i0 ≠ 0 := fun m => by
    rcases logCoeff_ne_zero m with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  choose i0 hi0 using hex_i0
  let αMin : ℝ := min |logCoeff 0 (i0 0)| |logCoeff 1 (i0 1)|
  have hαMin_pos : 0 < αMin := lt_min (abs_pos.mpr (hi0 0)) (abs_pos.mpr (hi0 1))
  let αMax : ℝ := max (αSum 0) (αSum 1) + 1
  have hαMax_pos : 0 < αMax := by
    have : 0 ≤ max (αSum 0) (αSum 1) := le_max_of_le_left (by dsimp [αSum]; positivity)
    dsimp [αMax]; linarith
  -- Threshold U0 = 100 ensures |y_i| > 100 => |y'_i - y_i| ≤ 15 ≤ |y_i|/6 and |j_i| ≥ 99!
  let E2B : ℝ := Real.exp (2 * Bcone)
  have hE2B_pos : 0 < E2B := Real.exp_pos _
  -- Hyperboloid slice width Lhyp:
  let Lhyp : ℕ := Nat.ceil (400 * E2B + 100) + 10
  -- Cone-face slice width Lface:
  let Dface : ℝ := 50 * αMax / αMin + 1
  let Wface : ℝ := Real.exp Dface * E2B * (50 * αMax / αMin) + 5
  let Lface : ℕ := Nat.ceil (2 * Wface) + 10
  -- Coordinate-plane strip width Lstrip:
  let Lstrip : ℕ := 210
  let Cslice : ℝ := (3 * (Lstrip + 2) + (Lhyp + 2) + 8 * (Lface + 2) : ℝ)
  let CB : ℝ := (Mfib : ℝ) * Cslice * (16 * (Real.exp Bcone) ^ 2 + 100) + 1
  refine ⟨CB, by positivity, ?_⟩
  intro R hR
  let S := (intBox (Nat.ceil (Rbox * R) + 2)).filter (isStraddling R)
  let M : ℕ := Nat.ceil (Real.exp Bcone * R) + 2
  -- Choose witness x(k) ∈ Q_k ∩ inConeR R and x'(k) ∈ Q_k \ inConeR R for each k ∈ S
  have hwit : ∀ k : Fin 3 → ℤ, isStraddling R k →
      ∃ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (∀ i, (k i : ℝ) ≤ p.1 i ∧ p.1 i < (k i : ℝ) + 1) ∧ inConeR R p.1 ∧
        (∀ i, (k i : ℝ) ≤ p.2 i ∧ p.2 i < (k i : ℝ) + 1) ∧ ¬ inConeR R p.2 := fun k hk => by
    obtain ⟨⟨x, h1, h2⟩, ⟨x', h3, h4⟩⟩ := hk
    exact ⟨(x, x'), h1, h2, h3, h4⟩
  let g : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun k =>
    if hk : isStraddling R k then fun i => ⌊Φ (hwit k hk).choose.1 i⌋ else 0
  -- 1. Every k ∈ S maps into intBox M
  have hg_mem : ∀ k ∈ S, g k ∈ intBox M := fun k hk => by
    have hstr : isStraddling R k := (Finset.mem_filter.mp hk).2
    have hxin : inConeR R (hwit k hstr).choose.1 := (hwit k hstr).choose_spec.2.1
    rw [mem_intBox_iff]
    intro i
    simp only [g, hstr, ↓reduceDIte]
    have hyi := abs_le.mp (inConeR_y_le hR hxin i)
    have hfl1 : (⌊Φ (hwit k hstr).choose.1 i⌋ : ℝ) ≤ Φ (hwit k hstr).choose.1 i := Int.floor_le _
    have hfl2 : Φ (hwit k hstr).choose.1 i < (⌊Φ (hwit k hstr).choose.1 i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hceil : Real.exp Bcone * R ≤ (Nat.ceil (Real.exp Bcone * R) : ℝ) := Nat.le_ceil _
    constructor
    · exact_mod_cast (show -((M : ℤ) : ℝ) ≤ (⌊Φ (hwit k hstr).choose.1 i⌋ : ℝ) by
        dsimp [M]; push_cast; linarith)
    · exact_mod_cast (show (⌊Φ (hwit k hstr).choose.1 i⌋ : ℝ) ≤ ((M : ℤ) : ℝ) by
        dsimp [M]; push_cast; linarith)
  -- 2. Every fiber of g over S has size ≤ Mfib
  have hfiber : ∀ j : Fin 3 → ℤ, (S.filter (fun k => g k = j)).card ≤ Mfib := fun j => by
    let Nf := Nat.ceil (Cinv * 17) + 2
    let ctr : Fin 3 → ℤ := fun i => ⌊Φinv (fun t => (j t : ℝ)) i⌋
    have hsub : S.filter (fun k => g k = j) ⊆
        Fintype.piFinset (fun i : Fin 3 => Finset.Icc (ctr i - Nf) (ctr i + Nf)) := by
      intro k hk
      obtain ⟨hkS, hgk⟩ := Finset.mem_filter.mp hk
      have hstr : isStraddling R k := (Finset.mem_filter.mp hkS).2
      have hkx := (hwit k hstr).choose_spec.1
      have hdiff_Φ : ∀ t : Fin 3, |Φ (fun i => (k i : ℝ)) t - (j t : ℝ)| ≤ 17 := fun t => by
        have h1 : |Φ (fun i => (k i : ℝ)) t - Φ (hwit k hstr).choose.1 t| ≤ 15 := by
          have hsubΦ : Φ (fun i => (k i : ℝ)) t - Φ (hwit k hstr).choose.1 t =
              Φ (fun i => (k i : ℝ) - (hwit k hstr).choose.1 i) t := by rw [Φ_sub]
          rw [hsubΦ]
          have := abs_Φ_le (fun i => (k i : ℝ) - (hwit k hstr).choose.1 i) 1 (fun i => by
            rw [abs_le]; constructor <;> linarith [(hkx i).1, (hkx i).2]) t
          linarith
        have h2 : |Φ (hwit k hstr).choose.1 t - (j t : ℝ)| ≤ 1 := by
          have hj_eq : j t = ⌊Φ (hwit k hstr).choose.1 t⌋ := by
            have := congrFun hgk t
            simpa [g, hstr] using this.symm
          rw [hj_eq, abs_le]
          constructor <;> linarith [Int.floor_le (Φ (hwit k hstr).choose.1 t),
            Int.lt_floor_add_one (Φ (hwit k hstr).choose.1 t)]
        calc |Φ (fun i => (k i : ℝ)) t - (j t : ℝ)|
            = |(Φ (fun i => (k i : ℝ)) t - Φ (hwit k hstr).choose.1 t) +
                (Φ (hwit k hstr).choose.1 t - (j t : ℝ))| := by ring_nf
          _ ≤ |Φ (fun i => (k i : ℝ)) t - Φ (hwit k hstr).choose.1 t| +
                |Φ (hwit k hstr).choose.1 t - (j t : ℝ)| := abs_add_le _ _
          _ ≤ 15 + 1 := by linarith
          _ ≤ 17 := by norm_num
      have hdiff_k : ∀ i : Fin 3, |(k i : ℝ) - Φinv (fun t => (j t : ℝ)) i| ≤ Cinv * 17 := fun i => by
        have hlin : (k i : ℝ) - Φinv (fun t => (j t : ℝ)) i =
            Φinv (fun t => Φ (fun r => (k r : ℝ)) t - (j t : ℝ)) i := by
          have h1 : Φinv (fun t => Φ (fun r => (k r : ℝ)) t - (j t : ℝ)) =
              fun r => Φinv (Φ (fun s => (k s : ℝ))) r - Φinv (fun t => (j t : ℝ)) r := by
            ext r; simp only [Φinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          rw [h1, Φinv_Φ]
        rw [hlin]
        exact abs_Φinv_le _ 17 hdiff_Φ i
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hki := abs_le.mp (hdiff_k i)
      have hfl1 : (ctr i : ℝ) ≤ Φinv (fun t => (j t : ℝ)) i := Int.floor_le _
      have hfl2 : Φinv (fun t => (j t : ℝ)) i < (ctr i : ℝ) + 1 := Int.lt_floor_add_one _
      have hceil : Cinv * 17 ≤ (Nat.ceil (Cinv * 17) : ℝ) := Nat.le_ceil _
      constructor
      · exact_mod_cast (show ((ctr i - Nf : ℤ) : ℝ) ≤ (k i : ℝ) by dsimp [Nf]; push_cast; linarith)
      · exact_mod_cast (show (k i : ℝ) ≤ ((ctr i + Nf : ℤ) : ℝ) by dsimp [Nf]; push_cast; linarith)
    calc (S.filter (fun k => g k = j)).card
        ≤ (Fintype.piFinset (fun i : Fin 3 => Finset.Icc (ctr i - Nf) (ctr i + Nf))).card :=
          Finset.card_le_card hsub
      _ = ∏ i : Fin 3, (Finset.Icc (ctr i - Nf) (ctr i + Nf)).card := Fintype.card_piFinset _
      _ = Mfib := by
          rw [Fin.prod_univ_three]
          have hc : ∀ i : Fin 3, (Finset.Icc (ctr i - Nf) (ctr i + Nf)).card = 2 * Nf + 1 := fun i => by
            rw [Int.card_Icc]; omega
          rw [hc 0, hc 1, hc 2]
          dsimp [Mfib, Nf]; ring
  -- 3. Bound the image `J := S.image g ⊆ intBox M` by decomposing into strips + hyperboloid + 8 cone faces
  let J := S.image g
  have hJ_sub : J ⊆ intBox M := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hg_mem k hk
  -- Define the 3 strips, 1 hyperboloid, and 4*2 = 8 signed cone-face predicates directly on j ∈ J:
  let Pstrip (i : Fin 3) (j : Fin 3 → ℤ) : Prop := |(j i : ℝ)| ≤ 102
  let Phyp (j : Fin 3 → ℤ) : Prop :=
    (∀ i : Fin 3, 102 < |(j i : ℝ)|) ∧
    ∃ y : Fin 3 → ℝ, inConeY y ∧ y 0 * y 1 * y 2 ≤ R ^ 3 ∧
      (∀ i : Fin 3, (j i : ℝ) ≤ y i ∧ y i < (j i : ℝ) + 1) ∧
      ∃ y' : Fin 3 → ℝ, (∀ i : Fin 3, |y' i - y i| ≤ 15) ∧ R ^ 3 < y' 0 * y' 1 * y' 2
  let Pface (m : Fin 2) (c : ℝ) (sgn : ℝ) (j : Fin 3 → ℤ) : Prop :=
    (∀ i : Fin 3, 102 < |(j i : ℝ)|) ∧
    0 < sgn * (j (i0 m) : ℝ) ∧
    ∃ y : Fin 3 → ℝ, inConeY y ∧
      (∀ i : Fin 3, (j i : ℝ) ≤ y i ∧ y i < (j i : ℝ) + 1) ∧
      |logCoords y m - c| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2|
  -- Show EVERY j ∈ J satisfies Pstrip 0 ∨ Pstrip 1 ∨ Pstrip 2 ∨ Phyp ∨ ∃ m, c ∈ {0,1}, sgn ∈ {-1,1}, Pface m c sgn j!
  have hcover : ∀ j ∈ J,
      Pstrip 0 j ∨ Pstrip 1 j ∨ Pstrip 2 j ∨ Phyp j ∨
      Pface 0 0 1 j ∨ Pface 0 0 (-1) j ∨ Pface 0 1 1 j ∨ Pface 0 1 (-1) j ∨
      Pface 1 0 1 j ∨ Pface 1 0 (-1) j ∨ Pface 1 1 1 j ∨ Pface 1 1 (-1) j := by
    intro j hj
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hj
    have hstr : isStraddling R k := (Finset.mem_filter.mp hkS).2
    let x := (hwit k hstr).choose.1
    let x' := (hwit k hstr).choose.2
    have hkx := (hwit k hstr).choose_spec.1
    have hxin : inConeR R x := (hwit k hstr).choose_spec.2.1
    have hkx' := (hwit k hstr).choose_spec.2.2.1
    have hx'out : ¬ inConeR R x' := (hwit k hstr).choose_spec.2.2.2
    let y := Φ x
    let y' := Φ x'
    have hgk : ∀ i : Fin 3, g k i = ⌊y i⌋ := fun i => by simp [g, hstr, y, x]
    by_cases h0 : Pstrip 0 (g k); · exact Or.inl h0
    by_cases h1 : Pstrip 1 (g k); · exact Or.inr (Or.inl h1)
    by_cases h2 : Pstrip 2 (g k); · exact Or.inr (Or.inr (Or.inl h2))
    have hbig : ∀ i : Fin 3, 102 < |(g k i : ℝ)| := fun i => by
      fin_cases i
      · exact lt_of_not_ge h0
      · exact lt_of_not_ge h1
      · exact lt_of_not_ge h2
    have hy_fl : ∀ i : Fin 3, (g k i : ℝ) ≤ y i ∧ y i < (g k i : ℝ) + 1 := fun i => by
      rw [hgk i]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hy_big : ∀ i : Fin 3, 100 < |y i| := fun i => by
      have hbi := hbig i
      have hfi := hy_fl i
      have hdiff : |y i - (g k i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have := abs_sub_abs_le_abs_sub (g k i : ℝ) (y i)
      rw [abs_sub_comm] at this
      linarith
    have hy_diff : ∀ i : Fin 3, |y' i - y i| ≤ 15 := fun i => by
      have hsub : y' i - y i = Φ (fun t => x' t - x t) i := by dsimp [y, y']; rw [Φ_sub]
      rw [hsub]
      have := abs_Φ_le (fun t => x' t - x t) 1 (fun t => by
        rw [abs_le]; constructor <;> linarith [(hkx t).1, (hkx t).2, (hkx' t).1, (hkx' t).2]) i
      linarith
    -- Since |y_i| > 100 and |y'_i - y_i| ≤ 15, y'_i has the SAME sign as y_i, so y'_0 y'_1 y'_2 > 0!
    have hsame_sign : ∀ i : Fin 3, 0 < y i * y' i := fun i => by
      have h1 := hy_big i
      have h2 := abs_le.mp (hy_diff i)
      rcases lt_or_gt_of_ne (abs_pos.mp (by linarith : 0 < |y i|)) with hneg | hpos
      · have : y i < -100 := by rw [abs_of_neg hneg] at h1; linarith
        have : y' i < -85 := by linarith
        nlinarith
      · have : 100 < y i := by rw [abs_of_pos hpos] at h1; linarith
        have : 85 < y' i := by linarith
        nlinarith
    have hy'_prod_pos : 0 < y' 0 * y' 1 * y' 2 := by
      have hmul : (y 0 * y 1 * y 2) * (y' 0 * y' 1 * y' 2) =
          (y 0 * y' 0) * (y 1 * y' 1) * (y 2 * y' 2) := by ring
      have hpos_all : 0 < (y 0 * y' 0) * (y 1 * y' 1) * (y 2 * y' 2) :=
        mul_pos (mul_pos (hsame_sign 0) (hsame_sign 1)) (hsame_sign 2)
      nlinarith [hxin.1.1]
    -- Since x' ∉ inConeR R and y'_0 y'_1 y'_2 > 0, either y'_0 y'_1 y'_2 > R^3 or one of the 4 logCoords bounds fails!
    by_cases hhyp : R ^ 3 < y' 0 * y' 1 * y' 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbig, y, hxin.1, hxin.2, hy_fl, y', hy_diff, hhyp⟩)))
    · push Not at hhyp
      have hy_ne : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 := inConeY_ne_zero hxin.1
      have hy'_ne : y' 0 ≠ 0 ∧ y' 1 ≠ 0 ∧ y' 2 ≠ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> rw [h0] at hy'_prod_pos <;> simp at hy'_prod_pos
      -- Bound |logCoords y' m - logCoords y m| ≤ 40 * αMax / min_i |y i|
      have hlc_diff : ∀ m : Fin 2,
          |logCoords y' m - logCoords y m| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| := fun m => by
        rw [logCoords_eq_linear y' hy'_ne.1 hy'_ne.2.1 hy'_ne.2.2,
          logCoords_eq_linear y hy_ne.1 hy_ne.2.1 hy_ne.2.2]
        let uMin := min (min |y 0| |y 1|) |y 2|
        have huMin_pos : 0 < uMin := by
          dsimp [uMin]
          exact lt_min (lt_min (by linarith [hy_big 0]) (by linarith [hy_big 1])) (by linarith [hy_big 2])
        have hlog_i : ∀ i : Fin 3, abs (Real.log |y' i| - Real.log |y i|) ≤ 30 / uMin := fun i => by
          have h1 : abs (|y' i| - |y i|) ≤ 15 := (abs_abs_sub_abs_le_abs_sub (y' i) (y i)).trans (hy_diff i)
          have h2 : abs (Real.log |y' i| - Real.log |y i|) ≤ 2 * 15 / |y i| :=
            abs_log_sub_le (by linarith [hy_big i]) (by norm_num) h1 (by linarith [hy_big i])
          have hle : uMin ≤ |y i| := by
            fin_cases i
            · exact (min_le_left _ _).trans (min_le_left _ _)
            · exact (min_le_left _ _).trans (min_le_right _ _)
            · exact min_le_right _ _
          calc abs (Real.log |y' i| - Real.log |y i|) ≤ 30 / |y i| := by linarith
            _ ≤ 30 / uMin := div_le_div_of_nonneg_left (by norm_num) huMin_pos hle
        have hrew : (logCoeff m 0 * Real.log |y' 0| + logCoeff m 1 * Real.log |y' 1| +
            logCoeff m 2 * Real.log |y' 2|) -
            (logCoeff m 0 * Real.log |y 0| + logCoeff m 1 * Real.log |y 1| +
            logCoeff m 2 * Real.log |y 2|) =
            logCoeff m 0 * (Real.log |y' 0| - Real.log |y 0|) +
            logCoeff m 1 * (Real.log |y' 1| - Real.log |y 1|) +
            logCoeff m 2 * (Real.log |y' 2| - Real.log |y 2|) := by ring
        rw [hrew]
        have htri : |logCoeff m 0 * (Real.log |y' 0| - Real.log |y 0|) +
            logCoeff m 1 * (Real.log |y' 1| - Real.log |y 1|) +
            logCoeff m 2 * (Real.log |y' 2| - Real.log |y 2|)| ≤
            |logCoeff m 0| * (30 / uMin) + |logCoeff m 1| * (30 / uMin) +
            |logCoeff m 2| * (30 / uMin) := by
          have t1 := abs_add_le (logCoeff m 0 * (Real.log |y' 0| - Real.log |y 0|) +
            logCoeff m 1 * (Real.log |y' 1| - Real.log |y 1|))
            (logCoeff m 2 * (Real.log |y' 2| - Real.log |y 2|))
          have t2 := abs_add_le (logCoeff m 0 * (Real.log |y' 0| - Real.log |y 0|))
            (logCoeff m 1 * (Real.log |y' 1| - Real.log |y 1|))
          rw [abs_mul] at t1
          rw [abs_mul, abs_mul] at t2
          have m0 := mul_le_mul_of_nonneg_left (hlog_i 0) (abs_nonneg (logCoeff m 0))
          have m1 := mul_le_mul_of_nonneg_left (hlog_i 1) (abs_nonneg (logCoeff m 1))
          have m2 := mul_le_mul_of_nonneg_left (hlog_i 2) (abs_nonneg (logCoeff m 2))
          linarith
        have hsum_le : αSum m ≤ αMax := by
          fin_cases m
          · change αSum 0 ≤ αMax; dsimp [αMax]; linarith [le_max_left (αSum 0) (αSum 1)]
          · change αSum 1 ≤ αMax; dsimp [αMax]; linarith [le_max_right (αSum 0) (αSum 1)]
        calc _ ≤ αSum m * (30 / uMin) := by dsimp [αSum]; linarith
          _ ≤ αMax * (40 / uMin) :=
              mul_le_mul hsum_le (div_le_div_of_nonneg_right (by norm_num) huMin_pos.le)
                (div_nonneg (by norm_num) huMin_pos.le) hαMax_pos.le
          _ = 40 * αMax / uMin := by ring
      -- One of the 4 inequalities for logCoords y' fails
      have hfail : logCoords y' 0 < 0 ∨ 1 ≤ logCoords y' 0 ∨ logCoords y' 1 < 0 ∨ 1 ≤ logCoords y' 1 := by
        by_contra hall
        push Not at hall
        exact hx'out ⟨⟨hy'_prod_pos, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩, hhyp⟩
      have hmk_face : ∀ (m : Fin 2) (c : ℝ),
          |logCoords y m - c| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| →
          Pface m c 1 (g k) ∨ Pface m c (-1) (g k) := fun m c hmc => by
        have hne : (g k (i0 m) : ℝ) ≠ 0 := by
          have := hbig (i0 m); intro h0; rw [h0, abs_zero] at this; linarith
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact Or.inr ⟨hbig, by linarith, y, hxin.1, hy_fl, hmc⟩
        · exact Or.inl ⟨hbig, by linarith, y, hxin.1, hy_fl, hmc⟩
      rcases hfail with hf | hf | hf | hf
      · have hmc : |logCoords y 0 - 0| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| := by
          have := (abs_le.mp (hlc_diff 0)).1
          rw [sub_zero, abs_of_nonneg hxin.1.2.1]; linarith
        rcases hmk_face 0 0 hmc with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · have hmc : |logCoords y 0 - 1| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| := by
          have := (abs_le.mp (hlc_diff 0)).2
          rw [abs_of_neg (by linarith [hxin.1.2.2.1])]; linarith
        rcases hmk_face 0 1 hmc with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · have hmc : |logCoords y 1 - 0| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| := by
          have := (abs_le.mp (hlc_diff 1)).1
          rw [sub_zero, abs_of_nonneg hxin.1.2.2.2.1]; linarith
        rcases hmk_face 1 0 hmc with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · have hmc : |logCoords y 1 - 1| ≤ 40 * αMax / min (min |y 0| |y 1|) |y 2| := by
          have := (abs_le.mp (hlc_diff 1)).2
          rw [abs_of_neg (by linarith [hxin.1.2.2.2.2])]; linarith
        rcases hmk_face 1 1 hmc with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
  -- 4. Bound each of the 12 subsets of J using `card_slice_bound`!
  have hstrip_card : ∀ i : Fin 3, (J.filter (Pstrip i)).card ≤ (Lstrip + 2) * (2 * M + 1) ^ 2 := fun i => by
    refine card_slice_bound M Lstrip i (J.filter (Pstrip i))
      ((Finset.filter_subset _ _).trans hJ_sub) ?_
    intro _ _
    refine ⟨-102, fun j hj _ _ => ?_⟩
    have h := abs_le.mp (Finset.mem_filter.mp hj).2
    dsimp [Lstrip]; constructor <;> linarith
  have hhyp_card : (J.filter Phyp).card ≤ (Lhyp + 2) * (2 * M + 1) ^ 2 := by
    refine card_slice_bound M Lhyp 0 (J.filter Phyp)
      ((Finset.filter_subset _ _).trans hJ_sub) ?_
    intro j1 j2
    -- Note: sign of j0 is fixed by sign(j1)*sign(j2) since y0*y1*y2 > 0!
    -- Even simpler: |j0| is within O(E2B) of R^3 / (|j1| * |j2|), and sign(j0) = sign(j1 * j2)!
    let s0 : ℝ := if 0 ≤ (j1 : ℝ) * (j2 : ℝ) then 1 else -1
    let target : ℝ := s0 * (R ^ 3 / (|(j1 : ℝ)| * |(j2 : ℝ)|))
    refine ⟨target - (200 * E2B + 50), fun j hj hj1 hj2 => ?_⟩
    have hph : Phyp j := (Finset.mem_filter.mp hj).2
    obtain ⟨hbig, y, hcone, hnorm, hfl, y', hdiff, hnorm'⟩ := hph
    have hj1' : j 1 = j1 := hj1
    have hj2' : j 2 = j2 := hj2
    have hy_big : ∀ i : Fin 3, 100 < |y i| := fun i => by
      have := abs_sub_abs_le_abs_sub (j i : ℝ) (y i)
      rw [abs_sub_comm] at this
      have h1 : |y i - (j i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hfl i).1, (hfl i).2]
      linarith [hbig i]
    have h_u0_ratio1 : |y 0| ≤ E2B * |y 1| := inConeY_ratio_le hcone 0 1
    have h_u0_ratio2 : |y 0| ≤ E2B * |y 2| := inConeY_ratio_le hcone 0 2
    -- Sign of y0 equals sign of j1 * j2 (and equals sign of j0 since |j0| > 102)!
    have hsame_j : ∀ i : Fin 3, 0 < (j i : ℝ) * y i := fun i => by
      have h1 := hbig i; have h2 := hfl i
      rcases lt_or_gt_of_ne (abs_pos.mp (by linarith : 0 < |(j i : ℝ)|)) with hneg | hpos
      · rw [abs_of_neg hneg] at h1; nlinarith
      · rw [abs_of_pos hpos] at h1; nlinarith
    have hprod_j : 0 < (j 0 : ℝ) * (j 1 : ℝ) * (j 2 : ℝ) := by
      have hmul : ((j 0 : ℝ) * (j 1 : ℝ) * (j 2 : ℝ)) * (y 0 * y 1 * y 2) =
          ((j 0 : ℝ) * y 0) * ((j 1 : ℝ) * y 1) * ((j 2 : ℝ) * y 2) := by ring
      have hpos := mul_pos (mul_pos (hsame_j 0) (hsame_j 1)) (hsame_j 2)
      nlinarith [hcone.1]
    have hs0_j0 : (j 0 : ℝ) = s0 * |(j 0 : ℝ)| := by
      rw [hj1', hj2'] at hprod_j
      dsimp [s0]
      split_ifs with h12
      · have hj0_pos : 0 < (j 0 : ℝ) := by
          have : (j1 : ℝ) * (j2 : ℝ) ≠ 0 := by
            intro h0; rw [mul_assoc, h0, mul_zero] at hprod_j; linarith
          have hpos12 : 0 < (j1 : ℝ) * (j2 : ℝ) := lt_of_le_of_ne h12 this.symm
          nlinarith
        rw [one_mul, abs_of_pos hj0_pos]
      · push Not at h12
        have hj0_neg : (j 0 : ℝ) < 0 := by nlinarith
        rw [abs_of_neg hj0_neg]; ring
    -- Bound | |j 0| - R^3 / (|j 1| * |j 2|)| ≤ 200 * E2B + 50
    have hy'_abs : ∀ i : Fin 3, |y' i| ≤ |y i| + 15 := fun i => by
      have := abs_sub_abs_le_abs_sub (y' i) (y i); linarith [hdiff i]
    have hprod_abs : |y 0| * |y 1| * |y 2| = y 0 * y 1 * y 2 := by
      rw [← abs_mul, ← abs_mul, abs_of_pos hcone.1]
    have hprod'_le : R ^ 3 < (|y 0| + 15) * (|y 1| + 15) * (|y 2| + 15) := by
      calc R ^ 3 < y' 0 * y' 1 * y' 2 := hnorm'
        _ ≤ |y' 0 * y' 1 * y' 2| := le_abs_self _
        _ = |y' 0| * |y' 1| * |y' 2| := by rw [abs_mul, abs_mul]
        _ ≤ (|y 0| + 15) * (|y 1| + 15) * (|y 2| + 15) := by
            have h01 := mul_le_mul (hy'_abs 0) (hy'_abs 1) (abs_nonneg _) (by positivity)
            exact mul_le_mul h01 (hy'_abs 2) (abs_nonneg _) (by positivity)
    have h12_pos : 0 < |y 1| * |y 2| := mul_pos (by linarith [hy_big 1]) (by linarith [hy_big 2])
    have hj12_pos : 0 < |(j 1 : ℝ)| * |(j 2 : ℝ)| :=
      mul_pos (by linarith [hbig 1]) (by linarith [hbig 2])
    -- Step A: |R^3 / (|y 1| * |y 2|) - |y 0| | ≤ 40 * E2B + 30
    have hA : abs (R ^ 3 / (|y 1| * |y 2|) - |y 0|) ≤ 40 * E2B + 30 := by
      rw [abs_le]
      constructor
      · have : |y 0| ≤ R ^ 3 / (|y 1| * |y 2|) + (40 * E2B + 30) := by
          have : |y 0| * (|y 1| * |y 2|) ≤ R ^ 3 := by rw [← mul_assoc, hprod_abs]; exact hnorm
          have hle : |y 0| ≤ R ^ 3 / (|y 1| * |y 2|) := (le_div_iff₀ h12_pos).mpr this
          linarith
        linarith
      · have hdiff_prod : R ^ 3 - |y 0| * |y 1| * |y 2| ≤
            15 * (|y 1| * |y 2| + |y 0| * |y 2| + |y 0| * |y 1|) +
            225 * (|y 0| + |y 1| + |y 2|) + 3375 := by nlinarith
        have hdiv : R ^ 3 / (|y 1| * |y 2|) - |y 0| = (R ^ 3 - |y 0| * |y 1| * |y 2|) / (|y 1| * |y 2|) := by
          have hy1' : |y 1| ≠ 0 := by linarith [hy_big 1]
          have hy2' : |y 2| ≠ 0 := by linarith [hy_big 2]
          field_simp
        rw [hdiv, div_le_iff₀ h12_pos]
        have h1 : |y 0| * |y 2| ≤ E2B * (|y 1| * |y 2|) := by
          calc |y 0| * |y 2| ≤ (E2B * |y 1|) * |y 2| := mul_le_mul_of_nonneg_right h_u0_ratio1 (abs_nonneg _)
            _ = E2B * (|y 1| * |y 2|) := by ring
        have h2 : |y 0| * |y 1| ≤ E2B * (|y 1| * |y 2|) := by
          calc |y 0| * |y 1| ≤ (E2B * |y 2|) * |y 1| := mul_le_mul_of_nonneg_right h_u0_ratio2 (abs_nonneg _)
            _ = E2B * (|y 1| * |y 2|) := by ring
        have h3 : 225 * |y 0| ≤ 3 * E2B * (|y 1| * |y 2|) := by
          have hy2_gt : (225 : ℝ) ≤ 3 * |y 2| := by linarith [hy_big 2]
          calc 225 * |y 0| ≤ 225 * (E2B * |y 1|) := by linarith
            _ = E2B * |y 1| * 225 := by ring
            _ ≤ E2B * |y 1| * (3 * |y 2|) := mul_le_mul_of_nonneg_left hy2_gt (mul_nonneg hE2B_pos.le (abs_nonneg _))
            _ = 3 * E2B * (|y 1| * |y 2|) := by ring
        have h4 : 225 * |y 1| ≤ 3 * (|y 1| * |y 2|) := by
          have hy2_gt : (225 : ℝ) ≤ 3 * |y 2| := by linarith [hy_big 2]
          calc 225 * |y 1| = |y 1| * 225 := by ring
            _ ≤ |y 1| * (3 * |y 2|) := mul_le_mul_of_nonneg_left hy2_gt (abs_nonneg _)
            _ = 3 * (|y 1| * |y 2|) := by ring
        have h5 : 225 * |y 2| ≤ 3 * (|y 1| * |y 2|) := by
          have hy1_gt : (225 : ℝ) ≤ 3 * |y 1| := by linarith [hy_big 1]
          calc 225 * |y 2| = |y 2| * 225 := by ring
            _ ≤ |y 2| * (3 * |y 1|) := mul_le_mul_of_nonneg_left hy1_gt (abs_nonneg _)
            _ = 3 * (|y 1| * |y 2|) := by ring
        have h6 : (3375 : ℝ) ≤ |y 1| * |y 2| := by
          have hy1 : (100 : ℝ) ≤ |y 1| := (hy_big 1).le
          have hy2 : (100 : ℝ) ≤ |y 2| := (hy_big 2).le
          have : (100 : ℝ) * 100 ≤ |y 1| * |y 2| := mul_le_mul hy1 hy2 (by norm_num) (abs_nonneg _)
          linarith
        have hE12 : 0 ≤ E2B * (|y 1| * |y 2|) := mul_nonneg hE2B_pos.le h12_pos.le
        have hlin : (40 * E2B + 30) * (|y 1| * |y 2|) = 40 * (E2B * (|y 1| * |y 2|)) + 30 * (|y 1| * |y 2|) := by ring
        linarith
    -- Step B: |R^3 / (|j 1| * |j 2|) - R^3 / (|y 1| * |y 2|)| ≤ 20 * E2B + 10
    have hB : |R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|) - R ^ 3 / (|y 1| * |y 2|)| ≤ 20 * E2B + 10 := by
      have hR_le : R ^ 3 ≤ 2 * (|y 0| * |y 1| * |y 2|) := by
        have h1 : |y 0| + 15 ≤ (6 / 5 : ℝ) * |y 0| := by linarith [hy_big 0]
        have h2 : |y 1| + 15 ≤ (6 / 5 : ℝ) * |y 1| := by linarith [hy_big 1]
        have h3 : |y 2| + 15 ≤ (6 / 5 : ℝ) * |y 2| := by linarith [hy_big 2]
        have hprod1 : (|y 0| + 15) * (|y 1| + 15) ≤ (6 / 5) * |y 0| * ((6 / 5) * |y 1|) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hprod2 : (|y 0| + 15) * (|y 1| + 15) * (|y 2| + 15) ≤
            (6 / 5) * |y 0| * ((6 / 5) * |y 1|) * ((6 / 5) * |y 2|) :=
          mul_le_mul hprod1 h3 (by positivity) (by positivity)
        have : (6 / 5 : ℝ) * |y 0| * ((6 / 5) * |y 1|) * ((6 / 5) * |y 2|) =
            (216 / 125 : ℝ) * (|y 0| * |y 1| * |y 2|) := by ring
        nlinarith [mul_pos (by linarith [hy_big 0] : 0 < |y 0|) h12_pos]
      have hdiff1 : abs (|y 1| - |(j 1 : ℝ)|) ≤ 1 :=
        (abs_abs_sub_abs_le_abs_sub (y 1) (j 1 : ℝ)).trans (by rw [abs_le]; constructor <;> linarith [(hfl 1).1, (hfl 1).2])
      have hdiff2 : abs (|y 2| - |(j 2 : ℝ)|) ≤ 1 :=
        (abs_abs_sub_abs_le_abs_sub (y 2) (j 2 : ℝ)).trans (by rw [abs_le]; constructor <;> linarith [(hfl 2).1, (hfl 2).2])
      have hdiff12 : abs (|y 1| * |y 2| - |(j 1 : ℝ)| * |(j 2 : ℝ)|) ≤ |y 1| + |y 2| + 1 := by
        have hrew : |y 1| * |y 2| - |(j 1 : ℝ)| * |(j 2 : ℝ)| =
            (|y 1| - |(j 1 : ℝ)|) * |y 2| + |(j 1 : ℝ)| * (|y 2| - |(j 2 : ℝ)|) := by ring
        rw [hrew]
        have t1 := abs_add_le ((|y 1| - |(j 1 : ℝ)|) * |y 2|) (|(j 1 : ℝ)| * (|y 2| - |(j 2 : ℝ)|))
        rw [abs_mul, abs_mul, abs_abs, abs_abs] at t1
        have hj1_le : |(j 1 : ℝ)| ≤ |y 1| + 1 := by linarith [(abs_le.mp hdiff1).1]
        have m1 : abs (|y 1| - |(j 1 : ℝ)|) * |y 2| ≤ 1 * |y 2| :=
          mul_le_mul_of_nonneg_right hdiff1 (abs_nonneg _)
        have m2 : |(j 1 : ℝ)| * abs (|y 2| - |(j 2 : ℝ)|) ≤ (|y 1| + 1) * 1 :=
          mul_le_mul hj1_le hdiff2 (abs_nonneg _) (by positivity)
        linarith
      have hj12_ge : (1 / 2 : ℝ) * (|y 1| * |y 2|) ≤ |(j 1 : ℝ)| * |(j 2 : ℝ)| := by
        have h1 : (9 / 10 : ℝ) * |y 1| ≤ |(j 1 : ℝ)| := by linarith [(abs_le.mp hdiff1).2, hy_big 1]
        have h2 : (9 / 10 : ℝ) * |y 2| ≤ |(j 2 : ℝ)| := by linarith [(abs_le.mp hdiff2).2, hy_big 2]
        nlinarith [hy_big 1, hy_big 2]
      have hquot : R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|) - R ^ 3 / (|y 1| * |y 2|) =
          R ^ 3 * (|y 1| * |y 2| - |(j 1 : ℝ)| * |(j 2 : ℝ)|) /
            ((|(j 1 : ℝ)| * |(j 2 : ℝ)|) * (|y 1| * |y 2|)) := by
        have hy1' : |y 1| ≠ 0 := by linarith [hy_big 1]
        have hy2' : |y 2| ≠ 0 := by linarith [hy_big 2]
        have hj1_ne : |(j 1 : ℝ)| ≠ 0 := by linarith [hbig 1]
        have hj2_ne : |(j 2 : ℝ)| ≠ 0 := by linarith [hbig 2]
        field_simp
      rw [hquot, abs_div, abs_mul, abs_of_pos (pow_pos hR 3), abs_of_pos (mul_pos hj12_pos h12_pos),
        div_le_iff₀ (mul_pos hj12_pos h12_pos)]
      have hnum : R ^ 3 * abs (|y 1| * |y 2| - |(j 1 : ℝ)| * |(j 2 : ℝ)|) ≤
          2 * (|y 0| * |y 1| * |y 2|) * (|y 1| + |y 2| + 1) :=
        mul_le_mul hR_le hdiff12 (abs_nonneg _) (by positivity)
      have hbd : 2 * (|y 0| * |y 1| * |y 2|) * (|y 1| + |y 2| + 1) ≤
          (20 * E2B + 10) * ((1 / 2 : ℝ) * (|y 1| * |y 2|) * (|y 1| * |y 2|)) := by
        have t1 : |y 0| * |y 1| ≤ E2B * (|y 1| * |y 2|) := by
          calc |y 0| * |y 1| ≤ (E2B * |y 2|) * |y 1| := mul_le_mul_of_nonneg_right h_u0_ratio2 (abs_nonneg _)
            _ = E2B * (|y 1| * |y 2|) := by ring
        have t2 : |y 0| * |y 2| ≤ E2B * (|y 1| * |y 2|) := by
          calc |y 0| * |y 2| ≤ (E2B * |y 1|) * |y 2| := mul_le_mul_of_nonneg_right h_u0_ratio1 (abs_nonneg _)
            _ = E2B * (|y 1| * |y 2|) := by ring
        have t3 : |y 0| ≤ E2B * (|y 1| * |y 2|) := by
          have hy2 : (1 : ℝ) ≤ |y 2| := by linarith [hy_big 2]
          calc |y 0| ≤ E2B * |y 1| := h_u0_ratio1
            _ = E2B * |y 1| * 1 := by ring
            _ ≤ E2B * |y 1| * |y 2| := mul_le_mul_of_nonneg_left hy2 (mul_nonneg hE2B_pos.le (abs_nonneg _))
            _ = E2B * (|y 1| * |y 2|) := by ring
        have hsum_t : |y 0| * |y 1| + |y 0| * |y 2| + |y 0| ≤ 3 * E2B * (|y 1| * |y 2|) := by linarith
        have hmul_t : 2 * (|y 1| * |y 2|) * (|y 0| * |y 1| + |y 0| * |y 2| + |y 0|) ≤
            2 * (|y 1| * |y 2|) * (3 * E2B * (|y 1| * |y 2|)) :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
        have hlhs : 2 * (|y 0| * |y 1| * |y 2|) * (|y 1| + |y 2| + 1) =
            2 * (|y 1| * |y 2|) * (|y 0| * |y 1| + |y 0| * |y 2| + |y 0|) := by ring
        have hsq12 : 0 ≤ (|y 1| * |y 2|) * (|y 1| * |y 2|) := by positivity
        have hrhs : 2 * (|y 1| * |y 2|) * (3 * E2B * (|y 1| * |y 2|)) ≤
            (20 * E2B + 10) * ((1 / 2 : ℝ) * (|y 1| * |y 2|) * (|y 1| * |y 2|)) := by
          have hcoef : 6 * E2B ≤ (20 * E2B + 10) * (1 / 2 : ℝ) := by linarith [hE2B_pos]
          have h1 : (6 * E2B) * ((|y 1| * |y 2|) * (|y 1| * |y 2|)) ≤
              ((20 * E2B + 10) * (1 / 2 : ℝ)) * ((|y 1| * |y 2|) * (|y 1| * |y 2|)) :=
            mul_le_mul_of_nonneg_right hcoef hsq12
          linarith
        exact hlhs.symm ▸ hmul_t.trans hrhs
      have hden : (20 * E2B + 10) * ((1 / 2 : ℝ) * (|y 1| * |y 2|) * (|y 1| * |y 2|)) ≤
          (20 * E2B + 10) * (|(j 1 : ℝ)| * |(j 2 : ℝ)| * (|y 1| * |y 2|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj12_ge h12_pos.le) (by positivity)
      exact hnum.trans (hbd.trans hden)
    have hj0_y0 : abs (|(j 0 : ℝ)| - |y 0|) ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub (j 0 : ℝ) (y 0)).trans (by rw [abs_le]; constructor <;> linarith [(hfl 0).1, (hfl 0).2])
    have htot : abs (|(j 0 : ℝ)| - R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|)) ≤ 60 * E2B + 41 := by
      have hrew : |(j 0 : ℝ)| - R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|) =
          (|(j 0 : ℝ)| - |y 0|) - (R ^ 3 / (|y 1| * |y 2|) - |y 0|) -
          (R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|) - R ^ 3 / (|y 1| * |y 2|)) := by ring
      rw [hrew]
      have t1 := abs_sub (|(j 0 : ℝ)| - |y 0| - (R ^ 3 / (|y 1| * |y 2|) - |y 0|))
        (R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|) - R ^ 3 / (|y 1| * |y 2|))
      have t2 := abs_sub (|(j 0 : ℝ)| - |y 0|) (R ^ 3 / (|y 1| * |y 2|) - |y 0|)
      linarith
    have hdiff_s0 : |(j 0 : ℝ) - target| ≤ 60 * E2B + 41 := by
      have hrew : (j 0 : ℝ) - target = s0 * (|(j 0 : ℝ)| - R ^ 3 / (|(j 1 : ℝ)| * |(j 2 : ℝ)|)) := by
        dsimp [target]; rw [hj1', hj2']; conv_lhs => rw [hs0_j0]
        ring
      rw [hrew, abs_mul]
      have hs0_abs : |s0| = 1 := by dsimp [s0]; split_ifs <;> norm_num
      rw [hs0_abs, one_mul]; exact htot
    have hceil_hyp : 400 * E2B + 100 ≤ (Lhyp : ℝ) := by
      dsimp [Lhyp]; push_cast; linarith [Nat.le_ceil (400 * E2B + 100)]
    have hb := abs_le.mp hdiff_s0
    constructor <;> linarith
  have hface_card : ∀ (m : Fin 2) (c : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (J.filter (Pface m c sgn)).card ≤ (Lface + 2) * (2 * M + 1) ^ 2 := fun m c sgn hsgn => by
    refine card_slice_bound M Lface (i0 m) (J.filter (Pface m c sgn))
      ((Finset.filter_subset _ _).trans hJ_sub) ?_
    intro j1 j2
    let i1 : Fin 3 := i0 m + 1
    let i2 : Fin 3 := i0 m + 2
    let targetMag : ℝ :=
      Real.exp ((c - logCoeff m i1 * Real.log (max 1 |(j1 : ℝ)|) -
        logCoeff m i2 * Real.log (max 1 |(j2 : ℝ)|)) / logCoeff m (i0 m))
    let target : ℝ := sgn * targetMag
    refine ⟨target - Wface, fun j hj hj1 hj2 => ?_⟩
    obtain ⟨hbig, hsgn_j, y, hcone, hfl, hmc⟩ := (Finset.mem_filter.mp hj).2
    have hy_big : ∀ i : Fin 3, 100 < |y i| := fun i => by
      have := abs_sub_abs_le_abs_sub (j i : ℝ) (y i)
      rw [abs_sub_comm] at this
      have h1 : |y i - (j i : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hfl i).1, (hfl i).2]
      linarith [hbig i]
    have hy_ne := inConeY_ne_zero hcone
    let uMin := min (min |y 0| |y 1|) |y 2|
    have huMin_pos : 0 < uMin := by
      dsimp [uMin]
      exact lt_min (lt_min (by linarith [hy_big 0]) (by linarith [hy_big 1])) (by linarith [hy_big 2])
    have huMin_ge : 100 < uMin := by
      dsimp [uMin]
      exact lt_min (lt_min (hy_big 0) (hy_big 1)) (hy_big 2)
    have hlog_eq : logCoords y m =
        logCoeff m (i0 m) * Real.log |y (i0 m)| +
        logCoeff m i1 * Real.log |y i1| +
        logCoeff m i2 * Real.log |y i2| := by
      rw [logCoords_eq_linear y hy_ne.1 hy_ne.2.1 hy_ne.2.2]
      have hperm : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f (i0 m) + f i1 + f i2 := fun f => by
        dsimp [i1, i2]; generalize i0 m = idx
        fin_cases idx
        · change f 0 + f 1 + f 2 = f 0 + f 1 + f 2; ring
        · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; ring
        · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; ring
      exact hperm (fun t => logCoeff m t * Real.log |y t|)
    have hmax1 : max 1 |(j1 : ℝ)| = |(j i1 : ℝ)| := by
      rw [← hj1, max_eq_right (by linarith [hbig i1])]
    have hmax2 : max 1 |(j2 : ℝ)| = |(j i2 : ℝ)| := by
      rw [← hj2, max_eq_right (by linarith [hbig i2])]
    have hlog_j : ∀ t : Fin 3, abs (Real.log |y t| - Real.log |(j t : ℝ)|) ≤ 4 / uMin := fun t => by
      have h1 : abs (|y t| - |(j t : ℝ)|) ≤ 1 :=
        (abs_abs_sub_abs_le_abs_sub (y t) (j t : ℝ)).trans (by rw [abs_le]; constructor <;> linarith [(hfl t).1, (hfl t).2])
      have h2 := abs_log_sub_le (by linarith [hbig t] : 0 < |(j t : ℝ)|) (by norm_num : (0 : ℝ) ≤ 1) h1 (by linarith [hbig t])
      have hle : uMin ≤ |y t| := by
        fin_cases t
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact min_le_right _ _
      have hjt_ge : (1 / 2 : ℝ) * uMin ≤ |(j t : ℝ)| := by linarith [(abs_le.mp h1).2, hy_big t]
      have hlt : 2 * 1 / |(j t : ℝ)| ≤ 4 / uMin := by
        rw [div_le_div_iff₀ (by linarith [hbig t]) huMin_pos]
        linarith
      exact h2.trans hlt
    -- Bound |log |y (i0 m)| - log targetMag| ≤ (48 * αMax / αMin) / uMin
    have hlog_target : Real.log targetMag =
        (c - logCoeff m i1 * Real.log |(j i1 : ℝ)| - logCoeff m i2 * Real.log |(j i2 : ℝ)|) /
          logCoeff m (i0 m) := by
      dsimp [targetMag]; rw [Real.log_exp, hmax1, hmax2]
    have hnum_diff :
        |logCoeff m (i0 m) * (Real.log |y (i0 m)| - Real.log targetMag)| ≤ 48 * αMax / uMin := by
      have hrew : logCoeff m (i0 m) * (Real.log |y (i0 m)| - Real.log targetMag) =
          (logCoords y m - c) -
          logCoeff m i1 * (Real.log |y i1| - Real.log |(j i1 : ℝ)|) -
          logCoeff m i2 * (Real.log |y i2| - Real.log |(j i2 : ℝ)|) := by
        rw [hlog_eq, hlog_target, mul_sub, mul_div_cancel₀ _ (hi0 m)]
        ring
      rw [hrew]
      have t1 := abs_sub ((logCoords y m - c) - logCoeff m i1 * (Real.log |y i1| - Real.log |(j i1 : ℝ)|))
        (logCoeff m i2 * (Real.log |y i2| - Real.log |(j i2 : ℝ)|))
      have t2 := abs_sub (logCoords y m - c) (logCoeff m i1 * (Real.log |y i1| - Real.log |(j i1 : ℝ)|))
      rw [abs_mul] at t1
      rw [abs_mul] at t2
      have m1 := mul_le_mul_of_nonneg_left (hlog_j i1) (abs_nonneg (logCoeff m i1))
      have m2 := mul_le_mul_of_nonneg_left (hlog_j i2) (abs_nonneg (logCoeff m i2))
      have hsum_le : |logCoeff m i1| + |logCoeff m i2| ≤ αMax := by
        have h1 : |logCoeff m i1| + |logCoeff m i2| ≤ αSum m := by
          dsimp [αSum, i1, i2]
          generalize i0 m = idx
          fin_cases idx
          · change |logCoeff m 1| + |logCoeff m 2| ≤ |logCoeff m 0| + |logCoeff m 1| + |logCoeff m 2|
            linarith [abs_nonneg (logCoeff m 0)]
          · change |logCoeff m 2| + |logCoeff m 0| ≤ |logCoeff m 0| + |logCoeff m 1| + |logCoeff m 2|
            linarith [abs_nonneg (logCoeff m 1)]
          · change |logCoeff m 0| + |logCoeff m 1| ≤ |logCoeff m 0| + |logCoeff m 1| + |logCoeff m 2|
            linarith [abs_nonneg (logCoeff m 2)]
        have h2 : αSum m ≤ αMax := by
          fin_cases m
          · change αSum 0 ≤ αMax; dsimp [αMax]; linarith [le_max_left (αSum 0) (αSum 1)]
          · change αSum 1 ≤ αMax; dsimp [αMax]; linarith [le_max_right (αSum 0) (αSum 1)]
        exact h1.trans h2
      have h4le : (|logCoeff m i1| + |logCoeff m i2|) * (4 / uMin) ≤ 4 * αMax / uMin := by
        have := mul_le_mul_of_nonneg_right hsum_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) huMin_pos.le)
        linarith [show αMax * (4 / uMin) = 4 * αMax / uMin by ring]
      have hmc' : |logCoords y m - c| ≤ 40 * αMax / uMin := hmc
      have hnn : 0 ≤ αMax / uMin := div_nonneg hαMax_pos.le huMin_pos.le
      have hdist : (|logCoeff m i1| + |logCoeff m i2|) * (4 / uMin) =
          |logCoeff m i1| * (4 / uMin) + |logCoeff m i2| * (4 / uMin) := by ring
      have h48 : 40 * αMax / uMin + 4 * αMax / uMin + 4 * (αMax / uMin) = 48 * αMax / uMin := by ring
      linarith
    have hα_ge : αMin ≤ |logCoeff m (i0 m)| := by
      fin_cases m
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hlog_close : abs (Real.log targetMag - Real.log |y (i0 m)|) ≤ (48 * αMax / αMin) / uMin := by
      rw [abs_sub_comm]
      rw [abs_mul] at hnum_diff
      have hdiv : abs (Real.log |y (i0 m)| - Real.log targetMag) ≤ (48 * αMax / uMin) / |logCoeff m (i0 m)| :=
        (le_div_iff₀ (abs_pos.mpr (hi0 m))).mpr (by rw [mul_comm]; exact hnum_diff)
      calc _ ≤ (48 * αMax / uMin) / |logCoeff m (i0 m)| := hdiv
        _ ≤ (48 * αMax / uMin) / αMin :=
            div_le_div_of_nonneg_left (div_nonneg (by positivity) huMin_pos.le) hαMin_pos hα_ge
        _ = (48 * αMax / αMin) / uMin := by ring
    have hδ_le_D : (48 * αMax / αMin) / uMin ≤ Dface := by
      have h1 : (48 * αMax / αMin) / uMin ≤ 48 * αMax / αMin := by
        rw [div_le_iff₀ huMin_pos]
        have : 0 ≤ 48 * αMax / αMin := by positivity
        nlinarith
      have hnn : 0 ≤ αMax / αMin := div_nonneg hαMax_pos.le hαMin_pos.le
      have h48 : 48 * αMax / αMin = 48 * (αMax / αMin) := by ring
      have h50 : 50 * αMax / αMin = 50 * (αMax / αMin) := by ring
      dsimp [Dface]; linarith
    have hexp_close : abs (targetMag - |y (i0 m)|) ≤ Real.exp Dface * E2B * (48 * αMax / αMin) := by
      have hyi0_pos : 0 < |y (i0 m)| := by linarith [hy_big (i0 m)]
      have h1 := abs_exp_sub_le (by positivity) hlog_close hδ_le_D
      rw [Real.exp_log (Real.exp_pos _), Real.exp_log hyi0_pos] at h1
      have hratio : |y (i0 m)| ≤ E2B * uMin := by
        have h0 := inConeY_ratio_le hcone (i0 m) 0
        have h1' := inConeY_ratio_le hcone (i0 m) 1
        have h2' := inConeY_ratio_le hcone (i0 m) 2
        dsimp [uMin, E2B]
        rcases min_cases (min |y 0| |y 1|) |y 2| with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]
          rcases min_cases |y 0| |y 1| with ⟨heq', _⟩ | ⟨heq', _⟩
          · rw [heq']; exact h0
          · rw [heq']; exact h1'
        · rw [heq]; exact h2'
      calc abs (targetMag - |y (i0 m)|)
          ≤ Real.exp Dface * |y (i0 m)| * ((48 * αMax / αMin) / uMin) := h1
        _ ≤ Real.exp Dface * (E2B * uMin) * ((48 * αMax / αMin) / uMin) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le) (by positivity)
        _ = Real.exp Dface * E2B * (48 * αMax / αMin) := by field_simp
    have hj_y : abs (|(j (i0 m) : ℝ)| - |y (i0 m)|) ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub (j (i0 m) : ℝ) (y (i0 m))).trans
        (by rw [abs_le]; constructor <;> linarith [(hfl (i0 m)).1, (hfl (i0 m)).2])
    have hsgn_eq : (j (i0 m) : ℝ) = sgn * |(j (i0 m) : ℝ)| := by
      rcases hsgn with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [abs_of_neg (by linarith)]; ring
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hfinal : |(j (i0 m) : ℝ) - target| ≤ Wface := by
      have hrew : (j (i0 m) : ℝ) - target = sgn * ((|(j (i0 m) : ℝ)| - |y (i0 m)|) - (targetMag - |y (i0 m)|)) := by
        dsimp [target]; conv_lhs => rw [hsgn_eq]
        ring
      rw [hrew, abs_mul, hsgn_abs, one_mul]
      have t1 := abs_sub (|(j (i0 m) : ℝ)| - |y (i0 m)|) (targetMag - |y (i0 m)|)
      have hE : 0 ≤ Real.exp Dface * E2B * (αMax / αMin) := by positivity
      have h48 : Real.exp Dface * E2B * (48 * αMax / αMin) = 48 * (Real.exp Dface * E2B * (αMax / αMin)) := by ring
      have h50 : Real.exp Dface * E2B * (50 * αMax / αMin) = 50 * (Real.exp Dface * E2B * (αMax / αMin)) := by ring
      dsimp [Wface]
      linarith
    have hceil_f : 2 * Wface ≤ (Lface : ℝ) := by
      dsimp [Lface]; push_cast; linarith [Nat.le_ceil (2 * Wface)]
    have hb := abs_le.mp hfinal
    constructor <;> linarith
  -- 5. Combine the 12 bounds via union!
  have hJ_card : (J.card : ℝ) ≤ Cslice * ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
    have hsub12 : J ⊆
        J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
        J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
        J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)) ∪
        J.filter (Pface 1 0 1) ∪ J.filter (Pface 1 0 (-1)) ∪
        J.filter (Pface 1 1 1) ∪ J.filter (Pface 1 1 (-1)) := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hcover j hj with h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hj, h⟩))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hj, h⟩))
      · exact Or.inl (Or.inr ⟨hj, h⟩)
      · exact Or.inr ⟨hj, h⟩
    have hnat : J.card ≤
        (3 * (Lstrip + 2) + (Lhyp + 2) + 8 * (Lface + 2)) * (2 * M + 1) ^ 2 := by
      have hc := Finset.card_le_card hsub12
      have hu := Finset.card_union_le (α := Fin 3 → ℤ)
      have h0 := hstrip_card 0
      have h1 := hstrip_card 1
      have h2 := hstrip_card 2
      have h3 := hhyp_card
      have f1 := hface_card 0 0 1 (Or.inl rfl)
      have f2 := hface_card 0 0 (-1) (Or.inr rfl)
      have f3 := hface_card 0 1 1 (Or.inl rfl)
      have f4 := hface_card 0 1 (-1) (Or.inr rfl)
      have f5 := hface_card 1 0 1 (Or.inl rfl)
      have f6 := hface_card 1 0 (-1) (Or.inr rfl)
      have f7 := hface_card 1 1 1 (Or.inl rfl)
      have f8 := hface_card 1 1 (-1) (Or.inr rfl)
      have hsum : (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
          J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
          J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)) ∪
          J.filter (Pface 1 0 1) ∪ J.filter (Pface 1 0 (-1)) ∪
          J.filter (Pface 1 1 1) ∪ J.filter (Pface 1 1 (-1))).card ≤
          (J.filter (Pstrip 0)).card + (J.filter (Pstrip 1)).card + (J.filter (Pstrip 2)).card +
          (J.filter Phyp).card +
          (J.filter (Pface 0 0 1)).card + (J.filter (Pface 0 0 (-1))).card +
          (J.filter (Pface 0 1 1)).card + (J.filter (Pface 0 1 (-1))).card +
          (J.filter (Pface 1 0 1)).card + (J.filter (Pface 1 0 (-1))).card +
          (J.filter (Pface 1 1 1)).card + (J.filter (Pface 1 1 (-1))).card := by
        linarith [
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
              J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)) ∪
              J.filter (Pface 1 0 1) ∪ J.filter (Pface 1 0 (-1)) ∪ J.filter (Pface 1 1 1))
            (J.filter (Pface 1 1 (-1))),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
              J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)) ∪
              J.filter (Pface 1 0 1) ∪ J.filter (Pface 1 0 (-1)))
            (J.filter (Pface 1 1 1)),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
              J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)) ∪ J.filter (Pface 1 0 1))
            (J.filter (Pface 1 0 (-1))),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪
              J.filter (Pface 0 1 1) ∪ J.filter (Pface 0 1 (-1)))
            (J.filter (Pface 1 0 1)),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)) ∪ J.filter (Pface 0 1 1))
            (J.filter (Pface 0 1 (-1))),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1) ∪ J.filter (Pface 0 0 (-1)))
            (J.filter (Pface 0 1 1)),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp ∪
              J.filter (Pface 0 0 1))
            (J.filter (Pface 0 0 (-1))),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2) ∪ J.filter Phyp)
            (J.filter (Pface 0 0 1)),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1) ∪ J.filter (Pstrip 2)) (J.filter Phyp),
          hu (J.filter (Pstrip 0) ∪ J.filter (Pstrip 1)) (J.filter (Pstrip 2)),
          hu (J.filter (Pstrip 0)) (J.filter (Pstrip 1))]
      linarith
    have hreal : (J.card : ℝ) ≤
        ((3 * (Lstrip + 2) + (Lhyp + 2) + 8 * (Lface + 2) : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hnat
    simpa [Cslice] using hreal
  -- 6. Combine S.card ≤ Mfib * J.card and (2 M + 1)^2 ≤ (16 exp(Bcone)^2 + 100) * (R^2 + 1)
  have hS_le : S.card ≤ Mfib * J.card := by
    calc S.card = ∑ j ∈ J, (S.filter (fun k => g k = j)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (fun k hk => Finset.mem_image_of_mem g hk)]
      _ ≤ ∑ _j ∈ J, Mfib := Finset.sum_le_sum fun j _ => hfiber j
      _ = Mfib * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_sq : ((2 * M + 1 : ℕ) : ℝ) ^ 2 ≤ (16 * (Real.exp Bcone) ^ 2 + 100) * (R ^ 2 + 1) := by
    have hM_le : (M : ℝ) ≤ Real.exp Bcone * R + 3 := by
      dsimp [M]; push_cast
      have hceil : (Nat.ceil (Real.exp Bcone * R) : ℝ) < Real.exp Bcone * R + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have h2M : ((2 * M + 1 : ℕ) : ℝ) ≤ 2 * Real.exp Bcone * R + 7 := by push_cast; linarith
    have hsq : (2 * Real.exp Bcone * R + 7) ^ 2 ≤ 8 * (Real.exp Bcone) ^ 2 * R ^ 2 + 98 := by
      nlinarith [sq_nonneg (2 * Real.exp Bcone * R - 7)]
    have h2M_nn : 0 ≤ ((2 * M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq2 : ((2 * M + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.exp Bcone * R + 7) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.exp Bcone), sq_nonneg R]
  have hS_real : (S.card : ℝ) ≤ (Mfib : ℝ) * (J.card : ℝ) := by exact_mod_cast hS_le
  have hCslice_nn : 0 ≤ Cslice := by dsimp [Cslice]; positivity
  calc (S.card : ℝ) ≤ (Mfib : ℝ) * (J.card : ℝ) := hS_real
    _ ≤ (Mfib : ℝ) * (Cslice * ((2 * M + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hJ_card (Nat.cast_nonneg _)
    _ ≤ (Mfib : ℝ) * (Cslice * ((16 * (Real.exp Bcone) ^ 2 + 100) * (R ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_sq hCslice_nn) (Nat.cast_nonneg _)
    _ ≤ CB * (R ^ 2 + 1) := by
        dsimp [CB]
        have : 0 ≤ R ^ 2 + 1 := by positivity
        nlinarith

/-! ### Lattice counts in residue classes mod `q` and Cauchy-limit asymptotic `c0 > 0` -/

/-- Number of integer points `x ∈ ℤ^3` inside `inConeR R`. -/
def coneCountAll (R : ℝ) : ℕ :=
  ((intBox (Nat.ceil (Rbox * R) + 2)).filter (fun x => inConeR R (fun i => (x i : ℝ)))).card

/-- Number of integer points `x ∈ ℤ^3` inside `inConeR R` with `x ≡ v0 (mod q)`. -/
def coneCountRes (R : ℝ) (q : ℕ) (v0 : Fin 3 → ZMod q) : ℕ :=
  ((intBox (Nat.ceil (Rbox * R) + 2)).filter
    (fun x => inConeR R (fun i => (x i : ℝ)) ∧ ∀ i : Fin 3, (x i : ZMod q) = v0 i)).card

theorem inConeR_mono {R1 R2 : ℝ} (h1 : 0 < R1) (h12 : R1 ≤ R2) {x : Fin 3 → ℝ}
    (hx : inConeR R1 x) : inConeR R2 x :=
  ⟨hx.1, hx.2.trans (pow_le_pow_left₀ h1.le h12 3)⟩

theorem coneCountAll_mono {R1 R2 : ℝ} (h1 : 0 < R1) (h12 : R1 ≤ R2) :
    coneCountAll R1 ≤ coneCountAll R2 := by
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨_, hxin⟩ := Finset.mem_filter.mp hx
  have hxin2 := inConeR_mono h1 h12 hxin
  refine Finset.mem_filter.mpr ⟨?_, hxin2⟩
  rw [mem_intBox_iff]
  intro i
  have hxi := abs_le.mp (inConeR_x_le (h1.trans_le h12) hxin2 i)
  have hceil : Rbox * R2 ≤ (Nat.ceil (Rbox * R2) : ℝ) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show -(((Nat.ceil (Rbox * R2) + 2 : ℕ) : ℤ) : ℝ) ≤ (x i : ℝ) by push_cast; linarith)
  · exact_mod_cast (show (x i : ℝ) ≤ (((Nat.ceil (Rbox * R2) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)

/-- Core cube-partition comparison: for any `R > 0`, `q ≥ 1`, `v0`, and integer `L ≥ 1`,
`|L^3 * coneCountRes R q v0 - coneCountAll (L * R / q)| ≤ L^3 * #{straddling cubes of R/q}`. -/
theorem cube_refinement_bound {R : ℝ} (hR : 0 < R) {q : ℕ} [NeZero q] (v0 : Fin 3 → ZMod q)
    {L : ℕ} (hL : 1 ≤ L) :
    |((L : ℝ) ^ 3) * (coneCountRes R q v0 : ℝ) - (coneCountAll ((L : ℝ) * R / (q : ℝ)) : ℝ)| ≤
      ((L : ℝ) ^ 3) * (straddlingCount (R / (q : ℝ)) : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let Rq : ℝ := R / (q : ℝ)
  have hRq_pos : 0 < Rq := div_pos hR hq_pos
  let Kbox := intBox (Nat.ceil (Rbox * Rq) + 2)
  -- For each k ∈ Kbox, let a(k) ∈ {0, 1} count the unique point x = q*k + v0.val in inConeR R,
  -- and b(k) ∈ {0..L^3} count points z = L*k + r (r : Fin 3 → Fin L) in inConeR (L * Rq)!
  let ptRes : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun k i => (q : ℤ) * k i + ((v0 i).val : ℤ)
  let ptAll : (Fin 3 → ℤ) → (Fin 3 → Fin L) → (Fin 3 → ℤ) := fun k r i => (L : ℤ) * k i + (r i : ℤ)
  let aK : (Fin 3 → ℤ) → ℕ := fun k => if inConeR R (fun i => (ptRes k i : ℝ)) then 1 else 0
  let bK : (Fin 3 → ℤ) → ℕ := fun k =>
    (Finset.univ.filter (fun r : Fin 3 → Fin L => inConeR ((L : ℝ) * Rq) (fun i => (ptAll k r i : ℝ)))).card
  -- 1. coneCountRes R q v0 = ∑ k ∈ Kbox, aK k
  have hRes_eq : coneCountRes R q v0 = ∑ k ∈ Kbox, aK k := by
    let Sres := (intBox (Nat.ceil (Rbox * R) + 2)).filter
      (fun x => inConeR R (fun i => (x i : ℝ)) ∧ ∀ i : Fin 3, (x i : ZMod q) = v0 i)
    change Sres.card = ∑ k ∈ Kbox, aK k
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    refine Finset.card_bij (fun x _ => fun i => (x i - ((v0 i).val : ℤ)) / (q : ℤ)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hxin, hxmod⟩ := Finset.mem_filter.mp hx
      have hdiv_eq : ∀ i : Fin 3, (q : ℤ) * ((x i - ((v0 i).val : ℤ)) / (q : ℤ)) + ((v0 i).val : ℤ) = x i := by
        intro i
        have hdvd : (q : ℤ) ∣ (x i - ((v0 i).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          rw [Int.cast_sub, hxmod i, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [Int.mul_ediv_cancel' hdvd, sub_add_cancel]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_intBox_iff]
        intro i
        have hxi := abs_le.mp (inConeR_x_le hR hxin i)
        have hval_lt : ((v0 i).val : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt (v0 i))
        have hval_nn : (0 : ℝ) ≤ ((v0 i).val : ℝ) := Nat.cast_nonneg _
        have hkeq : (q : ℝ) * (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) = (x i : ℝ) - ((v0 i).val : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) (hdiv_eq i); push_cast at this; linarith
        have hk_le : (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤ Rbox * Rq := by
          have : (q : ℝ) * (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤ (q : ℝ) * (Rbox * Rq) := by
            dsimp [Rq]; rw [hkeq]; have : (q : ℝ) * (Rbox * (R / (q : ℝ))) = Rbox * R := by field_simp
            linarith
          nlinarith
        have hk_ge : -(Rbox * Rq) - 1 ≤ (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) := by
          have : (q : ℝ) * (-(Rbox * Rq) - 1) ≤ (q : ℝ) * (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) := by
            dsimp [Rq]; rw [hkeq]; have : (q : ℝ) * (Rbox * (R / (q : ℝ))) = Rbox * R := by field_simp
            linarith
          nlinarith
        have hceil : Rbox * Rq ≤ (Nat.ceil (Rbox * Rq) : ℝ) := Nat.le_ceil _
        constructor
        · exact_mod_cast (show -(((Nat.ceil (Rbox * Rq) + 2 : ℕ) : ℤ) : ℝ) ≤
            (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) by push_cast; linarith)
        · exact_mod_cast (show (((x i - ((v0 i).val : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤
            (((Nat.ceil (Rbox * Rq) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
      · convert hxin using 1
        ext i; exact_mod_cast hdiv_eq i
    · intro x₁ hx₁ x₂ hx₂ heq
      have hmod1 := (Finset.mem_filter.mp hx₁).2.2
      have hmod2 := (Finset.mem_filter.mp hx₂).2.2
      ext i
      have hd1 : (q : ℤ) ∣ (x₁ i - ((v0 i).val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hmod1 i, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
      have hd2 : (q : ℤ) ∣ (x₂ i - ((v0 i).val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hmod2 i, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have h3 := congrFun heq i
      rw [h3] at h1
      linarith
    · intro k hk
      obtain ⟨_, hkin⟩ := Finset.mem_filter.mp hk
      refine ⟨ptRes k, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hkin, fun i => by simp [ptRes]⟩
        rw [mem_intBox_iff]
        intro i
        have hxi := abs_le.mp (inConeR_x_le hR hkin i)
        have hceil : Rbox * R ≤ (Nat.ceil (Rbox * R) : ℝ) := Nat.le_ceil _
        constructor
        · exact_mod_cast (show -(((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) ≤ (ptRes k i : ℝ) by push_cast; linarith)
        · exact_mod_cast (show (ptRes k i : ℝ) ≤ (((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
      · ext i
        dsimp [ptRes]
        rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne q)]
  -- 2. coneCountAll (L * Rq) = ∑ k ∈ Kbox, bK k
  have hAll_eq : coneCountAll ((L : ℝ) * Rq) = ∑ k ∈ Kbox, bK k := by
    let Sall := (intBox (Nat.ceil (Rbox * ((L : ℝ) * Rq)) + 2)).filter
      (fun z => inConeR ((L : ℝ) * Rq) (fun i => (z i : ℝ)))
    change Sall.card = ∑ k ∈ Kbox, bK k
    have hsum_card : ∑ k ∈ Kbox, bK k =
        (Kbox.sigma (fun k => Finset.univ.filter (fun r : Fin 3 → Fin L =>
          inConeR ((L : ℝ) * Rq) (fun i => (ptAll k r i : ℝ))))).card := by
      rw [Finset.card_sigma]
    rw [hsum_card]
    refine Finset.card_bij (fun z _ => ⟨fun i => z i / (L : ℤ),
      fun i => ⟨(z i % (L : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (z i) (by omega : (L : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos (z i) (by omega : (0 : ℤ) < L)
        omega⟩⟩) ?_ ?_ ?_
    · intro z hz
      obtain ⟨_, hzin⟩ := Finset.mem_filter.mp hz
      have hpt : ∀ i : Fin 3, (L : ℤ) * (z i / (L : ℤ)) + ((z i % (L : ℤ)).toNat : ℤ) = z i := fun i => by
        have h1 := Int.emod_nonneg (z i) (by omega : (L : ℤ) ≠ 0)
        rw [Int.toNat_of_nonneg h1]
        exact Int.mul_ediv_add_emod (z i) (L : ℤ)
      rw [Finset.mem_sigma]
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [mem_intBox_iff]
        intro i
        dsimp only
        have hzi := abs_le.mp (inConeR_x_le (mul_pos hL_pos hRq_pos) hzin i)
        have hmod_nn : (0 : ℝ) ≤ ((z i % (L : ℤ)).toNat : ℝ) := Nat.cast_nonneg _
        have hmod_lt : ((z i % (L : ℤ)).toNat : ℝ) < (L : ℝ) := by
          have h1 := Int.emod_nonneg (z i) (by omega : (L : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos (z i) (by omega : (0 : ℤ) < L)
          exact_mod_cast (show (z i % (L : ℤ)).toNat < L by omega)
        have hkeq : (L : ℝ) * ((z i / (L : ℤ) : ℤ) : ℝ) = (z i : ℝ) - ((z i % (L : ℤ)).toNat : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) (hpt i); push_cast at this; linarith
        have hk_le : ((z i / (L : ℤ) : ℤ) : ℝ) ≤ Rbox * Rq := by
          have : (L : ℝ) * ((z i / (L : ℤ) : ℤ) : ℝ) ≤ (L : ℝ) * (Rbox * Rq) := by rw [hkeq]; nlinarith
          nlinarith
        have hk_ge : -(Rbox * Rq) - 1 ≤ ((z i / (L : ℤ) : ℤ) : ℝ) := by
          have : (L : ℝ) * (-(Rbox * Rq) - 1) ≤ (L : ℝ) * ((z i / (L : ℤ) : ℤ) : ℝ) := by rw [hkeq]; nlinarith
          nlinarith
        have hceil : Rbox * Rq ≤ (Nat.ceil (Rbox * Rq) : ℝ) := Nat.le_ceil _
        constructor
        · exact_mod_cast (show -(((Nat.ceil (Rbox * Rq) + 2 : ℕ) : ℤ) : ℝ) ≤
            ((z i / (L : ℤ) : ℤ) : ℝ) by push_cast; linarith)
        · exact_mod_cast (show ((z i / (L : ℤ) : ℤ) : ℝ) ≤
            (((Nat.ceil (Rbox * Rq) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
      · convert hzin using 1
        ext i; exact_mod_cast hpt i
    · intro z₁ _ z₂ _ heq
      have h1 : ∀ i : Fin 3, z₁ i / (L : ℤ) = z₂ i / (L : ℤ) := fun i => congrFun (congrArg Sigma.fst heq) i
      have h2 : ∀ i : Fin 3, (z₁ i % (L : ℤ)).toNat = (z₂ i % (L : ℤ)).toNat := fun i => by
        have := congrArg (fun p => (p.2 i : ℕ)) heq; exact this
      ext i
      have hn1 := Int.emod_nonneg (z₁ i) (by omega : (L : ℤ) ≠ 0)
      have hn2 := Int.emod_nonneg (z₂ i) (by omega : (L : ℤ) ≠ 0)
      have hm : z₁ i % (L : ℤ) = z₂ i % (L : ℤ) := by
        have := congrArg (Int.ofNat) (h2 i)
        rwa [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
      have e1 := Int.mul_ediv_add_emod (z₁ i) (L : ℤ)
      have e2 := Int.mul_ediv_add_emod (z₂ i) (L : ℤ)
      rw [h1 i, hm] at e1
      linarith
    · intro ⟨k, r⟩ hkr
      rw [Finset.mem_sigma, Finset.mem_filter] at hkr
      obtain ⟨_, _, hkin⟩ := hkr
      refine ⟨ptAll k r, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hkin⟩
        rw [mem_intBox_iff]
        intro i
        have hzi := abs_le.mp (inConeR_x_le (mul_pos hL_pos hRq_pos) hkin i)
        have hceil : Rbox * ((L : ℝ) * Rq) ≤ (Nat.ceil (Rbox * ((L : ℝ) * Rq)) : ℝ) := Nat.le_ceil _
        constructor
        · exact_mod_cast (show -(((Nat.ceil (Rbox * ((L : ℝ) * Rq)) + 2 : ℕ) : ℤ) : ℝ) ≤ (ptAll k r i : ℝ) by push_cast; linarith)
        · exact_mod_cast (show (ptAll k r i : ℝ) ≤ (((Nat.ceil (Rbox * ((L : ℝ) * Rq)) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
      · apply Sigma.ext
        · ext i
          dsimp [ptAll]
          rw [mul_comm, Int.mul_add_ediv_right _ _ (by omega : (L : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r i).isLt), add_zero]
        · apply heq_of_eq
          ext i
          dsimp [ptAll]
          rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r i).isLt)]
          simp
  -- 3. Block-by-block comparison over k ∈ Kbox!
  have hblock : ∀ k ∈ Kbox,
      |((L : ℝ) ^ 3) * (aK k : ℝ) - (bK k : ℝ)| ≤
        if isStraddling Rq k then (L : ℝ) ^ 3 else 0 := fun k _ => by
    have hptRes_mem : ∀ i : Fin 3, (k i : ℝ) ≤ ((ptRes k i : ℝ) / (q : ℝ)) ∧
        ((ptRes k i : ℝ) / (q : ℝ)) < (k i : ℝ) + 1 := fun i => by
      have h1 : ((ptRes k i : ℝ) / (q : ℝ)) = (k i : ℝ) + ((v0 i).val : ℝ) / (q : ℝ) := by
        dsimp [ptRes]; push_cast; field_simp
      rw [h1]
      have hlt : ((v0 i).val : ℝ) / (q : ℝ) < 1 :=
        (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr (ZMod.val_lt (v0 i)))
      have hnn : 0 ≤ ((v0 i).val : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_pos.le
      constructor <;> linarith
    have hptAll_mem : ∀ (r : Fin 3 → Fin L) (i : Fin 3),
        (k i : ℝ) ≤ ((ptAll k r i : ℝ) / (L : ℝ)) ∧
        ((ptAll k r i : ℝ) / (L : ℝ)) < (k i : ℝ) + 1 := fun r i => by
      have h1 : ((ptAll k r i : ℝ) / (L : ℝ)) = (k i : ℝ) + ((r i : ℕ) : ℝ) / (L : ℝ) := by
        dsimp [ptAll]; push_cast; field_simp
      rw [h1]
      have hlt : ((r i : ℕ) : ℝ) / (L : ℝ) < 1 :=
        (div_lt_one hL_pos).mpr (Nat.cast_lt.mpr (r i).isLt)
      have hnn : 0 ≤ ((r i : ℕ) : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg _) hL_pos.le
      constructor <;> linarith
    have hscale_res : inConeR R (fun i => (ptRes k i : ℝ)) ↔
        inConeR Rq (fun i => (ptRes k i : ℝ) / (q : ℝ)) := by
      rw [inConeR_scale hR, inConeR_scale hRq_pos]
      have heq : (fun i => R⁻¹ * (ptRes k i : ℝ)) = (fun i => Rq⁻¹ * ((ptRes k i : ℝ) / (q : ℝ))) := by
        ext i; dsimp [Rq]; field_simp
      rw [heq]
    have hscale_all : ∀ r : Fin 3 → Fin L,
        inConeR ((L : ℝ) * Rq) (fun i => (ptAll k r i : ℝ)) ↔
        inConeR Rq (fun i => (ptAll k r i : ℝ) / (L : ℝ)) := fun r => by
      rw [inConeR_scale (mul_pos hL_pos hRq_pos), inConeR_scale hRq_pos]
      have heq : (fun i => ((L : ℝ) * Rq)⁻¹ * (ptAll k r i : ℝ)) =
          (fun i => Rq⁻¹ * ((ptAll k r i : ℝ) / (L : ℝ))) := by
        ext i; field_simp
      rw [heq]
    have hb_le : (bK k : ℝ) ≤ (L : ℝ) ^ 3 := by
      have hcard : bK k ≤ Fintype.card (Fin 3 → Fin L) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
      exact_mod_cast hcard
    split_ifs with hstr
    · have ha_le : (aK k : ℝ) ≤ 1 := by dsimp [aK]; split_ifs <;> norm_num
      have ha_nn : 0 ≤ (aK k : ℝ) := Nat.cast_nonneg _
      have hb_nn : 0 ≤ (bK k : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hL_pos.le 3]
    · -- Not straddling: either ALL points of Q_k are in inConeR Rq, or NONE are!
      have h0 : ((L : ℝ) ^ 3) * (aK k : ℝ) = (bK k : ℝ) := by
        by_cases hall : inConeR Rq (fun i => (ptRes k i : ℝ) / (q : ℝ))
        · have hall_r : ∀ r : Fin 3 → Fin L, inConeR Rq (fun i => (ptAll k r i : ℝ) / (L : ℝ)) := by
            intro r
            by_contra hout
            exact hstr ⟨⟨_, hptRes_mem, hall⟩, ⟨_, hptAll_mem r, hout⟩⟩
          have ha1 : aK k = 1 := by dsimp [aK]; rw [ite_eq_left_iff]; intro h; exact absurd (hscale_res.mpr hall) h
          have hb1 : bK k = L ^ 3 := by
            dsimp [bK]
            rw [Finset.filter_true_of_mem (fun r _ => (hscale_all r).mpr (hall_r r)),
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          rw [ha1, hb1]; push_cast; ring
        · have hnone_r : ∀ r : Fin 3 → Fin L, ¬ inConeR Rq (fun i => (ptAll k r i : ℝ) / (L : ℝ)) := by
            intro r hin
            exact hstr ⟨⟨_, hptAll_mem r, hin⟩, ⟨_, hptRes_mem, hall⟩⟩
          have ha0 : aK k = 0 := by dsimp [aK]; rw [ite_eq_right_iff]; intro h; exact absurd (hscale_res.mp h) hall
          have hb0 : bK k = 0 := by
            dsimp [bK]
            rw [Finset.filter_false_of_mem (fun r _ => mt (hscale_all r).mp (hnone_r r)),
              Finset.card_empty]
          rw [ha0, hb0]; simp
      rw [h0, sub_self, abs_zero]
  rw [hRes_eq, show (L : ℝ) * R / (q : ℝ) = (L : ℝ) * Rq by dsimp [Rq]; ring, hAll_eq]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Kbox, ((L : ℝ) ^ 3 * (aK k : ℝ) - (bK k : ℝ))|
      ≤ ∑ k ∈ Kbox, |((L : ℝ) ^ 3 * (aK k : ℝ) - (bK k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Kbox, (if isStraddling Rq k then (L : ℝ) ^ 3 else 0) := Finset.sum_le_sum hblock
    _ = ((L : ℝ) ^ 3) * ((Kbox.filter (isStraddling Rq)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]

/-- There exists a nonempty open ball contained in `inConeR 1`. -/
theorem exists_ball_inConeR_one :
    ∃ x0 : Fin 3 → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 3 → ℝ, dist x x0 < δ → inConeR 1 x := by
  let v0 : Fin 2 → ℝ := Mlog.mulVec ![1 / 2, 1 / 2]
  let c12 : ℝ := (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
  let y0 : Fin 3 → ℝ := ![c12 * Real.exp (v0 0), c12 * Real.exp (v0 1), c12 * Real.exp (-(v0 0 + v0 1))]
  have hc12_pos : 0 < c12 := Real.rpow_pos_of_pos (by norm_num) _
  have hy0_pos : ∀ i : Fin 3, 0 < y0 i := fun i => by
    fin_cases i
    · change 0 < c12 * Real.exp (v0 0); exact mul_pos hc12_pos (Real.exp_pos _)
    · change 0 < c12 * Real.exp (v0 1); exact mul_pos hc12_pos (Real.exp_pos _)
    · change 0 < c12 * Real.exp (-(v0 0 + v0 1)); exact mul_pos hc12_pos (Real.exp_pos _)
  have hy0_prod : y0 0 * y0 1 * y0 2 = 1 / 2 := by
    simp only [y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hc3 : c12 * c12 * c12 = 1 / 2 := by
      calc c12 * c12 * c12 = c12 ^ 3 := by ring
        _ = ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by dsimp [c12]; norm_cast
        _ = (1 / 2 : ℝ) ^ ((1 / 3 : ℝ) * 3) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = 1 / 2 := by norm_num
    calc c12 * Real.exp (v0 0) * (c12 * Real.exp (v0 1)) * (c12 * Real.exp (-(v0 0 + v0 1)))
        = (c12 * c12 * c12) * (Real.exp (v0 0) * Real.exp (v0 1) * Real.exp (-(v0 0 + v0 1))) := by ring
      _ = (1 / 2 : ℝ) * Real.exp (v0 0 + v0 1 + -(v0 0 + v0 1)) := by
          rw [hc3, ← Real.exp_add, ← Real.exp_add]
      _ = 1 / 2 := by simp
  have hy0_lv : logVec y0 = v0 := by
    ext i
    dsimp [logVec]
    have habs_prod : |y0 0| * |y0 1| * |y0 2| = 1 / 2 := by
      rw [abs_of_pos (hy0_pos 0), abs_of_pos (hy0_pos 1), abs_of_pos (hy0_pos 2), hy0_prod]
    rw [habs_prod, abs_of_pos (hy0_pos _)]
    have hlogc : Real.log c12 = (1 / 3 : ℝ) * Real.log (1 / 2 : ℝ) := by
      dsimp [c12]; rw [Real.log_rpow (by norm_num)]
    fin_cases i
    · change Real.log (c12 * Real.exp (v0 0)) - (1 / 3 : ℝ) * Real.log (1 / 2 : ℝ) = v0 0
      rw [Real.log_mul hc12_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hlogc]; ring
    · change Real.log (c12 * Real.exp (v0 1)) - (1 / 3 : ℝ) * Real.log (1 / 2 : ℝ) = v0 1
      rw [Real.log_mul hc12_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hlogc]; ring
  have hy0_lc : logCoords y0 = ![1 / 2, 1 / 2] := by
    dsimp [logCoords]
    rw [hy0_lv]
    dsimp [v0]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mlog Mlog_isUnit_det, Matrix.one_mulVec]
  let x0 : Fin 3 → ℝ := Φinv y0
  have hcont_Φ : Continuous Φ := by
    apply continuous_pi; intro i
    fin_cases i
    · have : (fun x : Fin 3 → ℝ => Φ x 0) = fun x => x 0 + r1 * x 1 + r1 ^ 2 * x 2 :=
        funext Φ_apply_zero
      change Continuous (fun x : Fin 3 → ℝ => Φ x 0); rw [this]; fun_prop
    · have : (fun x : Fin 3 → ℝ => Φ x 1) = fun x => x 0 + r2 * x 1 + r2 ^ 2 * x 2 :=
        funext Φ_apply_one
      change Continuous (fun x : Fin 3 → ℝ => Φ x 1); rw [this]; fun_prop
    · have : (fun x : Fin 3 → ℝ => Φ x 2) = fun x => x 0 + r3 * x 1 + r3 ^ 2 * x 2 :=
        funext Φ_apply_two
      change Continuous (fun x : Fin 3 → ℝ => Φ x 2); rw [this]; fun_prop
  let Upos : Set (Fin 3 → ℝ) := {x | 0 < Φ x 0 ∧ 0 < Φ x 1 ∧ 0 < Φ x 2}
  have hpos_open : IsOpen Upos := by
    have heq : Upos = {x | 0 < Φ x 0} ∩ ({x | 0 < Φ x 1} ∩ {x | 0 < Φ x 2}) := by
      ext x; simp [Upos]
    rw [heq]
    exact (isOpen_lt continuous_const ((continuous_apply 0).comp hcont_Φ)).inter
      ((isOpen_lt continuous_const ((continuous_apply 1).comp hcont_Φ)).inter
        (isOpen_lt continuous_const ((continuous_apply 2).comp hcont_Φ)))
  have hcont_lc : ∀ m : Fin 2, ContinuousOn (fun x => logCoords (Φ x) m) Upos := fun m => by
    have heq : Set.EqOn (fun x => logCoords (Φ x) m)
        (fun x => logCoeff m 0 * Real.log |Φ x 0| + logCoeff m 1 * Real.log |Φ x 1| +
          logCoeff m 2 * Real.log |Φ x 2|) Upos := fun x hx =>
      logCoords_eq_linear (Φ x) hx.1.ne' hx.2.1.ne' hx.2.2.ne' m
    refine ContinuousOn.congr ?_ heq
    have hli : ∀ i : Fin 3, ContinuousOn (fun x => Real.log |Φ x i|) Upos := fun i =>
      ContinuousOn.log ((continuous_abs.comp ((continuous_apply i).comp hcont_Φ)).continuousOn)
        (fun x hx => abs_ne_zero.mpr (by
          fin_cases i
          · exact hx.1.ne'
          · exact hx.2.1.ne'
          · exact hx.2.2.ne'))
    exact ((continuousOn_const.mul (hli 0)).add (continuousOn_const.mul (hli 1))).add
      (continuousOn_const.mul (hli 2))
  let U0 : Set (Fin 3 → ℝ) := Upos ∩ (fun x => logCoords (Φ x) 0) ⁻¹' Set.Ioo 0 1
  let U1 : Set (Fin 3 → ℝ) := Upos ∩ (fun x => logCoords (Φ x) 1) ⁻¹' Set.Ioo 0 1
  let Uprod : Set (Fin 3 → ℝ) := {x | Φ x 0 * Φ x 1 * Φ x 2 < 1}
  have hU_open : IsOpen (U0 ∩ U1 ∩ Uprod) :=
    (((hcont_lc 0).isOpen_inter_preimage hpos_open isOpen_Ioo).inter
      ((hcont_lc 1).isOpen_inter_preimage hpos_open isOpen_Ioo)).inter
      (isOpen_lt ((((continuous_apply 0).comp hcont_Φ).mul ((continuous_apply 1).comp hcont_Φ)).mul
        ((continuous_apply 2).comp hcont_Φ)) continuous_const)
  have hx0_pos : x0 ∈ Upos := by
    show 0 < Φ (Φinv y0) 0 ∧ 0 < Φ (Φinv y0) 1 ∧ 0 < Φ (Φinv y0) 2
    rw [Φ_Φinv]; exact ⟨hy0_pos 0, hy0_pos 1, hy0_pos 2⟩
  have hx0_mem : x0 ∈ U0 ∩ U1 ∩ Uprod := by
    refine ⟨⟨⟨hx0_pos, ?_⟩, ⟨hx0_pos, ?_⟩⟩, ?_⟩
    · change 0 < logCoords (Φ (Φinv y0)) 0 ∧ logCoords (Φ (Φinv y0)) 0 < 1
      rw [Φ_Φinv, hy0_lc]; norm_num
    · change 0 < logCoords (Φ (Φinv y0)) 1 ∧ logCoords (Φ (Φinv y0)) 1 < 1
      rw [Φ_Φinv, hy0_lc]; norm_num
    · change Φ (Φinv y0) 0 * Φ (Φinv y0) 1 * Φ (Φinv y0) 2 < 1
      rw [Φ_Φinv, hy0_prod]; norm_num
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x0 hx0_mem
  refine ⟨x0, δ, hδ_pos, fun x hx => ?_⟩
  obtain ⟨⟨⟨hpos, hc0⟩, ⟨_, hc1⟩⟩, hpr⟩ := hball hx
  exact ⟨⟨mul_pos (mul_pos hpos.1 hpos.2.1) hpos.2.2, hc0.1.le, hc0.2, hc1.1.le, hc1.2⟩,
    by rw [one_pow]; exact hpr.le⟩

set_option maxHeartbeats 800000 in
/-- **Main 3D conical lattice counting asymptotic**: there exist `c0 > 0` and `C1 > 0` such that
for ALL `M ≥ 1`, ALL moduli `q ≥ 1`, and ALL residue classes `v0 : Fin 3 → ZMod q`,
`|coneCountRes (M^(1/3)) q v0 - (c0 / q^3) * M| ≤ C1 * ((M^(1/3) / q)^2 + 1)`. -/
theorem exists_cone_asymptotic :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (M : ℝ), 1 ≤ M → ∀ (q : ℕ) [NeZero q] (v0 : Fin 3 → ZMod q),
        |(coneCountRes (M ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * M| ≤
          C1 * ((M ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1) := by
  obtain ⟨CB, hCB_pos, hCB⟩ := exists_straddling_bound
  -- Helper: normalized sequence u(n) = (2^n)^{-3} * coneCountAll (2^n) is Cauchy!
  let u : ℕ → ℝ := fun n => (coneCountAll ((2 : ℝ) ^ n) : ℝ) / ((2 : ℝ) ^ n) ^ 3
  have hstep : ∀ n : ℕ, |u (n + 1) - u n| ≤ (2 * CB) * (1 / 2 : ℝ) ^ n := by
    intro n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have h1 := cube_refinement_bound (R := (2 : ℝ) ^ n) h2n_pos (q := 1) (v0 := 0) (L := 2) (by omega)
    have hres_all : coneCountRes ((2 : ℝ) ^ n) 1 0 = coneCountAll ((2 : ℝ) ^ n) := by
      unfold coneCountRes coneCountAll
      congr 1; ext x; simp [Subsingleton.elim ((x _ : ZMod 1)) 0]
    have hstr := hCB ((2 : ℝ) ^ n) h2n_pos
    simp only [hres_all, Nat.cast_one, div_one] at h1
    have h1' : |(2 : ℝ) ^ 3 * (coneCountAll ((2 : ℝ) ^ n) : ℝ) - (coneCountAll ((2 : ℝ) ^ (n + 1)) : ℝ)| ≤
        (2 : ℝ) ^ 3 * (CB * (((2 : ℝ) ^ n) ^ 2 + 1)) := by
      have hpow : (2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by ring
      rw [← hpow]
      exact h1.trans (mul_le_mul_of_nonneg_left hstr (by positivity))
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ (n + 1)) ^ 3 := pow_pos (pow_pos (by norm_num) _) 3
    have hrew : u (n + 1) - u n =
        -((2 : ℝ) ^ 3 * (coneCountAll ((2 : ℝ) ^ n) : ℝ) - (coneCountAll ((2 : ℝ) ^ (n + 1)) : ℝ)) /
          ((2 : ℝ) ^ (n + 1)) ^ 3 := by
      dsimp [u]; field_simp; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hpow_ge : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    calc |(2 : ℝ) ^ 3 * (coneCountAll ((2 : ℝ) ^ n) : ℝ) - (coneCountAll ((2 : ℝ) ^ (n + 1)) : ℝ)|
        ≤ (2 : ℝ) ^ 3 * (CB * (((2 : ℝ) ^ n) ^ 2 + 1)) := h1'
      _ ≤ (2 : ℝ) ^ 3 * (CB * (2 * ((2 : ℝ) ^ n) ^ 2)) := by nlinarith
      _ = (2 * CB) * (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ 3 := by
          have : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
          have h3 : ((2 : ℝ) ^ (n + 1)) ^ 3 = (2 : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3 := by ring
          rw [h3]
          calc (2 : ℝ) ^ 3 * (CB * (2 * ((2 : ℝ) ^ n) ^ 2))
              = (2 * CB) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 2) := by
                rw [this]; ring
            _ = (2 * CB) * (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3) := by ring
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric (1 / 2) (2 * CB) (by norm_num) (fun n => by
      simpa [Real.dist_eq, abs_sub_comm] using hstep n)
  obtain ⟨c0, hc0_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- 2. Show for every positive integer m ≥ 1, |coneCountAll m / m^3 - c0| ≤ CB * (1/m + 1/m^3)!
  have hm_bound : ∀ m : ℕ, 1 ≤ m →
      |(coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - c0| ≤ CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcomp : ∀ k : ℕ,
        |(coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - u k| ≤
          CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3) + CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3) := fun k => by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have h1 := cube_refinement_bound (R := (m : ℝ)) hm_pos (q := 1) (v0 := 0) (L := 2 ^ k) (Nat.one_le_two_pow)
      have hres1 : coneCountRes (m : ℝ) 1 0 = coneCountAll (m : ℝ) := by
        unfold coneCountRes coneCountAll; congr 1; ext x; simp [Subsingleton.elim ((x _ : ZMod 1)) 0]
      simp only [hres1, Nat.cast_one, div_one] at h1
      have h1' := h1.trans (mul_le_mul_of_nonneg_left (hCB (m : ℝ) hm_pos) (by positivity))
      have h2 := cube_refinement_bound (R := (2 : ℝ) ^ k) h2k_pos (q := 1) (v0 := 0) (L := m) hm
      have hres2 : coneCountRes ((2 : ℝ) ^ k) 1 0 = coneCountAll ((2 : ℝ) ^ k) := by
        unfold coneCountRes coneCountAll; congr 1; ext x; simp [Subsingleton.elim ((x _ : ZMod 1)) 0]
      simp only [hres2, Nat.cast_one, div_one] at h2
      have h2' := h2.trans (mul_le_mul_of_nonneg_left (hCB ((2 : ℝ) ^ k) h2k_pos) (by positivity))
      have hcomm : ((2 ^ k : ℕ) : ℝ) * (m : ℝ) = (m : ℝ) * (2 : ℝ) ^ k := by push_cast; ring
      rw [hcomm] at h1'
      let mid : ℝ := (coneCountAll ((m : ℝ) * (2 : ℝ) ^ k) : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 3
      have hd1 : |(coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - mid| ≤ CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3) := by
        have hden : (0 : ℝ) < ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := pow_pos (mul_pos hm_pos h2k_pos) 3
        have hrew : (coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - mid =
            ((((2 ^ k : ℕ) : ℝ) ^ 3) * (coneCountAll (m : ℝ) : ℝ) -
              (coneCountAll ((m : ℝ) * (2 : ℝ) ^ k) : ℝ)) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := by
          dsimp [mid]; push_cast; field_simp
        rw [hrew, abs_div, abs_of_pos hden, div_le_iff₀ hden]
        calc _ ≤ (((2 ^ k : ℕ) : ℝ) ^ 3) * (CB * ((m : ℝ) ^ 2 + 1)) := h1'
          _ = CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3) * ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := by
              push_cast; field_simp
      have hd2 : |u k - mid| ≤ CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3) := by
        have hden : (0 : ℝ) < ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := pow_pos (mul_pos hm_pos h2k_pos) 3
        have hrew : u k - mid =
            (((m : ℝ) ^ 3) * (coneCountAll ((2 : ℝ) ^ k) : ℝ) -
              (coneCountAll ((m : ℝ) * (2 : ℝ) ^ k) : ℝ)) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := by
          dsimp [u, mid]; field_simp
        rw [hrew, abs_div, abs_of_pos hden, div_le_iff₀ hden]
        calc _ ≤ ((m : ℝ) ^ 3) * (CB * (((2 : ℝ) ^ k) ^ 2 + 1)) := h2'
          _ = CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3) * ((m : ℝ) * (2 : ℝ) ^ k) ^ 3 := by
              field_simp
      have htri := abs_sub ((coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - mid) (u k - mid)
      have heq : ((coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - mid) - (u k - mid) =
          (coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - u k := by ring
      rw [heq] at htri
      linarith
    have hL : Filter.Tendsto (fun k => |(coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - u k|) Filter.atTop
        (nhds |(coneCountAll (m : ℝ) : ℝ) / (m : ℝ) ^ 3 - c0|) :=
      (tendsto_const_nhds.sub hc0_lim).abs
    have hR0 : Filter.Tendsto (fun k : ℕ => CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3)) Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have ht3 : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) ^ 3) Filter.atTop (nhds 0) := by
        simpa using ht1.pow 3
      have hsimp : (fun k : ℕ => CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3)) =
          (fun k : ℕ => CB * ((1 / 2 : ℝ) ^ k + ((1 / 2 : ℝ) ^ k) ^ 3)) := by
        ext k; rw [one_div_pow, one_div_pow, ← pow_mul]
      rw [hsimp]
      simpa using (ht1.add ht3).const_mul CB
    have hRlim : Filter.Tendsto
        (fun k : ℕ => CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3) + CB * (1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k) ^ 3))
        Filter.atTop (nhds (CB * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 3))) := by
      simpa using tendsto_const_nhds.add hR0
    exact le_of_tendsto_of_tendsto hL hRlim (Filter.Eventually.of_forall hcomp)
  -- 3. Show c0 > 0 using `exists_ball_inConeR_one`!
  have hc0_pos : 0 < c0 := by
    obtain ⟨x0, δ, hδ_pos, hball⟩ := exists_ball_inConeR_one
    have hlow : ∀ n : ℕ, 4 / δ ≤ (2 : ℝ) ^ n → (δ / 4) ^ 3 ≤ u n := by
      intro n hn
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      let s : ℕ := Nat.floor ((δ / 2) * (2 : ℝ) ^ n)
      have hs_ge : (δ / 4) * (2 : ℝ) ^ n ≤ (s : ℝ) := by
        have hfl : (δ / 2) * (2 : ℝ) ^ n - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
        have h1 : 1 ≤ (δ / 4) * (2 : ℝ) ^ n := by
          have := (div_le_iff₀ hδ_pos).mp hn; linarith
        linarith
      let lo : Fin 3 → ℤ := fun i => ⌈(2 : ℝ) ^ n * x0 i⌉
      let cube : Finset (Fin 3 → ℤ) :=
        Fintype.piFinset (fun i : Fin 3 => Finset.Ico (lo i) (lo i + (s : ℤ)))
      have hsub_cube : cube ⊆
          (intBox (Nat.ceil (Rbox * (2 : ℝ) ^ n) + 2)).filter
            (fun x => inConeR ((2 : ℝ) ^ n) (fun i => (x i : ℝ))) := by
        intro x hx
        rw [Fintype.mem_piFinset] at hx
        have hxin : inConeR ((2 : ℝ) ^ n) (fun i => (x i : ℝ)) := by
          rw [inConeR_scale h2n_pos]
          apply hball
          rw [dist_pi_lt_iff hδ_pos]
          intro i
          rw [Real.dist_eq]
          have hxi := Finset.mem_Ico.mp (hx i)
          have hlo1 : (2 : ℝ) ^ n * x0 i ≤ (lo i : ℝ) := Int.le_ceil _
          have hlo2 : (lo i : ℝ) < (2 : ℝ) ^ n * x0 i + 1 := Int.ceil_lt_add_one _
          have hs_le : (s : ℝ) ≤ (δ / 2) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
          have hx_ge : (2 : ℝ) ^ n * x0 i ≤ (x i : ℝ) := by
            have : (lo i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hxi.1
            linarith
          have hx_lt : (x i : ℝ) < (2 : ℝ) ^ n * x0 i + 1 + (δ / 2) * (2 : ℝ) ^ n := by
            have : (x i : ℝ) < (lo i : ℝ) + (s : ℝ) := by exact_mod_cast hxi.2
            linarith
          have h1_lt : (1 : ℝ) < (δ / 2) * (2 : ℝ) ^ n := by
            have := (div_le_iff₀ hδ_pos).mp hn; linarith
          rw [abs_lt]
          constructor
          · have : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (x i : ℝ) - x0 i := by
              have := mul_le_mul_of_nonneg_left hx_ge (inv_nonneg.mpr h2n_pos.le)
              rw [← mul_assoc, inv_mul_cancel₀ h2n_pos.ne', one_mul] at this; linarith
            linarith
          · have : ((2 : ℝ) ^ n)⁻¹ * (x i : ℝ) < x0 i + δ := by
              have hlt' : (x i : ℝ) < (2 : ℝ) ^ n * (x0 i + δ) := by linarith
              have := mul_lt_mul_of_pos_left hlt' (inv_pos.mpr h2n_pos)
              rwa [← mul_assoc, inv_mul_cancel₀ h2n_pos.ne', one_mul] at this
            linarith
        refine Finset.mem_filter.mpr ⟨?_, hxin⟩
        rw [mem_intBox_iff]
        intro i
        have hxi := abs_le.mp (inConeR_x_le h2n_pos hxin i)
        have hceil : Rbox * (2 : ℝ) ^ n ≤ (Nat.ceil (Rbox * (2 : ℝ) ^ n) : ℝ) := Nat.le_ceil _
        constructor
        · exact_mod_cast (show -(((Nat.ceil (Rbox * (2 : ℝ) ^ n) + 2 : ℕ) : ℤ) : ℝ) ≤ (x i : ℝ) by push_cast; linarith)
        · exact_mod_cast (show (x i : ℝ) ≤ (((Nat.ceil (Rbox * (2 : ℝ) ^ n) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
      have hcard_cube : cube.card = s ^ 3 := by
        dsimp [cube]
        rw [Fintype.card_piFinset, Fin.prod_univ_three]
        have hc : ∀ i : Fin 3, (Finset.Ico (lo i) (lo i + (s : ℤ))).card = s := fun i => by
          rw [Int.card_Ico]; omega
        rw [hc 0, hc 1, hc 2]; ring
      have hle : (s : ℝ) ^ 3 ≤ (coneCountAll ((2 : ℝ) ^ n) : ℝ) := by
        have hcard_le : s ^ 3 ≤ coneCountAll ((2 : ℝ) ^ n) := by
          rw [← hcard_cube]
          exact Finset.card_le_card hsub_cube
        exact_mod_cast hcard_le
      dsimp [u]
      rw [le_div_iff₀ (pow_pos h2n_pos 3)]
      calc (δ / 4) ^ 3 * ((2 : ℝ) ^ n) ^ 3 = ((δ / 4) * (2 : ℝ) ^ n) ^ 3 := by ring
        _ ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hs_ge 3
        _ ≤ (coneCountAll ((2 : ℝ) ^ n) : ℝ) := hle
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (δ / 4) ^ 3 ≤ u n := by
      have hgrow : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (hgrow.eventually (Filter.eventually_ge_atTop (4 / δ))).mono hlow
    have hge : (δ / 4) ^ 3 ≤ c0 := ge_of_tendsto hc0_lim hev
    exact lt_of_lt_of_le (pow_pos (by positivity) 3) hge
  -- 4. Deduce the general asymptotic for ALL M ≥ 1, q ≥ 1, v0 by taking L = q * 2^n → ∞!
  refine ⟨c0, hc0_pos, CB, hCB_pos, ?_⟩
  intro M hM q hq_ne v0
  have hM_pos : 0 < M := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let R : ℝ := M ^ (1 / 3 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hM_pos _
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow hM (by norm_num)
  have hR3 : R ^ 3 = M := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
  -- For every n : ℕ, apply cube_refinement_bound with L = q * 2^n!
  have hlim_seq : ∀ n : ℕ,
      |(coneCountRes R q v0 : ℝ) -
        (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3)| ≤
        CB * ((R / (q : ℝ)) ^ 2 + 1) := fun n => by
    let L : ℕ := q * 2 ^ n
    have hL_ge : 1 ≤ L := Nat.mul_pos (NeZero.pos q) (pow_pos (by norm_num) n)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_ge
    have h1 := cube_refinement_bound hR_pos v0 hL_ge
    have hstr := hCB (R / (q : ℝ)) (div_pos hR_pos hq_pos)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hstr (by positivity))
    have hLR : (L : ℝ) * R / (q : ℝ) = (2 : ℝ) ^ n * R := by
      dsimp [L]; push_cast; field_simp
    have hL3 : ((L : ℝ) ^ 3) = (q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3 := by
      dsimp [L]; push_cast; ring
    rw [hLR] at h1'
    have hrew : (coneCountRes R q v0 : ℝ) -
        (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3) =
        (((L : ℝ) ^ 3) * (coneCountRes R q v0 : ℝ) - (coneCountAll ((2 : ℝ) ^ n * R) : ℝ)) /
          ((L : ℝ) ^ 3) := by
      rw [← hL3]; field_simp
    rw [hrew, abs_div, abs_of_pos (pow_pos hL_pos 3), div_le_iff₀ (pow_pos hL_pos 3)]
    linarith
  -- Show (coneCountAll (2^n * R)) / (2^n)^3 → c0 * R^3 = c0 * M via sandwiching with m_n = ⌊2^n * R⌋!
  have htend_R : Filter.Tendsto
      (fun n : ℕ => (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((2 : ℝ) ^ n) ^ 3)
      Filter.atTop (nhds (c0 * M)) := by
    let mn : ℕ → ℕ := fun n => Nat.floor ((2 : ℝ) ^ n * R)
    have hmn_ge1 : ∀ n : ℕ, 1 ≤ mn n := fun n => by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * R := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      exact Nat.le_floor (by simpa using h1)
    have hmn_tend : Filter.Tendsto (fun n : ℕ => (mn n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds R) := by
      have hlo : ∀ n : ℕ, R - (1 / 2 : ℝ) ^ n ≤ (mn n : ℝ) / (2 : ℝ) ^ n := fun n => by
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
        have hfl : (2 : ℝ) ^ n * R - 1 < (mn n : ℝ) := Nat.sub_one_lt_floor _
        rw [one_div_pow, le_div_iff₀ h2n]
        have : (R - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * R - 1 := by field_simp
        linarith
      have hhi : ∀ n : ℕ, (mn n : ℝ) / (2 : ℝ) ^ n ≤ R := fun n => by
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
        rw [div_le_iff₀ h2n, mul_comm]
        exact Nat.floor_le (by positivity)
      have ht0 : Filter.Tendsto (fun n : ℕ => R - (1 / 2 : ℝ) ^ n) Filter.atTop (nhds R) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds hlo hhi
    have hmn1_tend : Filter.Tendsto (fun n : ℕ => ((mn n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds R) := by
      have heq : (fun n : ℕ => ((mn n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
          (fun n : ℕ => (mn n : ℝ) / (2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) := by
        ext n; push_cast; rw [add_div, one_div_pow]
      rw [heq]
      simpa using hmn_tend.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hratio_tend : ∀ f : ℕ → ℕ, (∀ n, 1 ≤ f n) →
        Filter.Tendsto (fun n => (f n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds R) →
        Filter.Tendsto (fun n => (coneCountAll (f n : ℝ) : ℝ) / (f n : ℝ) ^ 3) Filter.atTop (nhds c0) := by
      intro f hf hftend
      have hf_atTop : Filter.Tendsto (fun n => (f n : ℝ)) Filter.atTop Filter.atTop := by
        have h2top : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have hmul := Filter.Tendsto.pos_mul_atTop hR_pos hftend h2top
        refine hmul.congr fun n => ?_
        have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp
      have hinv : Filter.Tendsto (fun n => 1 / (f n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hf_atTop
      have hinv3 : Filter.Tendsto (fun n => 1 / (f n : ℝ) ^ 3) Filter.atTop (nhds 0) := by
        have : (fun n => 1 / (f n : ℝ) ^ 3) = (fun n => (1 / (f n : ℝ)) ^ 3) := by
          ext n; rw [one_div_pow]
        rw [this]; simpa using hinv.pow 3
      have herr : Filter.Tendsto (fun n => CB * (1 / (f n : ℝ) + 1 / (f n : ℝ) ^ 3)) Filter.atTop (nhds 0) := by
        simpa using (hinv.add hinv3).const_mul CB
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hm_bound (f n) (hf n)
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      rw [Real.dist_eq]
      exact h1.trans_lt h2
    have hlo_tend : Filter.Tendsto
        (fun n => (coneCountAll (mn n : ℝ) : ℝ) / ((2 : ℝ) ^ n) ^ 3)
        Filter.atTop (nhds (c0 * M)) := by
      have heq : (fun n => (coneCountAll (mn n : ℝ) : ℝ) / ((2 : ℝ) ^ n) ^ 3) =
          (fun n => ((coneCountAll (mn n : ℝ) : ℝ) / (mn n : ℝ) ^ 3) * ((mn n : ℝ) / (2 : ℝ) ^ n) ^ 3) := by
        ext n
        have hmn0 : (mn n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hmn_ge1 n; omega)
        field_simp
      rw [heq, ← hR3]
      exact (hratio_tend mn hmn_ge1 hmn_tend).mul (hmn_tend.pow 3)
    have hhi_tend : Filter.Tendsto
        (fun n => (coneCountAll ((mn n + 1 : ℕ) : ℝ) : ℝ) / ((2 : ℝ) ^ n) ^ 3)
        Filter.atTop (nhds (c0 * M)) := by
      have heq : (fun n => (coneCountAll ((mn n + 1 : ℕ) : ℝ) : ℝ) / ((2 : ℝ) ^ n) ^ 3) =
          (fun n => ((coneCountAll ((mn n + 1 : ℕ) : ℝ) : ℝ) / ((mn n + 1 : ℕ) : ℝ) ^ 3) *
            (((mn n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ 3) := by
        ext n
        have hmn0 : ((mn n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp
      rw [heq, ← hR3]
      exact (hratio_tend (fun n => mn n + 1) (fun _ => by omega) hmn1_tend).mul (hmn1_tend.pow 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend hhi_tend (fun n => ?_) (fun n => ?_)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := coneCountAll_mono (Nat.cast_pos.mpr (hmn_ge1 n)) (Nat.floor_le (by positivity))
      exact Nat.cast_le.mpr h1
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2 := coneCountAll_mono (mul_pos (pow_pos (by norm_num) n) hR_pos)
        (show (2 : ℝ) ^ n * R ≤ ((mn n + 1 : ℕ) : ℝ) by push_cast; exact (Nat.lt_floor_add_one _).le)
      exact Nat.cast_le.mpr h2
  have htend_q : Filter.Tendsto
      (fun n : ℕ => |(coneCountRes R q v0 : ℝ) -
        (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3)|)
      Filter.atTop (nhds |(coneCountRes R q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * M|) := by
    have hdiv : Filter.Tendsto
        (fun n : ℕ => (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3))
        Filter.atTop (nhds ((c0 / (q : ℝ) ^ 3) * M)) := by
      have heq : (fun n : ℕ => (coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((q : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 3)) =
          (fun n : ℕ => ((coneCountAll ((2 : ℝ) ^ n * R) : ℝ) / ((2 : ℝ) ^ n) ^ 3) / (q : ℝ) ^ 3) := by
        ext n; rw [div_div, mul_comm ((q : ℝ) ^ 3)]
      rw [heq, show (c0 / (q : ℝ) ^ 3) * M = (c0 * M) / (q : ℝ) ^ 3 by ring]
      exact htend_R.div_const ((q : ℝ) ^ 3)
    exact (tendsto_const_nhds.sub hdiv).abs
  exact le_of_tendsto htend_q (Filter.Eventually.of_forall hlim_seq)

end

end AlpogeCubic229
