import Mathlib

open MeasureTheory

theorem Conjectures.TriangleLogSaving.D02a : (∀ (X H Cr : ℝ) (m0 L : ℕ) (F : ℝ → ℝ → ℝ) (Mlow Mhigh rem : ℝ → ℝ),
  2 ≤ X → 1 ≤ H → H ≤ X → 0 ≤ Cr → m0 ≤ L →
  let T0 : ℝ := (2 : ℝ) ^ m0
  X / (2 * H) < T0 → T0 ≤ X / H →
  (∀ Y t : ℝ, 0 ≤ F Y t) →
  let Ψ : ℝ → ℝ → ℝ := fun Y T =>
    (F Y (2 * T) + F Y T) / T + ∫ t in T..(2 * T), (F Y t + F Y T) / t ^ 2
  (∀ Y T : ℝ, 0 < T → 0 ≤ Ψ Y T) →
  IntervalIntegrable (fun y : ℝ => (Mlow y) ^ 2) MeasureTheory.volume X (2 * X) →
  IntervalIntegrable (fun y : ℝ => (Mhigh y) ^ 2) MeasureTheory.volume X (2 * X) →
  IntervalIntegrable (fun y : ℝ => (rem y) ^ 2) MeasureTheory.volume X (2 * X) →
  IntervalIntegrable (fun y : ℝ => (Mlow y + Mhigh y + rem y) ^ 2) MeasureTheory.volume X (2 * X) →
  (∫ y in X..(2 * X), (Mlow y) ^ 2) ≤ 16 * H ^ 2 * (F X T0 + F (2 * X) T0) →
  (∫ y in X..(2 * X), (Mhigh y) ^ 2) ≤
    1024 * (X ^ 2 / T0) *
      ∑ j ∈ Finset.range (L - m0),
        (1 / Real.sqrt 2) ^ j * (Ψ X ((2 : ℝ) ^ j * T0) + Ψ (2 * X) ((2 : ℝ) ^ j * T0)) →
  (∫ y in X..(2 * X), (rem y) ^ 2) ≤ Cr * (Real.log X) ^ 2 →
  let Q : ℝ :=
    (F X T0 + F (2 * X) T0) / T0 +
    ∑ j ∈ Finset.range (L - m0),
      (1 / Real.sqrt 2) ^ j * (Ψ X ((2 : ℝ) ^ j * T0) + Ψ (2 * X) ((2 : ℝ) ^ j * T0))
  (∫ y in X..(2 * X), (Mlow y + Mhigh y + rem y) ^ 2)
    ≤ 6144 * H * X * Q + 3 * Cr * (Real.log X) ^ 2) := by
  intro X H C m L F f g r hx hh _ _ _ T h₁ h₂ hF P hP hf hg hr hi af ag ar Q
  let A := F X T + F (2*X) T
  let B := ∑ j ∈ Finset.range (L-m),
        (1 / Real.sqrt 2) ^ j * (P X ((2:ℝ)^j*T) + P (2*X) ((2:ℝ)^j*T))
  have tp : 0 < T := by unfold T; positivity
  have hp : 0 < H := by linarith
  have xp : 0 < X := by linarith
  have ha : 0 ≤ A := add_nonneg (hF _ _) (hF _ _)
  have hb : 0 ≤ B := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by positivity) (add_nonneg (hP _ _ (by positivity)) (hP _ _ (by positivity))))
  have hlow : 3 * (16 * H^2 * A) ≤ 6144 * H * X * (A/T) := by
    have h := (le_div_iff₀ hp).mp h₂
    rw [← mul_div_assoc, le_div_iff₀ tp]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ H*A by positivity),
      show 0 ≤ H * X * A by positivity]
  have hhigh : 3 * (1024 * (X^2/T) * B) ≤ 6144 * H * X * B := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*H)).mp h₁
    have h' : X^2/T ≤ 2*H*X := by
      rw [div_le_iff₀ tp]
      nlinarith [mul_le_mul_of_nonneg_right h.le xp.le]
    linarith [mul_le_mul_of_nonneg_right h' hb]
  apply (intervalIntegral.integral_mono_on (by linarith) hi
    (((hf.add hg).add hr).const_mul 3) (fun y _ => by
      nlinarith [sq_nonneg (f y - g y), sq_nonneg (f y - r y), sq_nonneg (g y - r y)])).trans
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf.add hg) hr,
    intervalIntegral.integral_add hf hg]
  change _ ≤ 6144 * H * X * (A/T+B) + _
  change _ ≤ 16 * H^2 * A at af
  change _ ≤ 1024 * (X^2/T) * B at ag
  linarith only [af, ag, ar, hlow, hhigh]
