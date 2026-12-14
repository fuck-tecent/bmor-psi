import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.SynthAdditiveDivisorDyadicShiftedConvolutionVariance : (letI := Classical.propDecidable;
∀ (X H : ℕ) (C ε U : ℝ) (M_h : ℕ → ℝ) (u : ℕ → ℂ),
  2 ≤ X → 1 ≤ H → 0 ≤ C → 0 < ε → 0 ≤ U →
  (∑ h ∈ Finset.Icc 1 H, ‖u h‖ ^ 2) ≤ U →
  (∀ h ∈ Finset.Icc 1 H,
    |(∑ n ∈ Finset.Icc 1 X, ((n.divisors.card * (n + h).divisors.card : ℕ) : ℝ)) - M_h h| ≤
      C * ((X : ℝ) ^ (((2 : ℝ) / 3) + ε))) →
  ‖∑ h ∈ Finset.Icc 1 H,
    u h * (((∑ n ∈ Finset.Icc 1 X, ((n.divisors.card * (n + h).divisors.card : ℕ) : ℝ)) - M_h h : ℝ) : ℂ)‖ ^ 2 ≤
    (C ^ 2) * U * (H : ℝ) * ((X : ℝ) ^ (((4 : ℝ) / 3) + 2 * ε))) := by
  classical
  intro X H C ε U M_h u hX hH hC hε hU hu hE
  let s := Finset.Icc 1 H
  let E : ℕ → ℝ := fun h =>
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card * (n + h).divisors.card : ℕ) : ℝ)) - M_h h
  let B : ℝ := C * (X : ℝ) ^ ((2 : ℝ) / 3 + ε)
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpoint (h : ℕ) (hh : h ∈ s) : |E h| ≤ B := hE h hh
  have hnorm : ‖∑ h ∈ s, u h * (E h : ℂ)‖ ≤ (∑ h ∈ s, ‖u h‖) * B := by
    calc
      ‖∑ h ∈ s, u h * (E h : ℂ)‖ ≤ ∑ h ∈ s, ‖u h * (E h : ℂ)‖ := norm_sum_le _ _
      _ = ∑ h ∈ s, ‖u h‖ * |E h| := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ h ∈ s, ‖u h‖ * B := Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hpoint h hh) (norm_nonneg _)
      _ = (∑ h ∈ s, ‖u h‖) * B := by rw [Finset.sum_mul]
  have hcs : (∑ h ∈ s, ‖u h‖) ^ 2 ≤ (H : ℝ) * (∑ h ∈ s, ‖u h‖ ^ 2) := by
    simpa [s, Nat.card_Icc, hH] using
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ℕ => (1 : ℝ)) (fun h => ‖u h‖))
  have hpow : B ^ 2 = C ^ 2 * (X : ℝ) ^ ((4 : ℝ) / 3 + 2 * ε) := by
    have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((2 : ℝ) / 3 + ε)) 2, ← Real.rpow_mul hx]
    congr 2
    ring
  have hsq : ‖∑ h ∈ s, u h * (E h : ℂ)‖ ^ 2 ≤ ((∑ h ∈ s, ‖u h‖) * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcsU : (∑ h ∈ s, ‖u h‖) ^ 2 ≤ (H : ℝ) * U :=
    hcs.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  change ‖∑ h ∈ s, u h * (E h : ℂ)‖ ^ 2 ≤ _
  calc
    _ ≤ ((∑ h ∈ s, ‖u h‖) * B) ^ 2 := hsq
    _ = (∑ h ∈ s, ‖u h‖) ^ 2 * B ^ 2 := mul_pow _ _ _
    _ ≤ ((H : ℝ) * U) * B ^ 2 := mul_le_mul_of_nonneg_right hcsU (sq_nonneg _)
    _ = C ^ 2 * U * (H : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 3 + 2 * ε) := by rw [hpow]; ring
