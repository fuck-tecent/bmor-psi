import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Block
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalArith

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- The conclusion of `block_bound` as a named hypothesis. -/
def BlockHyp (d ω CB H₀ ε₃ : ℝ) : Prop :=
  ∀ H H₁ H₂ τ₀ : ℝ, H₀ ≤ H → H ≤ H₁ → H₁ ≤ H₂ → H₂ ≤ 2 * H →
    H ^ (4 / 3 : ℝ) ≤ Real.exp τ₀ →
    ∫ v in (τ₀ - 100 / H ^ ω)..(τ₀ + 100 / H ^ ω), ‖Bfun d H₁ H₂ v‖ ^ 2 ≤
      CB * H ^ (1 - ω + ε₃)

theorem fs_H43 {H N : ℝ} (hH : 0 < H) (hN : 1 ≤ N) (hHN : H ≤ N ^ (7 / 5 : ℝ) / 2) :
    H ^ (4 / 3 : ℝ) ≤ N ^ 2 / 2 := by
  have hN0 : 0 < N := by linarith
  have h1 : H ^ (4 / 3 : ℝ) ≤ (N ^ (7 / 5 : ℝ) / 2) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow hH.le hHN (by norm_num)
  have h2 : (N ^ (7 / 5 : ℝ) / 2) ^ (4 / 3 : ℝ) =
      (N ^ (7 / 5 : ℝ)) ^ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (4 / 3 : ℝ) := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by norm_num)]
  have h3 : (N ^ (7 / 5 : ℝ)) ^ (4 / 3 : ℝ) = N ^ (28 / 15 : ℝ) := by
    rw [← Real.rpow_mul hN0.le]
    norm_num
  have h4 : N ^ (28 / 15 : ℝ) ≤ N ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hN (show (28 / 15 : ℝ) ≤ 2 by norm_num)
    rwa [Real.rpow_two] at this
  have h5 : (1 / 2 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 / 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 4 / 3 by norm_num)
    rwa [Real.rpow_one] at this
  have h6 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 / 3 : ℝ) := by positivity
  calc H ^ (4 / 3 : ℝ) ≤ (N ^ (7 / 5 : ℝ)) ^ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (4 / 3 : ℝ) :=
        h1.trans_eq h2
    _ = N ^ (28 / 15 : ℝ) * (1 / 2 : ℝ) ^ (4 / 3 : ℝ) := by rw [h3]
    _ ≤ N ^ 2 * (1 / 2) := mul_le_mul h4 h5 h6 (by positivity)
    _ = N ^ 2 / 2 := by ring

theorem fs_log_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 : y / x - 1 = (y - x) / x := by
    field_simp
  linarith

theorem fs_Bsq_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (H₁ H₂ : ℝ) : Continuous fun v : ℝ => ‖Bfun d H₁ H₂ v‖ ^ 2 := by
  have h := blockT_continuous (Zl_line_continuous hRH hd hd1) H₁ H₂
  exact (h.norm.pow 2 : Continuous fun v : ℝ => ‖blockT (gline d) H₁ H₂ v‖ ^ 2)

/-- Restricting the window of `BlockHyp` to a sub-interval starting at `τ₀`. -/
theorem fs_window (hRH : RiemannHypothesis) {d ω CB H₀ ε₃ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hB : BlockHyp d ω CB H₀ ε₃) {H H₁ H₂ x y : ℝ} (hH0 : 0 < H) (hH : H₀ ≤ H) (h1 : H ≤ H₁)
    (h12 : H₁ ≤ H₂) (h2 : H₂ ≤ 2 * H) (hx : 0 < x) (hxy : x ≤ y) (hx43 : H ^ (4 / 3 : ℝ) ≤ x)
    (hw : (y - x) / x ≤ 100 / H ^ ω) :
    ∫ v in (Real.log x)..(Real.log y), ‖Bfun d H₁ H₂ v‖ ^ 2 ≤ CB * H ^ (1 - ω + ε₃) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hfull := hB H H₁ H₂ (Real.log x) hH h1 h12 h2 (by rwa [Real.exp_log hx])
  have hw0 : 0 ≤ 100 / H ^ ω := by
    have := Real.rpow_pos_of_pos hH0 ω
    positivity
  have hc := fs_Bsq_continuous hRH hd hd1 H₁ H₂
  refine le_trans ?_ hfull
  apply intervalIntegral.integral_mono_interval
  · linarith
  · exact Real.log_le_log hx hxy
  · have := fs_log_diff hx hxy
    linarith
  · exact Filter.Eventually.of_forall (fun v => by positivity)
  · exact hc.intervalIntegrable _ _

end

end GouLegendre
