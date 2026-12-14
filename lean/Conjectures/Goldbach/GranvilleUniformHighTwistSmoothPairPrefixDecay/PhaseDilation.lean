import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.Phase
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringDefs

namespace GranTwist

open DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

theorem g_dilation {N θ L : ℝ} (T : ℝ) (u v : Bool) (hs : Real.exp (102*L) ≤ N^θ) :
    Dilation (g N θ (-T) u) (g N θ T v) L := by
  intro k hk hkl m n _ _
  rw [g_mul, g_mul, mul_mul_mul_comm, g_cancel_small T u v hk (hkl.trans hs), one_mul]

open DyadicChowlaOai007.TwoPointCorrelations
open Filter

theorem sum_norm_eq (N Y θ T : ℝ) (u v : Bool) (h : ℕ) (hY : 0 < Y) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, smoothMask N θ u n * smoothMask N θ v (n+h) *
      Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖ =
    Y * ‖smoothMean (g N θ (-T) u) (g N θ T v) h Y‖ := by
  rw [sum_eq, smoothMean, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
    mul_div_cancel₀ _ hY.ne']
  congr 1
  unfold positivePrefix
  rw [show Finset.Icc 1 ⌊Y⌋₊ = Finset.Ico 1 (⌊Y⌋₊ + 1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]

theorem small_prime_range (θ : ℝ) (hθ : 0 < θ) (A : ℕ) (hA : 1000 ≤ A) :
    ∀ᶠ N : ℝ in atTop, Real.exp (102 * Real.log N ^ ((1 : ℝ) / A)) ≤ N ^ θ := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have ht := (tendsto_rpow_atTop (show 0 < (1 : ℝ) / A by positivity)).comp
    Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop (102/θ))] with N hN hl hk
  let L := Real.log N ^ ((1 : ℝ) / A)
  have hL : 1 ≤ L := Real.one_le_rpow hl (by positivity)
  have h102 : 102 ≤ L * θ := (div_le_iff₀ hθ).mp hk
  have he : L ^ A = Real.log N := by
    unfold L
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log N), one_div,
      inv_mul_cancel₀ hA'.ne', Real.rpow_one]
  rw [Real.rpow_def_of_pos hN, Real.exp_le_exp]
  calc
    _ ≤ L * θ * L := mul_le_mul_of_nonneg_right h102 (by linarith : 0 ≤ L)
    _ = L ^ 2 * θ := by ring
    _ ≤ L ^ A * θ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) hθ.le
    _ = _ := by rw [he]

end GranTwist
