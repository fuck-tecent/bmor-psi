import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Divisors
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
namespace ConcAnchorBudget

theorem scalar {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    3*(Real.exp 20 / Real.sqrt (N:ℝ) * (Real.log (N:ℝ)+1)*12 *
      (2*(N:ℝ)*(600+N.divisors.card))) / ((N:ℝ)*N.totient) ≤ 1/2048 := by
  have hN0 : 0<N := by omega
  have hNR : (0:ℝ)<N := by exact_mod_cast hN0
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN0
  have hφ : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hs := Real.sqrt_pos.mpr hNR
  have hd := ConcAnchorDivisors.tau_bound hN0
  have h600 : (600:ℝ) ≤ Real.sqrt (N:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (600:ℝ)^2 ≤4000000000000000000).trans (by exact_mod_cast hN)
  have h4 : (N:ℝ)^(1/4:ℝ) ≤ Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hr : (600+(N.divisors.card:ℝ))/Real.sqrt (N:ℝ) ≤ 12 :=
    (div_le_iff₀ hs).mpr (by linarith only [hd,h600,h4])
  have hlog := Real.log_nonneg h1
  have hraw : 576*Real.exp 20*((600+(N.divisors.card:ℝ))/Real.sqrt (N:ℝ)) ≤ 27000000000000 := by
    calc
      _ ≤ (576*500000000)*12 := mul_le_mul
        (mul_le_mul_of_nonneg_left SmallConductorMain.exp_bound (by norm_num)) hr (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hbudget := SmallConductorMain.normalized (by exact_mod_cast hN)
    hφ (SqrtPrincipalEndpoint.totient_bound hN0)
    (mul_le_mul_of_nonneg_right hraw (by linarith : 0≤1+Real.log (N:ℝ)))
  calc
    _ = (576*Real.exp 20*((600+(N.divisors.card:ℝ))/Real.sqrt (N:ℝ))*(1+Real.log (N:ℝ)) / N.totient)/8 := by field_simp; ring
    _ ≤ (1/256:ℝ)/8 := div_le_div_of_nonneg_right hbudget (by norm_num)
    _ = _ := by norm_num
end ConcAnchorBudget
