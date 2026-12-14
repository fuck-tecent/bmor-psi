import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.IntegratedShiftedZeros
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.IntegratedTrivialZeros
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.RiemannPolarNormalization

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.RiemannPrimePowerFormula (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Filter Finset MeasureTheory Complex
open scoped Topology Classical ArithmeticFunction.Moebius
open LixiangAnalyticNumberTheory.AnalyticTools LixiangAnalyticNumberTheory.RiemannZeta

namespace LixiangAnalyticNumberTheory.PrimeDistribution

theorem riemannEiZeroSum_sub_tail_of_lt_two {x : ℝ} (hx : 1 < x) (hx₂ : x < 2) :
    riemannEiZeroSum x - (riemannTrivialZeroTail x : ℂ) =
      principalExponentialIntegral (Real.log x:ℂ) - (Real.log 2:ℂ) := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨hN,HN⟩ := integral_shiftedNontrivialZeroContribution Z hx
  obtain ⟨hT,HT⟩ := integral_shiftedTrivialZeroContribution hx
  let F (y : ℝ) := shiftedNontrivialZeroContribution Z x y + shiftedTrivialZeroContribution x y
  have hI : IntegrableOn F (Set.Ioi 0) := hN.add hT
  have hval : (∫ y in Set.Ioi (0:ℝ), F y) = riemannEiZeroSum x - (riemannTrivialZeroTail x : ℂ) := by
    unfold F
    rw [integral_add hN hT,HN,HT,sub_eq_add_neg]
  have hlim := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hI tendsto_id
  rw [hval] at hlim
  apply tendsto_nhds_unique hlim
  apply (tendsto_integral_riemannPolar_sub_logDeriv (Real.log_pos hx)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (1:ℝ)] with y hy₁ hy
  exact shifted_explicit_formula_of_lt_two Z hx hx₂ ((Set.uIoc_of_le hR ▸ hy).1) hy₁

theorem riemannCountingConstant_eq_neg_log_two :
    riemannCountingConstant = -(Real.log 2:ℂ) := by
  have h := riemannEiZeroSum_sub_tail_of_lt_two (x := 3/2) (by norm_num) (by norm_num)
  unfold riemannCountingConstant
  linear_combination h

theorem riemannPrimeCounting_explicit_formula {x : ℝ} (hx : 1 < x) :
    (riemannPrimeCounting (1/2) x : ℂ) = principalExponentialIntegral (Real.log x:ℂ) -
      riemannEiZeroSum x - (Real.log 2:ℂ) + (riemannTrivialZeroTail x:ℂ) := by
  rw [riemannPrimeCounting_eq_Ei_zeroSum_tail_constant hx,riemannCountingConstant_eq_neg_log_two]
  ring

theorem tendsto_riemannPrimeCounting_principalEi_formula {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ => principalExponentialIntegral (Real.log x:ℂ) - sharpZetaEiSum x T -
      (Real.log 2:ℂ) + (riemannTrivialZeroTail x:ℂ)) atTop (𝓝 (riemannPrimeCounting (1/2) x : ℂ)) := by
  rw [riemannPrimeCounting_explicit_formula hx]
  exact ((tendsto_const_nhds.sub (tendsto_sharpZetaEiSum hx)).sub_const _).add_const _

theorem primePi_eq_moebius_principalEi_formula {x : ℝ} (hx : 1 < x) {N : ℕ}
    (hN : 1 ≤ N) (hcut : ⌊Real.log x / Real.log 2⌋₊ ≤ N) :
    (primePi x : ℂ) = (∑ d ∈ Icc 1 N, (((μ d : ℝ)/d : ℝ):ℂ) *
      (principalExponentialIntegral (Real.log (x^((1:ℝ)/d)) : ℂ) -
        riemannEiZeroSum (x^((1:ℝ)/d)) - (Real.log 2:ℂ) + (riemannTrivialZeroTail (x^((1:ℝ)/d)) : ℂ))) +
      ((if ∃ p : ℕ, p.Prime ∧ (p:ℝ) = x then 1/2 else 0 : ℝ):ℂ) := by
  rw [primePi_eq_midpoint_add_endpoint, Complex.ofReal_add,
    primePiWithEndpoint_eq_sum_moebius_riemannPrimeCounting _ (zero_lt_one.trans hx) hN hcut,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
  rw [Complex.ofReal_mul,riemannPrimeCounting_explicit_formula (Real.one_lt_rpow hx (one_div_pos.mpr hd₀))]

end LixiangAnalyticNumberTheory.PrimeDistribution
