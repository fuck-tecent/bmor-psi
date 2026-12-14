import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverBudgets
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverCommonShift

namespace Goldbach.IsolatedLoggap

open Filter Finset


theorem eventually_coverExceptionBudget {δ ξ M ε : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 1/2)
    (hξ : 1 < ξ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      2*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x *
        (∑ j ∈ coverScaleIndices δ ξ x, 1/(ξ^j)^(1+ε)) ≤ x/(10*Real.log x) := by
  obtain ⟨D, hD, hMass⟩ := eventually_paper_small_sieve_mass hδ hδ₂ hξ
  have hξ₀ : 0 < ξ := by linarith
  have hu : 0 < 1+ε := by linarith
  let c := 1-1/ξ^(1+ε)
  have hc : 0 < c := sub_pos.mpr
    ((div_lt_one (Real.rpow_pos_of_pos hξ₀ _)).2 (Real.one_lt_rpow hξ hu))
  have hpow := ((tendsto_rpow_atTop (mul_pos hδ hε)).comp Real.tendsto_log_atTop).eventually_ge_atTop (20*D/c)
  filter_upwards [hMass, hpow, eventually_gt_atTop (1:ℝ), eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ]
    with x hMass hpow hx hR
  let L := Real.log x
  let S := coverScaleIndices δ ξ x
  have hL : 0 < L := Real.log_pos hx
  have hLδ : 0 < L^δ := Real.rpow_pos_of_pos hL _
  have hs (j : ℕ) (hj : j ∈ S) : L^δ ≤ ξ^j := by
    have hh := (hR.2.2.2.2.2 j hj).1
    change 2*L^δ ≤ ξ^j at hh
    linarith only [hh, hLδ]
  have hscale : (∑ j ∈ S, 1/(ξ^j)^(1+ε)) ≤ (1/(L^δ)^(1+ε))/c :=
    coverScale_budget S hLδ hξ hu hs
  have hsmall : (2*D/c)/(L^(δ*ε)) ≤ 1/10 := by
    change 20*D/c ≤ L^(δ*ε) at hpow
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hL _)).2
    linarith only [hpow, show 20*D/c = 10*(2*D/c) by ring]
  calc
    _ = (2*(sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x)) *
          (∑ j ∈ S, 1/(ξ^j)^(1+ε)) := by ring
    _ ≤ (2*(D*(x*L^δ)/L))*((1/(L^δ)^(1+ε))/c) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hMass (by norm_num)) hscale
        (sum_nonneg (fun j _ => by positivity)) (by positivity)
    _ = x/L*((2*D/c)/(L^(δ*ε))) := by
      rw [Real.rpow_add hLδ, Real.rpow_one, ← Real.rpow_mul hL.le]
      field_simp
    _ ≤ x/L*(1/10) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by change x/L*(1/10) = x/(10*L); ring

end Goldbach.IsolatedLoggap
