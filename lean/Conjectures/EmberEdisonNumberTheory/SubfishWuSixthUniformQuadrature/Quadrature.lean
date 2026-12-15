import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.Panel
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthDensityEnclosure.DensityPanel

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthQuadrature.lean
-/

noncomputable section
namespace WuPaper.R2Xi.SixthContinuous
open Real Set MeasureTheory WuTarget.W01Continuous WuSource.SrcSixthGain Finset
open scoped Classical Interval

def continuousIntegral : ℝ :=
  8 * (∫ s in 2..endpoint, density s * hContinuous RationalCandidate.lowerH s)

/-- Rational endpoint payments bound the actual continuous integral. -/
theorem quadrature_le_integral {n : ℕ} {x : ℕ → ℝ}
    (h0 : x 0 = 2) (hn : x n = endpoint)
    (hx : ∀ i ≤ n, x i ∈ Set.Icc 2 endpoint)
    (hstep : ∀ i < n, x i ≤ x (i+1)) :
    (∑ i ∈ range n, 8*(x (i+1)-x i)*
      (densityLower (x i) (x (i+1))*pointLower (x (i+1)))) ≤ continuousIntegral := by
  unfold continuousIntegral
  rw [← h0, ← hn]
  have hi (i : ℕ) (hin : i < n) : IntervalIntegrable
      (fun s => density s*hContinuous RationalCandidate.lowerH s) volume (x i) (x (i+1)) := by
    apply (gain_integrand_integrable RationalCandidate.lowerH).mono_set
    rw [uIcc_of_le (hstep i hin),uIcc_of_le scalar_interval]
    exact Icc_subset_Icc (hx i (by omega)).1 (hx (i+1) (by omega)).2
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi,Finset.mul_sum]
  apply sum_le_sum
  intro i him
  have hin := mem_range.mp him
  have ha := (hx i (by omega)).1
  have hb := (hx (i+1) (by omega)).2
  have hp := panel_integral_lower ha (hstep i hin) hb
    (densityLower_nonneg ha (hstep i hin) hb)
    (fun s hs => densityLower_le ha hb hs)
  have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)
  simpa only [mul_assoc] using hm

/-- Certificates may round each panel down independently to keep arithmetic small. -/
theorem certificate {n : ℕ} {x q : ℕ → ℝ} {target : ℝ}
    (h0 : x 0 = 2) (hn : x n = endpoint)
    (hx : ∀ i ≤ n, x i ∈ Set.Icc 2 endpoint)
    (hstep : ∀ i < n, x i ≤ x (i+1))
    (hq : ∀ i < n, q i ≤ 8*(x (i+1)-x i)*
      (densityLower (x i) (x (i+1))*pointLower (x (i+1))))
    (ht : target ≤ ∑ i ∈ range n, q i) : target ≤ continuousIntegral := by
  exact ht.trans ((sum_le_sum (fun i hi => hq i (mem_range.mp hi))).trans
    (quadrature_le_integral h0 hn hx hstep))

end WuPaper.R2Xi.SixthContinuous
