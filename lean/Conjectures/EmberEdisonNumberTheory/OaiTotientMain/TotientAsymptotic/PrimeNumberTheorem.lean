import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.PublishedPrimeCount
import Mathlib.NumberTheory.LSeries.WeakPNT

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TotientAsymptotic.PrimeNumberTheorem

-/

namespace OAI

noncomputable section
open scoped Topology
open Filter Asymptotics
namespace TotientAsymptotic

lemma prime_counting_ratio_tendsto :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)/(x/Real.log x)) atTop (nhds 1) := by
  have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne'
  exact Filter.Tendsto.congr (fun x => Pi.div_apply _ _ x)
    ((Asymptotics.isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting)

theorem primeNumberTheoremInput : PrimeNumberTheoremInput := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp prime_counting_ratio_tendsto ε hε,
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hD : 0<x/Real.log x := div_pos (zero_lt_one.trans hx1) (Real.log_pos hx1)
  rw [Real.dist_eq,← div_self hD.ne',← sub_div,abs_div,abs_of_pos hD] at hx
  exact ((div_lt_iff₀ hD).mp hx).le

end TotientAsymptotic

end

end OAI
