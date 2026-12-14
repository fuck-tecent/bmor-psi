import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.SieveMethods.CombinatorialSieve

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AdditiveNumberTheory.GoldbachSieveFactor (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Real Finset
namespace LixiangAnalyticNumberTheory.AdditiveNumberTheory

def goldbachSieveFactor (n : ℕ) : ℝ :=
  ∏ p∈n.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))

theorem one_le_goldbachSieveFactor (n : ℕ) : 1≤goldbachSieveFactor n := by
  apply Finset.one_le_prod₀
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  linarith only [div_nonneg zero_le_one (sub_nonneg.mpr h.le)]

end LixiangAnalyticNumberTheory.AdditiveNumberTheory
