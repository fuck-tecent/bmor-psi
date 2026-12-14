import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ExplicitFormula
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.HadamardProduct

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.ZeroSumHeightLimit (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Filter Finset Complex
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta

namespace LixiangAnalyticNumberTheory.PrimeDistribution

def criticalStripZerosUpTo (T : ℝ) : Finset CriticalStripZeros :=
  (nontrivialZerosUpTo T).subtype (· ∈ CriticalStripZeros)

theorem mem_criticalStripZerosUpTo {z : CriticalStripZeros} {T : ℝ} :
    z ∈ criticalStripZerosUpTo T ↔ |(z:ℂ).im| ≤ T := by
  obtain ⟨hz,h₀,h₁⟩ := mem_criticalStripZeros.mp z.property
  simp only [criticalStripZerosUpTo,Finset.mem_subtype,mem_nontrivialZerosUpTo,hz,h₀,h₁,true_and]

theorem tendsto_sum_nontrivialZerosUpTo_of_summable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Summable fun z : CriticalStripZeros => f z) :
    Tendsto (fun T => ∑ z ∈ nontrivialZerosUpTo T, f z) atTop (𝓝 (∑' z : CriticalStripZeros, f z)) := by
  have h : Tendsto criticalStripZerosUpTo atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro T U hTU z hz
      exact mem_criticalStripZerosUpTo.mpr ((mem_criticalStripZerosUpTo.mp hz).trans hTU)
    · exact fun z => ⟨|(z : ℂ).im|,mem_criticalStripZerosUpTo.mpr le_rfl⟩
  apply (hf.hasSum.comp h).congr
  intro T
  apply sum_subtype_of_mem
  intro z hz
  obtain ⟨h,h₀,h₁,_⟩ := mem_nontrivialZerosUpTo.mp hz
  exact mem_criticalStripZeros.mpr ⟨h,h₀,h₁⟩

theorem conj_mem_nontrivialZerosUpTo_iff {T : ℝ} {z : ℂ} :
    conj z ∈ nontrivialZerosUpTo T ↔ z ∈ nontrivialZerosUpTo T := by
  simp only [mem_nontrivialZerosUpTo,riemannZeta_conj,Complex.conj_re,Complex.conj_im,abs_neg,map_eq_zero]

theorem sum_zeroMultiplicity_eq_zero_of_conj_odd (T : ℝ) (f : ℂ → ℂ)
    (hf : ∀ z ∈ nontrivialZerosUpTo T, f (conj z) = -f z) :
    ∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℂ)*f z = 0 := by
  let S := nontrivialZerosUpTo T
  let m (z : ℂ) : ℂ := zeroMultiplicity z
  have h : ∑ z ∈ S, m z*f z = ∑ z ∈ S, -(m z*f z) := by
    refine sum_bij' (fun z _ => conj z) (fun z _ => conj z)
      (fun _ hz => conj_mem_nontrivialZerosUpTo_iff.mpr hz) (fun _ hz => conj_mem_nontrivialZerosUpTo_iff.mpr hz)
      (fun _ _ => Complex.conj_conj _) (fun _ _ => Complex.conj_conj _) ?_
    intro z hz
    obtain ⟨_,h₀,h₁,_⟩ := mem_nontrivialZerosUpTo.mp hz
    have hm : m (conj z) = m z := congrArg (fun n : ℕ => (n:ℂ)) (analyticOrderNatAt_riemannZeta_star h₀ h₁)
    rw [hm,hf z hz,mul_neg,neg_neg]
  rw [sum_neg_distrib] at h
  change ∑ z ∈ S, m z*f z = 0
  linear_combination (1/2 : ℂ) * h

end LixiangAnalyticNumberTheory.PrimeDistribution
