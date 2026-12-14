import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorExtraction
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorHighOmegaReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDelayedFactorExtraction (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wSecondExtractionDivisor (t : WOriginalTuple) : ℕ :=
  (wGCDTuple t).δ * (wGCDTuple t).δ₂

theorem wSecondExtractionDivisor_pos_dvd {t : WOriginalTuple} (ht : 0 < t.1.2) :
    0 < wSecondExtractionDivisor t ∧ wSecondExtractionDivisor t ∣ t.1.2 := by
  let δ := t.1.1.gcd t.1.2
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right t.1.1 ht
  have hd : δ ∣ t.1.2 := Nat.gcd_dvd_right t.1.1 t.1.2
  have hquot : 0 < t.1.2 / δ := Nat.div_pos (Nat.le_of_dvd ht hd) hδ
  change 0 < δ * supportedPart (t.1.2 / δ) δ ∧
    δ * supportedPart (t.1.2 / δ) δ ∣ t.1.2
  refine ⟨Nat.mul_pos hδ (supportedPart_pos _ _), coprimePart (t.1.2 / δ) δ, ?_⟩
  rw [mul_assoc, supportedPart_mul_coprimePart hquot, Nat.mul_div_cancel' hd]

def wFactorExtractionMask (Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (ξ : ℝ) (r s : ℕ) (u : ℕ × (ℕ × ℕ)) : Prop :=
  (s.primeFactors.card : ℝ) ≤ ξ ∧ r * s ∈ reducedModuli Q a ∧
    WCompatible u.1 (r * s) u.2.1 u.2.2 ∧ P ((u.1, r * s), u.2)

def wFactorExtractionTuples (N Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) : Finset (FactorExtractionTuple × (ℕ × (ℕ × ℕ))) :=
  factorExtractionTarget ⌊R⌋₊ ⌊S⌋₊ (reducedModuli Q a ×ˢ (N ×ˢ N))
    (fun r s u => wSecondExtractionDivisor ((u.1, r * s), u.2))
    (wFactorExtractionMask Q a P ξ)

theorem mem_wFactorExtractionTuples_iff {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    {z : FactorExtractionTuple × (ℕ × (ℕ × ℕ))} :
    z ∈ wFactorExtractionTuples N Q a P R S ξ ↔
      let r := z.1.1.1 * z.1.2.1
      let s := z.1.1.2 * z.1.2.2
      z.1.1.1 ∈ Ioc 0 ⌊R⌋₊ ∧ z.1.1.2 ∈ Ioc 0 ⌊S⌋₊ ∧
      z.1.2.1 ∈ Ioc 0 ⌊R⌋₊ ∧ z.1.2.2 ∈ Ioc 0 ⌊S⌋₊ ∧
      r ≤ ⌊R⌋₊ ∧ s ≤ ⌊S⌋₊ ∧
      z.2.1 ∈ reducedModuli Q a ∧ z.2.2.1 ∈ N ∧ z.2.2.2 ∈ N ∧
      r * s ∈ reducedModuli Q a ∧
      WCompatible z.2.1 (r * s) z.2.2.1 z.2.2.2 ∧ P ((z.2.1, r * s), z.2.2) ∧
      (s.primeFactors.card : ℝ) ≤ ξ ∧
      wSecondExtractionDivisor ((z.2.1, r * s), z.2.2) = z.1.1.1 * z.1.1.2 ∧
      z.1.2.2.Coprime z.1.1.1 := by
  simp only [wFactorExtractionTuples, factorExtractionTarget, mem_filter, mem_product]
  simp only [wFactorExtractionMask]
  tauto

def wMaskedFactorExtractedTruncated (M : ℝ) (H : ℕ → ℕ → ℕ)
    (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) : ℝ :=
  ∑ z ∈ wFactorExtractionTuples N Q a P R S ξ,
    γ (z.1.1.1 * z.1.2.1) * ζ (z.1.1.2 * z.1.2.2) *
      wSecondModulusKernel M H β c₁ a
        ((z.2.1, (z.1.1.1 * z.1.2.1) * (z.1.1.2 * z.1.2.2)), z.2.2)

theorem wMaskedFactoredTruncated_eq_extracted
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    wMaskedFactoredTruncated M H N Q β c₁ γ ζ a P R S ξ =
      wMaskedFactorExtractedTruncated M H N Q β c₁ γ ζ a P R S ξ := by
  let U := reducedModuli Q a ×ˢ (N ×ˢ N)
  let D := fun r s (u : ℕ × (ℕ × ℕ)) =>
    wSecondExtractionDivisor ((u.1, r * s), u.2)
  let mask := wFactorExtractionMask Q a P ξ
  let F := fun z : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
    γ z.1.1 * ζ z.1.2 *
      wSecondModulusKernel M H β c₁ a ((z.2.1, z.1.1 * z.1.2), z.2.2)
  have hd : ∀ z ∈ factorExtractionSource ⌊R⌋₊ ⌊S⌋₊ U mask,
      0 < D z.1.1 z.1.2 z.2 ∧ D z.1.1 z.1.2 z.2 ∣ z.1.1 * z.1.2 := by
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hp, _⟩ := mem_product.mp hz
    obtain ⟨hr, hs⟩ := mem_product.mp hp
    exact wSecondExtractionDivisor_pos_dvd
      (Nat.mul_pos (mem_Ioc.mp hr).1 (mem_Ioc.mp hs).1)
  calc
    _ = ∑ z ∈ factorExtractionSource ⌊R⌋₊ ⌊S⌋₊ U mask, F z := by
      simp only [wMaskedFactoredTruncated, factorExtractionSource, sum_filter, sum_product]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      by_cases hs : (s.primeFactors.card : ℝ) ≤ ξ
      · simp [mask, wFactorExtractionMask, hs, U, F, wDelayedTuples, sum_filter]
      · simp [mask, wFactorExtractionMask, hs]
    _ = _ := sum_factorExtraction ⌊R⌋₊ ⌊S⌋₊ U D mask hd F

theorem wMaskedTruncated_eq_factorExtracted_of_eq
    {R S ξ : ℝ} {γ ζ c : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (hc : c = factorConvolution γ (betaLowOmega ζ ξ))
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedFactorExtractedTruncated M H N Q β c γ ζ a P R S ξ := by
  rw [wMaskedTruncated_eq_factored_of_eq hγ hζ hc,
    wMaskedFactoredTruncated_eq_extracted]

theorem c2FiveSmall_factored_eq_extracted
    (M x η R S : ℝ) (N Q : Finset ℕ) (β γ ζ : ℕ → ℝ) (a : ℤ) :
    wMaskedFactoredTruncated M (wUniformCutoff M (x ^ η)) N Q
      (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
      γ ζ a (c2FiveSmallMask x η) R S (highOmegaCutoff x) =
    wMaskedFactorExtractedTruncated M (wUniformCutoff M (x ^ η)) N Q
      (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
      γ ζ a (c2FiveSmallMask x η) R S (highOmegaCutoff x) :=
  wMaskedFactoredTruncated_eq_extracted M _ N Q _ _ γ ζ a _ R S _

open Filter
open scoped Topology

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
