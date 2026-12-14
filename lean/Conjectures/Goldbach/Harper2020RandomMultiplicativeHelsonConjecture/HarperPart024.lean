import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart009
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart011
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart020
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart022
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart023

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherBlockComparisonPair -/
section HarperUnit105
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

noncomputable def blockMeanAdd₂ (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s₁ s₂ : ℂ)
    (w : Nat.Primes → ℂ) (B : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ B, ∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
    ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)

noncomputable def blockMatchedVarAdd₂ (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s₁ s₂ : ℂ)
    (w : Nat.Primes → ℂ) (B : Finset Nat.Primes) : ℝ≥0 :=
  ∑ p ∈ B, matchingVar
    (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
    (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))

noncomputable def blockMatchedCovAdd (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s₁ s₂ : ℂ)
    (v w : Nat.Primes → ℂ) (B : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ B, ((∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      - (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
        * ∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))

lemma memLp_two_localLogAdd_tiltedMeasure₂ (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    MemLp (fun ω => localLogAdd w (X (p : ℕ) ω)) 2
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  have hmeas : Measurable (fun ω => localLogAdd w (X (p : ℕ) ω)) :=
    (measurable_localLogAdd w).comp (hX.measurable (p : ℕ) p.2)
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    (integrable_localLogAdd_sq_tiltedMeasure₂ hX y hs₁ hs₂ hp hw)

lemma sq_integral_localLogAdd_le_integral_mul_self₂ (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)) ^ 2
      ≤ ∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  have := isProbabilityMeasure_tiltedMeasure₂_rademacher hX y hs₁ hs₂
  exact sq_integral_le_integral_mul_self
    (memLp_two_localLogAdd_tiltedMeasure₂ hX y hs₁ hs₂ hp hw)

lemma coe_blockMatchedVarAdd₂ (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    (blockMatchedVarAdd₂ X μ y s₁ s₂ w B : ℝ)
      = ∑ p ∈ B, ((∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          - (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
                y s₁ s₂ μ)) ^ 2) := by
  rw [blockMatchedVarAdd₂, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [coe_matchingVar
    (sq_integral_localLogAdd_le_integral_mul_self₂ hX y hs₁ hs₂ (hB hq) (hw q hq))]

theorem abs_integral_localLogAdd_tiltedMeasure₂_sub_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
        - (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * w.re
            - (w ^ 2).re / 2)|
      ≤ 36 * ‖w‖ ^ 3
        + 6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w‖ := by
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ hp
    (integrable_localLogAdd_tilted_pair (norm_prime_cpow_neg_lt_one p.2 hs₁)
      (norm_prime_cpow_neg_lt_one p.2 hs₂) hw)]
  exact abs_integral_localLogAdd_tilted_pair_sub_le (norm_prime_cpow_neg_lt_one p.2 hs₁)
    (norm_prime_cpow_neg_lt_one p.2 hs₂) hA hw

theorem abs_integral_localLogAdd_tiltedMeasure₂_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)|
      ≤ 4 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) * ‖w‖ + 8 * ‖w‖ ^ 2 := by
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ hp
    (integrable_localLogAdd_tilted_pair (norm_prime_cpow_neg_lt_one p.2 hs₁)
      (norm_prime_cpow_neg_lt_one p.2 hs₂) hw)]
  exact abs_integral_localLogAdd_tilted_pair_le (norm_prime_cpow_neg_lt_one p.2 hs₁)
    (norm_prime_cpow_neg_lt_one p.2 hs₂) hA hw

theorem abs_blockMatchedCovAdd_sub_le (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2)
    {v w : Nat.Primes → ℂ} (hv : ∀ p ∈ B, ‖v p‖ ≤ 1 / 5) (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |blockMatchedCovAdd X μ y s₁ s₂ v w B - ∑ p ∈ B, (v p).re * (w p).re|
      ≤ ∑ p ∈ B, (4 * (‖v p‖ ^ 3 + ‖w p‖ ^ 3)
          + 36 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2
              * (‖v p‖ * ‖w p‖)) := by
  rw [blockMatchedCovAdd, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have ha₁ := norm_prime_cpow_neg_lt_one p.2 hs₁
  have ha₂ := norm_prime_cpow_neg_lt_one p.2 hs₂
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ (hB hp)
      (integrable_localLogAdd_mul_tilted_pair ha₁ ha₂ (hv p hp) (hw p hp)),
    integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ (hB hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hv p hp)),
    integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ (hB hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hw p hp))]
  exact abs_cov_localLogAdd_tilted_pair_sub_le ha₁ ha₂ (hA p hp) (hv p hp) (hw p hp)

theorem abs_blockMeanAdd₂_sub_sum_le (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |blockMeanAdd₂ X μ y s₁ s₂ w B
        - ∑ p ∈ B, (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * (w p).re
            - ((w p) ^ 2).re / 2)|
      ≤ ∑ p ∈ B, (36 * ‖w p‖ ^ 3
          + 6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖) := by
  rw [blockMeanAdd₂, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact abs_integral_localLogAdd_tiltedMeasure₂_sub_le hX y hs₁ hs₂ (hB hp) (hA p hp) (hw p hp)

private lemma var_from_cov {I₂ I₁ r c e : ℝ}
    (h : |I₂ - I₁ * I₁ - r * r| ≤ 4 * (c ^ 3 + c ^ 3) + 36 * e ^ 2 * (c * c)) :
    |I₂ - I₁ ^ 2 - r ^ 2| ≤ 8 * c ^ 3 + 36 * e ^ 2 * c ^ 2 := by
  rw [show I₂ - I₁ ^ 2 - r ^ 2 = I₂ - I₁ * I₁ - r * r from by ring]
  linarith

theorem abs_blockMatchedVarAdd₂_sub_le (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |(blockMatchedVarAdd₂ X μ y s₁ s₂ w B : ℝ) - ∑ p ∈ B, (w p).re ^ 2|
      ≤ ∑ p ∈ B, (8 * ‖w p‖ ^ 3
          + 36 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2 * ‖w p‖ ^ 2) := by
  rw [coe_blockMatchedVarAdd₂ hX y hs₁ hs₂ hB hw, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have ha₁ := norm_prime_cpow_neg_lt_one p.2 hs₁
  have ha₂ := norm_prime_cpow_neg_lt_one p.2 hs₂
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ (hB hp)
      (integrable_localLogAdd_mul_tilted_pair ha₁ ha₂ (hw p hp) (hw p hp)),
    integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ (hB hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hw p hp))]
  exact var_from_cov
    (abs_cov_localLogAdd_tilted_pair_sub_le ha₁ ha₂ (hA p hp) (hw p hp) (hw p hp))

theorem psd_of_tiltedMeasure₂_moments_rademacher (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {v w : ℂ} (hv : ‖v‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5)
    {m₁ m₂ q₁ q₁₂ q₂ : ℝ}
    (hm₁ : m₁ = ∫ ω, localLogAdd v (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
    (hm₂ : m₂ = ∫ ω, localLogAdd w (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
    (hq₁ : q₁ = ∫ ω, localLogAdd v (X (p : ℕ) ω) * localLogAdd v (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
    (hq₁₂ : q₁₂ = ∫ ω, localLogAdd v (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
    (hq₂ : q₂ = ∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
      ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)) :
    0 ≤ q₁ - m₁ ^ 2 ∧ 0 ≤ q₂ - m₂ ^ 2
      ∧ (q₁₂ - m₁ * m₂) ^ 2 ≤ (q₁ - m₁ ^ 2) * (q₂ - m₂ ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T : Measure Ω,
      T = tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure T := by
    rw [hT]; exact isProbabilityMeasure_tiltedMeasure₂_rademacher hX y hs₁ hs₂
  have h₁ : Integrable (fun ω => localLogAdd v (X (p : ℕ) ω)) T := by
    rw [hT]; exact integrable_localLogAdd_tiltedMeasure₂ hX y hs₁ hs₂ hp hv
  have h₂ : Integrable (fun ω => localLogAdd w (X (p : ℕ) ω)) T := by
    rw [hT]; exact integrable_localLogAdd_tiltedMeasure₂ hX y hs₁ hs₂ hp hw
  have h₁₁ : Integrable
      (fun ω => localLogAdd v (X (p : ℕ) ω) * localLogAdd v (X (p : ℕ) ω)) T := by
    rw [hT]; exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hv hv
  have h₁₂ : Integrable
      (fun ω => localLogAdd v (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)) T := by
    rw [hT]; exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hv hw
  have h₂₂ : Integrable
      (fun ω => localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)) T := by
    rw [hT]; exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hw hw
  have h := psd_of_integrable_pair (P := T)
    (ξ := fun ω => (localLogAdd v (X (p : ℕ) ω), localLogAdd w (X (p : ℕ) ω)))
    h₁ h₂ h₁₁ h₁₂ h₂₂
  rw [hm₁, hm₂, hq₁, hq₁₂, hq₂, ← hT]
  exact h

theorem exists_gaussian_pair_block_rademacher (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {S : Finset Nat.Primes} (hS : S ⊆ primesBelowSub y)
    {v w : Nat.Primes → ℂ} (hv : ∀ p ∈ S, ‖v p‖ ≤ 1 / 5) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1 / 5) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (G : Nat.Primes → Ω' → ℝ × ℝ),
      IsProbabilityMeasure Q ∧ (∀ p, Measurable (G p)) ∧ iIndepFun G Q ∧
        (∀ p ∈ S, ∀ j : Fin 5, (∫ ω, quadMonomial j
            (localLogAdd (v p) (X (p : ℕ) ω), localLogAdd (w p) (X (p : ℕ) ω))
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          = ∫ ω, quadMonomial j (G p ω) ∂Q) ∧
        (∀ p ∈ S, Q.map (G p) = gaussianPairLaw
          (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          ((∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (v p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
            - (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)) ^ 2)
          ((∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
            - (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)) ^ 2)
          ((∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
            - (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
                ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
              * ∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
                ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))) ∧
        (∀ p ∈ S, Q.map (fun ω => (G p ω).1) = gaussianReal
          (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          (matchingVar
            (∫ ω, localLogAdd (v p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
            (∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (v p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)))) ∧
        (∀ p ∈ S, Q.map (fun ω => (G p ω).2) = gaussianReal
          (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
          (matchingVar
            (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
            (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
              ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)))) ∧
        ∀ B ⊆ S, Q.map (fun ω => ∑ p ∈ B, G p ω)
          = gaussianPairLaw (blockMeanAdd₂ X μ y s₁ s₂ v B) (blockMeanAdd₂ X μ y s₁ s₂ w B)
              ((blockMatchedVarAdd₂ X μ y s₁ s₂ v B : ℝ≥0) : ℝ)
              ((blockMatchedVarAdd₂ X μ y s₁ s₂ w B : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ y s₁ s₂ v w B) := by
  classical
  set T := tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ with hTdef
  
  set μ₁ : Nat.Primes → ℝ := fun p =>
    if p ∈ S then ∫ ω, localLogAdd (v p) (X (p : ℕ) ω) ∂T else 0 with hμ₁
  set μ₂ : Nat.Primes → ℝ := fun p =>
    if p ∈ S then ∫ ω, localLogAdd (w p) (X (p : ℕ) ω) ∂T else 0 with hμ₂
  set q₁ : Nat.Primes → ℝ := fun p =>
    if p ∈ S then ∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (v p) (X (p : ℕ) ω) ∂T
    else 0 with hq₁
  set q₁₂ : Nat.Primes → ℝ := fun p =>
    if p ∈ S then ∫ ω, localLogAdd (v p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω) ∂T
    else 0 with hq₁₂
  set q₂ : Nat.Primes → ℝ := fun p =>
    if p ∈ S then ∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω) ∂T
    else 0 with hq₂
  
  have hpsd : ∀ p, 0 ≤ q₁ p - μ₁ p ^ 2 ∧ 0 ≤ q₂ p - μ₂ p ^ 2
      ∧ (q₁₂ p - μ₁ p * μ₂ p) ^ 2 ≤ (q₁ p - μ₁ p ^ 2) * (q₂ p - μ₂ p ^ 2) := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hμ₁, hμ₂, hq₁, hq₁₂, hq₂, if_pos hp]
      exact psd_of_tiltedMeasure₂_moments_rademacher hX y hs₁ hs₂ (hS hp) (hv p hp)
        (hw p hp) rfl rfl rfl rfl rfl
    · simp only [hμ₁, hμ₂, hq₁, hq₁₂, hq₂, if_neg hp]
      norm_num
  obtain ⟨Ω', mΩ', Q, G, hQ, hGm, hGi, hGlaw, h0, h1, h2, h3, h4⟩ :=
    exists_gaussian_pair_matching_quadMonomial μ₁ μ₂ q₁ q₁₂ q₂
      (fun p => (hpsd p).1) (fun p => (hpsd p).2.1) (fun p => (hpsd p).2.2)
  refine ⟨Ω', mΩ', Q, G, hQ, hGm, hGi, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro p hp j
    fin_cases j
    · have e := h0 p
      simp only [quadMonomial, hμ₁, if_pos hp] at e ⊢
      exact e.symm
    · have e := h1 p
      simp only [quadMonomial, hμ₂, if_pos hp] at e ⊢
      exact e.symm
    · have e := h2 p
      simp only [quadMonomial, hq₁, if_pos hp] at e ⊢
      exact e.symm
    · have e := h3 p
      simp only [quadMonomial, hq₁₂, if_pos hp] at e ⊢
      exact e.symm
    · have e := h4 p
      simp only [quadMonomial, hq₂, if_pos hp] at e ⊢
      exact e.symm
  · 
    
    intro p hp
    rw [hGlaw p]
    simp only [hμ₁, hμ₂, hq₁, hq₁₂, hq₂, if_pos hp, hTdef]
  · 
    intro p hp
    have hmap : Q.map (fun ω => (G p ω).1) = (Q.map (G p)).map Prod.fst := by
      rw [Measure.map_map measurable_fst (hGm p)]
      rfl
    rw [hmap, hGlaw p, map_fst_gaussianPairLaw (hpsd p).1 (hpsd p).2.1 (hpsd p).2.2]
    simp only [hμ₁, hq₁, if_pos hp, matchingVar, hTdef]
  · 
    intro p hp
    have hmap : Q.map (fun ω => (G p ω).2) = (Q.map (G p)).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hGm p)]
      rfl
    rw [hmap, hGlaw p, map_snd_gaussianPairLaw (hpsd p).1 (hpsd p).2.1 (hpsd p).2.2]
    simp only [hμ₂, hq₂, if_pos hp, matchingVar, hTdef]
  · 
    
    intro B hBS
    rw [map_sum_eq_gaussianPairLaw hGm hGi hGlaw (fun p => (hpsd p).1) (fun p => (hpsd p).2.1)
      (fun p => (hpsd p).2.2) B]
    have hmean₁ : ∑ p ∈ B, μ₁ p = blockMeanAdd₂ X μ y s₁ s₂ v B := by
      rw [blockMeanAdd₂]
      exact Finset.sum_congr rfl fun p hp => by simp only [hμ₁, if_pos (hBS hp), hTdef]
    have hmean₂ : ∑ p ∈ B, μ₂ p = blockMeanAdd₂ X μ y s₁ s₂ w B := by
      rw [blockMeanAdd₂]
      exact Finset.sum_congr rfl fun p hp => by simp only [hμ₂, if_pos (hBS hp), hTdef]
    have hvar₁ : ∑ p ∈ B, (q₁ p - μ₁ p ^ 2)
        = ((blockMatchedVarAdd₂ X μ y s₁ s₂ v B : ℝ≥0) : ℝ) := by
      rw [coe_blockMatchedVarAdd₂ hX y hs₁ hs₂ (hBS.trans hS)
        (fun p hp => hv p (hBS hp))]
      exact Finset.sum_congr rfl fun p hp =>
        by simp only [hμ₁, hq₁, if_pos (hBS hp), hTdef]
    have hvar₂ : ∑ p ∈ B, (q₂ p - μ₂ p ^ 2)
        = ((blockMatchedVarAdd₂ X μ y s₁ s₂ w B : ℝ≥0) : ℝ) := by
      rw [coe_blockMatchedVarAdd₂ hX y hs₁ hs₂ (hBS.trans hS)
        (fun p hp => hw p (hBS hp))]
      exact Finset.sum_congr rfl fun p hp =>
        by simp only [hμ₂, hq₂, if_pos (hBS hp), hTdef]
    have hcov : ∑ p ∈ B, (q₁₂ p - μ₁ p * μ₂ p) = blockMatchedCovAdd X μ y s₁ s₂ v w B := by
      rw [blockMatchedCovAdd]
      exact Finset.sum_congr rfl fun p hp =>
        by simp only [hμ₁, hμ₂, hq₁₂, if_pos (hBS hp), hTdef]
    rw [hmean₁, hmean₂, hvar₁, hvar₂, hcov]

lemma abs_integral_localLogAdd_tiltedMeasure₂_le' (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)|
      ≤ 18 / 5 * ‖w‖ := by
  have h := abs_integral_localLogAdd_tiltedMeasure₂_le hX y hs₁ hs₂ hp hA hw
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hA0 : (0 : ℝ) ≤ ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ := by positivity
  nlinarith [h, mul_nonneg (by linarith :
      (0 : ℝ) ≤ 1 / 2 - (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖)) hw0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 5 - ‖w‖) hw0]

theorem integral_localLogAdd_sq_tiltedMeasure₂_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      ≤ (11 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ hp
    (integrable_localLogAdd_mul_tilted_pair (norm_prime_cpow_neg_lt_one p.2 hs₁)
      (norm_prime_cpow_neg_lt_one p.2 hs₂) hw hw)]
  exact integral_localLogAdd_mul_self_tilted_pair_le (norm_prime_cpow_neg_lt_one p.2 hs₁)
    (norm_prime_cpow_neg_lt_one p.2 hs₂) hw

theorem integral_abs_localLogAdd_cube_tiltedMeasure₂_le (hX : IsRademacherPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, |localLogAdd w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ hp
    (g := fun z => |localLogAdd w z| ^ 3)
    (integrable_abs_cube_localLogAdd_tilted_pair (norm_prime_cpow_neg_lt_one p.2 hs₁)
      (norm_prime_cpow_neg_lt_one p.2 hs₂) hw)]
  exact integral_abs_localLogAdd_cube_tilted_pair_le (norm_prime_cpow_neg_lt_one p.2 hs₁)
    (norm_prime_cpow_neg_lt_one p.2 hs₂) hw

theorem integral_abs_cube_matching_localLogAdd_tiltedMeasure₂_le {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : Ω' → ℝ} (hX : IsRademacherPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      (matchingVar
        (∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
        (∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)))) :
    ∫ ω, |Y ω| ^ 3 ∂Q
      ≤ 4 * (absMomentConst 3 * (11 / 5 : ℝ) ^ 3 + (18 / 5 : ℝ) ^ 3) * ‖w‖ ^ 3 := by
  set T := tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ with hT
  set m₁ : ℝ := ∫ ω, localLogAdd w (X (p : ℕ) ω) ∂T with hm₁
  set m₂ : ℝ := ∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω) ∂T with hm₂
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have hcs : m₁ ^ 2 ≤ m₂ :=
    sq_integral_localLogAdd_le_integral_mul_self₂ hX y hs₁ hs₂ hp hw
  have hmean : |m₁| ≤ 18 / 5 * ‖w‖ :=
    abs_integral_localLogAdd_tiltedMeasure₂_le' hX y hs₁ hs₂ hp hA hw
  have hmean₃ : |m₁| ^ 3 ≤ (18 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    calc |m₁| ^ 3 ≤ (18 / 5 * ‖w‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg m₁) hmean 3
      _ = (18 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  have hsq : m₂ ≤ (11 / 5 * ‖w‖) ^ 2 := by
    calc m₂ ≤ (11 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 :=
          integral_localLogAdd_sq_tiltedMeasure₂_le hX y hs₁ hs₂ hp hw
      _ = (11 / 5 * ‖w‖) ^ 2 := by ring
  have hroot : √m₂ ≤ 11 / 5 * ‖w‖ := by
    refine le_trans (Real.sqrt_le_sqrt hsq) ?_
    rw [Real.sqrt_sq (by positivity)]
  have hroot₃ : √m₂ ^ 3 ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    calc √m₂ ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3
      _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  refine le_trans (integral_abs_cube_of_hasLaw_matching hYm hcs hlaw) ?_
  have hc := absMomentConst_nonneg 3
  nlinarith [hroot₃, hmean₃]

theorem third_moment_pair_add_matching_leAdd {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Y : Ω' → ℝ} (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      (matchingVar
        (∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
        (∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ)))) :
    (∫ ω, |localLogAdd w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      + ∫ ω, |Y ω| ^ 3 ∂Q
      ≤ ((11 / 5 : ℝ) ^ 3
          + 4 * (absMomentConst 3 * (11 / 5 : ℝ) ^ 3 + (18 / 5 : ℝ) ^ 3)) * ‖w‖ ^ 3 := by
  have hξ := integral_abs_localLogAdd_cube_tiltedMeasure₂_le hX y hs₁ hs₂ hp hw
  have hG := integral_abs_cube_matching_localLogAdd_tiltedMeasure₂_le hX y hs₁ hs₂ hp hA hw hYm
    hlaw
  nlinarith [hξ, hG]

theorem exists_blockMatchedVarAdd₂_concrete_top :
    ∃ Tsh > 0,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsRademacherPrimeValues X μ →
      ∀ (θ σ η : ℝ) (m y : ℕ) (s₁ s₂ u : ℂ) (w : Nat.Primes → ℂ),
      0 < s₁.re → 0 < s₂.re → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ → u.re = 1 / 2 + σ →
      (9 : ℝ) ≤ (m : ℝ) + θ → 0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * u.im → (2 * u.im) ^ 2 ≤ Real.exp ((m : ℝ) + θ) →
      Tsh ≤ 2 * u.im * Real.exp ((m : ℝ) + θ) →
      (∀ p ∈ primeBlockSub θ m, w p = ((p : ℕ) : ℂ) ^ (-u)) →
      primeBlockSub θ m ⊆ primesBelowSub y →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9 := by
  obtain ⟨Tsh, hTsh0, hbr⟩ := exists_sum_re_cpow_neg_sq_primeBlockSub_bounds
  refine ⟨Tsh, hTsh0, ?_⟩
  intro Ω _ X μ hX θ σ η m y s₁ s₂ u w hs₁ hs₂ hre₁ hre₂ hu hmθ hθ hη hη' hσ hτ hτ2 hTsh hwv hB
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := by linarith
  have hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p hp => by
    rw [hwv p hp]
    exact norm_sq_prime_cpow_neg p hu
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp => by
    rw [hwv p hp]
    exact norm_prime_cpow_le_fifth hm3 hu hσ1 hp
  
  have heq : ∀ t : ℂ, t.re = 1 / 2 + σ → ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-t)‖ = ‖w p‖ := by
    intro t ht p hp
    have h : ‖((p : ℕ) : ℂ) ^ (-t)‖ ^ 2 = ‖w p‖ ^ 2 := by
      rw [norm_sq_prime_cpow_neg p ht, hwn p hp]
    rw [← Real.sqrt_sq (norm_nonneg (((p : ℕ) : ℂ) ^ (-t))), h,
      Real.sqrt_sq (norm_nonneg (w p))]
  have hA : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2 := fun p hp => by
    rw [heq s₁ hre₁ p hp, heq s₂ hre₂ p hp]
    linarith [hw5 p hp]
  
  have hcube := sum_norm_cube_primeBlockSub_le_of_nine hmθ hσ1 hwn
  have hterm : ∀ p ∈ primeBlockSub θ m,
      8 * ‖w p‖ ^ 3
          + 36 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2 * ‖w p‖ ^ 2
        ≤ 37 * ‖w p‖ ^ 3 := fun p hp => by
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    rw [heq s₁ hre₁ p hp, heq s₂ hre₂ p hp]
    nlinarith [pow_nonneg h0 3,
      mul_nonneg (pow_nonneg h0 3) (by linarith [hw5 p hp] : (0 : ℝ) ≤ 1 / 5 - ‖w p‖)]
  have herr : (∑ p ∈ primeBlockSub θ m,
      (8 * ‖w p‖ ^ 3
        + 36 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2 * ‖w p‖ ^ 2))
      ≤ 37 / 1000 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    linarith
  
  have hsum : (∑ p ∈ primeBlockSub θ m, (w p).re ^ 2)
      = ∑ p ∈ primeBlockSub θ m, ((((p : ℕ) : ℂ)) ^ (-u)).re ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [hwv p hp]
  obtain ⟨hlo, hhi⟩ := hbr θ σ η m u hu hmθ hθ hη hη' hσ hτ hτ2 hTsh
  have hgap := abs_blockMatchedVarAdd₂_sub_le hX y hs₁ hs₂ hB hA hw5
  rw [abs_le] at hgap
  rw [hsum] at hgap
  constructor <;> linarith [hgap.1, hgap.2]

set_option maxHeartbeats 1700000 in

theorem abs_blockMeanAdd₂_le (hX : IsRademacherPrimeValues X μ) {s₁ s₂ : ℂ} {θ σ η : ℝ}
    {m n y : ℕ} {w : Nat.Primes → ℂ} (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hy : blockCutoff θ n ≤ y) (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    |blockMeanAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m)|
      ≤ 5 * (Real.exp (2 * η) * (1 + 60 / Real.log (blockScale θ (m + 1)))) := by
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := le_trans hσ hη1
  have hs₁ : 0 < s₁.re := re_pos_of_block hmθ hre₁ hσ1
  have hs₂ : 0 < s₂.re := re_pos_of_block hmθ hre₂ hσ1
  have hB := primeBlockSub_subset_primesBelowSub_of_le hmn hy
  have hκ0 : (0 : ℝ) < blockWeightSize θ m := blockWeightSize_pos θ m
  have hκ : blockWeightSize θ m ≤ 1 / 1000 := blockWeightSize_le hmθ
  
  have haw : ∀ t : ℂ, t.re = 1 / 2 + σ → ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-t)‖ = ‖w p‖ := by
    intro t ht p hp
    have h : ‖((p : ℕ) : ℂ) ^ (-t)‖ ^ 2 = ‖w p‖ ^ 2 := by
      rw [norm_sq_prime_cpow_neg p ht, hwn p hp]
    rw [← Real.sqrt_sq (norm_nonneg (((p : ℕ) : ℂ) ^ (-t))), h,
      Real.sqrt_sq (norm_nonneg (w p))]
  have hwκ : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ blockWeightSize θ m := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ1 hp (hwn p hp)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp =>
    le_trans (hwκ p hp) (by linarith)
  have hA : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2 := fun p hp => by
    rw [haw s₁ hre₁ p hp, haw s₂ hre₂ p hp]
    linarith [hw5 p hp]
  
  have hblk := abs_sum_rpow_primeBlockSub_sub_one_le θ σ η m hmθ hη0 hσ
  set S : ℝ := ∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hSdef
  set L : ℝ := Real.log (blockScale θ (m + 1)) with hLdef
  have hL0 : (0 : ℝ) < L := by
    rw [hLdef, log_blockScale]
    exact Real.exp_pos _
  have hS0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (by positivity) _
  have hSle : S ≤ Real.exp (2 * η) * (1 + 60 / L) := by
    rw [abs_le] at hblk
    have h60 : (0 : ℝ) ≤ 60 / L := by positivity
    nlinarith [hblk.2, Real.exp_pos (2 * η)]
  
  have hmain : |∑ p ∈ primeBlockSub θ m,
      (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * (w p).re
        - ((w p) ^ 2).re / 2)| ≤ 9 / 2 * S := by
    rw [hSdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    have hre : |(((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re| ≤ 2 * ‖w p‖ := by
      have e₁ := haw s₁ hre₁ p hp
      have e₂ := haw s₂ hre₂ p hp
      refine (abs_add_le _ _).trans ?_
      linarith [Complex.abs_re_le_norm (((p : ℕ) : ℂ) ^ (-s₁)),
        Complex.abs_re_le_norm (((p : ℕ) : ℂ) ^ (-s₂))]
    have hwre : |(w p).re| ≤ ‖w p‖ := Complex.abs_re_le_norm _
    have hsq : |((w p) ^ 2).re| ≤ ‖w p‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
    have h1 : |2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * (w p).re|
        ≤ 4 * ‖w p‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re),
        abs_nonneg (w p).re]
    have h2 : |((w p) ^ 2).re / 2| ≤ ‖w p‖ ^ 2 / 2 := by
      rw [abs_div, abs_two]
      linarith
    rw [← hwn p hp]
    exact (abs_sub _ _).trans (by linarith)
  
  have herr : (∑ p ∈ primeBlockSub θ m,
      (36 * ‖w p‖ ^ 3
        + 6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖))
      ≤ 37 / 1000 * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    have hk1 : ‖w p‖ ≤ 1 / 1000 := le_trans (hwκ p hp) hκ
    rw [haw s₁ hre₁ p hp, haw s₂ hre₂ p hp, ← hwn p hp]
    nlinarith [mul_nonneg (pow_nonneg h0 2) (by linarith : (0 : ℝ) ≤ 1 / 1000 - ‖w p‖),
      mul_nonneg (pow_nonneg h0 3) (by linarith : (0 : ℝ) ≤ 1 / 1000 - ‖w p‖),
      pow_nonneg h0 2, pow_nonneg h0 3]
  have hgap := abs_blockMeanAdd₂_sub_sum_le hX y hs₁ hs₂ hB hA hw5
  rw [abs_le] at hgap hmain ⊢
  have hpos : (0 : ℝ) < Real.exp (2 * η) * (1 + 60 / L) := by
    have h60 : (0 : ℝ) < 60 / L := by positivity
    have := Real.exp_pos (2 * η)
    nlinarith
  constructor <;> nlinarith [hgap.1, hgap.2, hmain.1, hmain.2, hSle, hS0, herr]

theorem blockQAdd₂_le_measure (hX : IsRademacherPrimeValues X μ) {θ σ η : ℝ} {m n y : ℕ}
    {s₁ s₂ : ℂ} {v w : Nat.Primes → ℂ} {M : ℝ}
    (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n) (hy : blockCutoff θ n ≤ y)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hvn : ∀ p ∈ primeBlockSub θ m, ‖v p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hV₁l : 1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m) : ℝ≥0) : ℝ))
    (hV₁u : 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hV₂l : 1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ))
    (hV₂u : 2 * ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hcov : |blockMatchedCovAdd X μ y s₁ s₂ v w (primeBlockSub θ m)| ≤ 1 / 100)
    (henv : M + 5 * (Real.exp (2 * η) * (1 + 60 / Real.log (blockScale θ (m + 1))))
          + blockWindow m
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1))) + 2) :
    ∀ c d : ℝ, |c| ≤ M → |d| ≤ M →
      blockQ₂ θ m ≤ (gaussianPairLaw
          (blockMeanAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m))
          (blockMeanAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m))
          ((blockMatchedVarAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m) : ℝ≥0) : ℝ)
          ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ)
          (blockMatchedCovAdd X μ y s₁ s₂ v w (primeBlockSub θ m))
          (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m))).toReal := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hV₁16 : (1 : ℝ) / 16
      ≤ ((blockMatchedVarAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  have hV₂16 : (1 : ℝ) / 16
      ≤ ((blockMatchedVarAdd₂ X μ y s₁ s₂ w (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  have hV₁pos : (0 : ℝ)
      < ((blockMatchedVarAdd₂ X μ y s₁ s₂ v (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  obtain ⟨hslope, hcs⟩ := abs_pairSlope_le_and_cs_of_abs_le hV₁16 hV₂16 hcov
  obtain ⟨hRl, hRu⟩ := pairResidVar_bracket hV₁pos hV₂l hV₂u hcs
  
  have hd₁ := abs_blockMeanAdd₂_le hX hm3 hmn hy hre₁ hre₂ hη0 hη1 hσ hvn
  have hd₂ := abs_blockMeanAdd₂_le hX hm3 hmn hy hre₁ hre₂ hη0 hη1 hσ hwn
  
  have hh := blockWindow_pos m
  have hh1 : blockWindow m ≤ 1 := by
    rw [blockWindow]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_le_one (by positivity)]
    nlinarith
  have hx : (1 : ℝ) ≤ blockScale θ (m + 1) := by
    rw [blockScale]
    exact Real.one_le_exp (Real.exp_pos _).le
  intro c d hc hd
  rw [blockQ₂]
  exact le_toReal_measure_box_gaussianPairLaw_envelope hV₁l hV₁u hRl hRu hslope hh hh1 hx
    (by linarith) (by linarith) (hthr_of_fourteen_le hmθ) (hthr₂_of_fourteen_le hmθ)

theorem sum_third_moment_pair_blockAdd_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {G : Nat.Primes → Ω' → ℝ × ℝ} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m y : ℕ}
    {s₁ s₂ : ℂ} (hy : primeBlockSub θ m ⊆ primesBelowSub y)
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hGm : ∀ p, Measurable (G p))
    (hlaw₁ : ∀ p ∈ primeBlockSub θ m, Q.map (fun ω => (G p ω).1) = gaussianReal
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
          y s₁ s₂ μ))
      (matchingVar
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ))
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
            * localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ))))
    (hlaw₂ : ∀ p ∈ primeBlockSub θ m, Q.map (fun ω => (G p ω).2) = gaussianReal
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
          y s₁ s₂ μ))
      (matchingVar
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ))
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
            * localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ)))) :
    ∑ p ∈ primeBlockSub θ m,
        ((∫ ω, |localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)| ^ 3
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
              y s₁ s₂ μ))
          + (∫ ω, |localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)| ^ 3
            ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
              y s₁ s₂ μ))
          + (∫ ω, |(G p ω).1| ^ 3 ∂Q) + ∫ ω, |(G p ω).2| ^ 3 ∂Q)
      ≤ blockTAdd₂ θ m := by
  have hs₁ : 0 < s₁.re := re_pos_of_block hmθ hre₁ hσ
  have hs₂ : 0 < s₂.re := re_pos_of_block hmθ hre₂ hσ
  have hκ := blockWeightSize_le hmθ
  
  have hsmall : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ = ‖((p : ℕ) : ℂ) ^ (-s₂)‖
        ∧ ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ 1 / 1000 := by
    intro p hp
    have h₁ := norm_sq_prime_cpow_neg p hre₁
    have h₂ := norm_sq_prime_cpow_neg p hre₂
    have heq : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ = ‖((p : ℕ) : ℂ) ^ (-s₂)‖ := by
      have h : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 = ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2 := by rw [h₁, h₂]
      calc ‖((p : ℕ) : ℂ) ^ (-s₁)‖
          = Real.sqrt (‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2) := by rw [h]
        _ = ‖((p : ℕ) : ℂ) ^ (-s₂)‖ := Real.sqrt_sq (norm_nonneg _)
    have hb : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ blockWeightSize θ m :=
      norm_le_of_mem_primeBlockSub hσ hp h₁
    exact ⟨heq, by linarith⟩
  have hA : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2 := by
    intro p hp
    obtain ⟨heq, hle⟩ := hsmall p hp
    rw [← heq]; linarith
  
  have hper : ∀ p ∈ primeBlockSub θ m,
      ((∫ ω, |localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)| ^ 3
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ))
        + (∫ ω, |localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)| ^ 3
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            y s₁ s₂ μ))
        + (∫ ω, |(G p ω).1| ^ 3 ∂Q) + ∫ ω, |(G p ω).2| ^ 3 ∂Q)
      ≤ blockThirdConstAdd₂ * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 := by
    intro p hp
    obtain ⟨heq, hle⟩ := hsmall p hp
    have hv5 : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ 1 / 5 := by linarith
    have hw5 : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5 := by rw [← heq]; linarith
    have h₁ := third_moment_pair_add_matching_leAdd hX y hs₁ hs₂ (hy hp)
      (hA p hp) hv5 ((hGm p).fst) (hlaw₁ p hp)
    have h₂ := third_moment_pair_add_matching_leAdd hX y hs₁ hs₂ (hy hp)
      (hA p hp) hw5 ((hGm p).snd) (hlaw₂ p hp)
    rw [← heq] at h₂
    rw [blockThirdConstAdd₂]
    linarith
  refine le_trans (Finset.sum_le_sum hper) ?_
  rw [← Finset.mul_sum, blockTAdd₂]
  refine mul_le_mul_of_nonneg_left ?_ blockThirdConstAdd₂_pos.le
  exact sum_norm_cube_primeBlockSub_le hmθ hσ fun p _ => norm_sq_prime_cpow_neg p hre₁

lemma integrable_windowLindebergBound_localLogAdd_tiltedMeasure₂
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {v w : ℂ} (hv : ‖v‖ ≤ 1 / 5)
    (hw : ‖w‖ ≤ 1 / 5) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ω => windowLindebergBound δ
        (localLogAdd v (X (p : ℕ) ω), localLogAdd w (X (p : ℕ) ω)))
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  refine integrable_comp_tiltedMeasure₂_of_bounded_rademacher hX y hs₁ hs₂ hp
    (g := fun z => windowLindebergBound δ (localLogAdd v z, localLogAdd w z))
    ((measurable_windowLindebergBound δ).comp
      ((measurable_localLogAdd v).prodMk (measurable_localLogAdd w)))
    (C := 900 / δ ^ 3 * (22 / 25) ^ 3) ?_
  intro z hz
  have hbv := abs_localLogAdd_le_of_norm_le hz hv
  have hbw := abs_localLogAdd_le_of_norm_le hz hw
  have hnn : (0 : ℝ) ≤ windowLindebergBound δ (localLogAdd v z, localLogAdd w z) := by
    rw [windowLindebergBound, lindebergBound]
    have h₃ : (0 : ℝ) < δ ^ 3 := by positivity
    positivity
  have hle := windowLindebergBound_le hδ (localLogAdd v z, localLogAdd w z)
  have hcube : (|localLogAdd v z| + |localLogAdd w z|) ^ 3 ≤ (22 / 25 : ℝ) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith [hbv, hbw, hv, hw, norm_nonneg v, norm_nonneg w]
  have hcoef : (0 : ℝ) ≤ 900 / δ ^ 3 := by positivity
  rw [abs_of_nonneg hnn]
  calc windowLindebergBound δ (localLogAdd v z, localLogAdd w z)
      ≤ 900 / δ ^ 3 * (|localLogAdd v z| + |localLogAdd w z|) ^ 3 := hle
    _ ≤ 900 / δ ^ 3 * (22 / 25 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube hcoef

lemma integrable_quadMonomial_localLogAdd_tiltedMeasure₂ (hX : IsRademacherPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) {v w : ℂ} (hv : ‖v‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5) (j : Fin 5) :
    Integrable (fun ω => quadMonomial j
        (localLogAdd v (X (p : ℕ) ω), localLogAdd w (X (p : ℕ) ω)))
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  fin_cases j <;> simp only [quadMonomial]
  · exact integrable_localLogAdd_tiltedMeasure₂ hX y hs₁ hs₂ hp hv
  · exact integrable_localLogAdd_tiltedMeasure₂ hX y hs₁ hs₂ hp hw
  · exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hv hv
  · exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hv hw
  · exact integrable_localLogAdd_mul_tiltedMeasure₂ hX y hs₁ hs₂ hp hw hw

lemma blockEnvelopeNoiseAdd₂_le {θ : ℝ} (hθ : (125 : ℝ) ≤ θ) (m : ℕ) :
    5 * (Real.exp 2 * (1 + 60 / Real.log (blockScale θ (m + 1)))) ≤ 38 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hL : (7000 : ℝ) ≤ Real.log (blockScale θ (m + 1)) := by
    rw [log_blockScale]
    calc (7000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 9
      _ = Real.exp ((9 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) < Real.log (blockScale θ (m + 1)) := by linarith
  have hdiv : (60 : ℝ) / Real.log (blockScale θ (m + 1)) ≤ 0.0086 := by
    rw [div_le_iff₀ hL0]; linarith
  have hdiv0 : (0 : ℝ) ≤ 60 / Real.log (blockScale θ (m + 1)) := by positivity
  have he2 : Real.exp 2 ≤ 7.39 := by
    have hrw : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hrw]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have he20 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  nlinarith [he2, he20, hdiv, hdiv0]

theorem box_comparison_blockAdd_of_family {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {G : Nat.Primes → Ω' → ℝ × ℝ}
    (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m n : ℕ} {s₁ s₂ : ℂ} {M : ℝ}
    {S : Finset Nat.Primes} (hθ : (125 : ℝ) ≤ θ) (hmn : m ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hV₁l : 1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ))
    (hV₁u : 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hV₂l : 1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ))
    (hV₂u : 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hcovm : |blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ m)| ≤ 1 / 100)
    (henvm : M + blockWindow m + 36
      ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1))))
    (hBS : primeBlockSub θ m ⊆ S) (hSsub : S ⊆ primesBelowSub (blockCutoff θ n))
    (hvS : ∀ p ∈ S, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ 1 / 5)
    (hwS : ∀ p ∈ S, ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    (hGm : ∀ p, Measurable (G p)) (hGi : iIndepFun G Q)
    (hmom : ∀ p ∈ S, ∀ j : Fin 5, (∫ ω, quadMonomial j
        (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
          localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)) = ∫ ω, quadMonomial j (G p ω) ∂Q)
    (hpair : ∀ p ∈ S, Q.map (G p) = gaussianPairLaw
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
      ((∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          * localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
        - (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)) ^ 2)
      ((∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          * localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
        - (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)) ^ 2)
      ((∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          * localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
        - (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
          * ∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)))
    (hmarg₁ : ∀ p ∈ S, Q.map (fun ω => (G p ω).1) = gaussianReal
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
      (matchingVar (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          * localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))))
    (hmarg₂ : ∀ p ∈ S, Q.map (fun ω => (G p ω).2) = gaussianReal
      (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
      (matchingVar (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))
        (∫ ω, localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          * localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ))))
    (hlawsum : Q.map (fun ω => ((∑ p ∈ primeBlockSub θ m, (G p ω).1),
        ∑ p ∈ primeBlockSub θ m, (G p ω).2))
      = gaussianPairLaw
          (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m))
          (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m))
          ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
          ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
          (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
            (primeBlockSub θ m))) :
    ∀ c d : ℝ, |c| ≤ M → |d| ≤ M →
      (1 - blockEps θ m)
            * (Q ((fun ω => ((∑ p ∈ primeBlockSub θ m, (G p ω).1),
                ∑ p ∈ primeBlockSub θ m, (G p ω).2))
              ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
          ≤ ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)
              ((fun ω => ((∑ p ∈ primeBlockSub θ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)),
                  ∑ p ∈ primeBlockSub θ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
                ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
        ∧ ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
            (blockCutoff θ n) s₁ s₂ μ)
              ((fun ω => ((∑ p ∈ primeBlockSub θ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω)),
                  ∑ p ∈ primeBlockSub θ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
                ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
          ≤ (1 + blockEps θ m)
            * (Q ((fun ω => ((∑ p ∈ primeBlockSub θ m, (G p ω).1),
                ∑ p ∈ primeBlockSub θ m, (G p ω).2))
              ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal := by
  have hmθ : (14 : ℝ) ≤ (m : ℝ) + θ := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hs₁ : 0 < s₁.re := re_pos_of_block hm3 hre₁ hσ
  have hs₂ : 0 < s₂.re := re_pos_of_block hm3 hre₂ hσ
  have hB : primeBlockSub θ m ⊆ primesBelowSub (blockCutoff θ n) := hBS.trans hSsub
  have hpsd := fun (p : Nat.Primes) (hp : p ∈ primeBlockSub θ m) =>
    psd_of_tiltedMeasure₂_moments_rademacher hX (blockCutoff θ n) hs₁ hs₂ (hB hp)
      (hvS p (hBS hp)) (hwS p (hBS hp)) rfl rfl rfl rfl rfl
  have hlogpos : (0 : ℝ) < Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact Real.exp_pos _
  have hδ : (0 : ℝ) < blockTAdd₂ θ m ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (blockTAdd₂_pos hlogpos) _
  have hmG : ∀ p ∈ primeBlockSub θ m, ∀ j : Fin 5,
      Integrable (fun ω => quadMonomial j (G p ω)) Q := by
    intro p hp j
    have hint : Integrable (fun z : ℝ × ℝ => quadMonomial j z) (Q.map (G p)) := by
      rw [hpair p (hBS hp)]
      exact integrable_quadMonomial_gaussianPairLaw (hpsd p hp).1 (hpsd p hp).2.1
        (hpsd p hp).2.2 j
    exact (integrable_map_measure
      ((measurable_quadMonomial j).aestronglyMeasurable) (hGm p).aemeasurable).1 hint
  have hLG : ∀ p ∈ primeBlockSub θ m,
      Integrable (fun ω => windowLindebergBound (blockTAdd₂ θ m ^ (1 / 4 : ℝ)) (G p ω)) Q := by
    intro p hp
    have hint : Integrable
        (fun z : ℝ × ℝ => windowLindebergBound (blockTAdd₂ θ m ^ (1 / 4 : ℝ)) z)
        (Q.map (G p)) := by
      rw [hpair p (hBS hp)]
      exact integrable_windowLindebergBound_gaussianPairLaw (hpsd p hp).1 (hpsd p hp).2.1
        (hpsd p hp).2.2 hδ
    exact (integrable_map_measure
      ((measurable_windowLindebergBound _).aestronglyMeasurable)
      (hGm p).aemeasurable).1 hint
  have hG₁ : ∀ p ∈ primeBlockSub θ m, Integrable (fun ω => |(G p ω).1| ^ 3) Q := by
    intro p hp
    have hint : Integrable (fun z : ℝ × ℝ => |z.1| ^ 3) (Q.map (G p)) := by
      rw [hpair p (hBS hp)]
      exact integrable_abs_cube_fst_gaussianPairLaw (hpsd p hp).1 (hpsd p hp).2.1
        (hpsd p hp).2.2
    exact (integrable_map_measure (by fun_prop) (hGm p).aemeasurable).1 hint
  have hG₂ : ∀ p ∈ primeBlockSub θ m, Integrable (fun ω => |(G p ω).2| ^ 3) Q := by
    intro p hp
    have hint : Integrable (fun z : ℝ × ℝ => |z.2| ^ 3) (Q.map (G p)) := by
      rw [hpair p (hBS hp)]
      exact integrable_abs_cube_snd_gaussianPairLaw (hpsd p hp).1 (hpsd p hp).2.1
        (hpsd p hp).2.2
    exact (integrable_map_measure (by fun_prop) (hGm p).aemeasurable).1 hint
  
  have hV₁16 : (1 : ℝ) / 16
      ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  have hV₂16 : (1 : ℝ) / 16
      ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  obtain ⟨-, hcs⟩ := abs_pairSlope_le_and_cs_of_abs_le hV₁16 hV₂16 hcovm
  have hNm : Measurable (fun ω => ((∑ p ∈ primeBlockSub θ m, (G p ω).1),
      ∑ p ∈ primeBlockSub θ m, (G p ω).2)) :=
    (Finset.measurable_sum _ fun p _ => (hGm p).fst).prodMk
      (Finset.measurable_sum _ fun p _ => (hGm p).snd)
  have hqlow : ∀ c' d' : ℝ, |c'| ≤ M → |d'| ≤ M →
      blockQ₂ θ m ≤ (Q ((fun ω => ((∑ p ∈ primeBlockSub θ m, (G p ω).1),
        ∑ p ∈ primeBlockSub θ m, (G p ω).2))
          ⁻¹' (Set.Ioc c' (c' + blockWindow m)
            ×ˢ Set.Ioc d' (d' + blockWindow m)))).toReal := by
    intro c' d' hc' hd'
    rw [← Measure.map_apply hNm (measurableSet_Ioc.prod measurableSet_Ioc), hlawsum]
    refine blockQAdd₂_le_measure hX hmθ hmn (le_refl (blockCutoff θ n)) hre₁ hre₂
      zero_le_one le_rfl hσ (fun p _ => norm_sq_prime_cpow_neg p hre₁)
      (fun p _ => norm_sq_prime_cpow_neg p hre₂) hV₁l hV₁u hV₂l hV₂u hcovm ?_ c' d' hc' hd'
    have hnoise := blockEnvelopeNoiseAdd₂_le hθ m
    rw [show (2 : ℝ) * 1 = 2 by norm_num]
    linarith
  have hPprob := isProbabilityMeasure_tiltedMeasure₂_rademacher hX (blockCutoff θ n) hs₁ hs₂
  intro c d hc hd
  exact le_measure_box_of_gaussian_pair_of_third_moment
    (ξ := fun p ω => (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
      localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
    (t := primeBlockSub θ m) (T := blockTAdd₂ θ m) (w := blockWindow m) (M := M)
    (ε := blockEps θ m) (q := blockQ₂ θ m)
    (fun p => ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)).prodMk
      ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)))
    hGm
    ((iIndepFun_tiltedMeasure₂_rademacher hX (blockCutoff θ n) hs₁ hs₂).comp
      (fun p z => (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) z,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) z))
      fun p => (measurable_localLogAdd _).prodMk (measurable_localLogAdd _))
    hGi (blockTAdd₂_pos hlogpos)
    (fun p hp => integrable_quadMonomial_localLogAdd_tiltedMeasure₂ hX _ hs₁ hs₂ (hB hp)
      (hvS p (hBS hp)) (hwS p (hBS hp)))
    hmG (fun p hp => hmom p (hBS hp))
    (fun p hp => integrable_windowLindebergBound_localLogAdd_tiltedMeasure₂ hX _ hs₁ hs₂
      (hB hp) (hvS p (hBS hp)) (hwS p (hBS hp)) hδ)
    hLG
    (fun p hp => integrable_abs_cube_localLogAdd_tiltedMeasure₂ hX _ hs₁ hs₂ (hB hp)
      (hvS p (hBS hp)))
    (fun p hp => integrable_abs_cube_localLogAdd_tiltedMeasure₂ hX _ hs₁ hs₂ (hB hp)
      (hwS p (hBS hp)))
    hG₁ hG₂
    (sum_third_moment_pair_blockAdd_le hX hB hm3 hre₁ hre₂ hσ hGm
      (fun p hp => hmarg₁ p (hBS hp)) (fun p hp => hmarg₂ p (hBS hp)))
    
    hlawsum (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (by nlinarith [hcs, hV₁16, hV₂16])
    (by simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith)
    (by simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith)
    (blockQ₂_pos θ m) hqlow
    (blockNumAdd₂_le (θ := θ) (m := m) hmθ (by linarith) hV₁16 hV₂16)
    c d hc hd

theorem iIndepFun_blockSumPairAdd_tiltedMeasure₂ (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) (θ : ℝ) :
    iIndepFun (fun m ω => ∑ p ∈ primeBlockSub θ m,
        (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
          localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) :=
  iIndepFun_finsetSum_of_pairwiseDisjoint
    (fun (p : Nat.Primes) =>
      ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)).prodMk
        ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)))
    ((iIndepFun_tiltedMeasure₂_rademacher hX y hs₁ hs₂).comp
      (fun (p : Nat.Primes) (z : ℂ) => (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) z,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) z))
      fun (_ : Nat.Primes) => (measurable_localLogAdd _).prodMk (measurable_localLogAdd _))
    (pairwise_disjoint_primeBlockSub θ)

theorem exists_isBoxComparison_rademacher_of_range (hX : IsRademacherPrimeValues X μ)
    {θ σ : ℝ} {r n : ℕ} {s₁ s₂ : ℂ} {M : ℕ → ℝ} (hθ : (125 : ℝ) ≤ θ) (hrn : r ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale θ (r + 1)) ≤ 1)
    (hV₁ : ∀ m, m < r →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hV₂ : ∀ m, m < r →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (hcov : ∀ m, m < r → |blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ m)| ≤ 1 / 100)
    (henvc : ∀ m, m < r →
      M m + blockWindow m + 36 ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1)))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ × ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, m ≤ r → Q.map (N m) = gaussianPairLaw
        (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m))
        (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m))
        ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
        (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
          (primeBlockSub θ m))) ∧
      ∀ k, k ≤ r → IsBoxComparison
        (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
          (blockCutoff θ n) s₁ s₂ μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
          (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
            localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
        (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (r - k)
        (2 * (1 / 4)) := by
  classical
  have hσ : ∀ m, m ≤ r → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσtop
  have hm3 : ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) + θ := fun m => by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hs₁ : 0 < s₁.re := re_pos_of_block (hm3 0) hre₁ (hσ 0 (Nat.zero_le r))
  have hs₂ : 0 < s₂.re := re_pos_of_block (hm3 0) hre₂ (hσ 0 (Nat.zero_le r))

  obtain ⟨S, hSdef⟩ : ∃ S : Finset Nat.Primes,
      S = (Finset.range (r + 1)).biUnion (primeBlockSub θ) := ⟨_, rfl⟩
  have hmemS : ∀ p ∈ S, ∃ m, m ≤ r ∧ p ∈ primeBlockSub θ m := by
    intro p hp
    rw [hSdef, Finset.mem_biUnion] at hp
    obtain ⟨m, hm, hpm⟩ := hp
    exact ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), hpm⟩
  have hblockS : ∀ m, m ≤ r → primeBlockSub θ m ⊆ S := by
    intro m hm p hp
    rw [hSdef, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), hp⟩
  have hSsub : S ⊆ primesBelowSub (blockCutoff θ n) := by
    intro p hp
    obtain ⟨m, hm, hpm⟩ := hmemS p hp
    exact primeBlockSub_subset_primesBelowSub θ (hm.trans hrn) hpm
  have hvS : ∀ p ∈ S, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ 1 / 5 := by
    intro p hp
    obtain ⟨m, hm, hpm⟩ := hmemS p hp
    have hb : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ blockWeightSize θ m :=
      norm_le_of_mem_primeBlockSub (hσ m hm) hpm (norm_sq_prime_cpow_neg p hre₁)
    linarith [blockWeightSize_le (hm3 m)]
  have hwS : ∀ p ∈ S, ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5 := by
    intro p hp
    obtain ⟨m, hm, hpm⟩ := hmemS p hp
    have hb : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ blockWeightSize θ m :=
      norm_le_of_mem_primeBlockSub (hσ m hm) hpm (norm_sq_prime_cpow_neg p hre₂)
    linarith [blockWeightSize_le (hm3 m)]
  
  obtain ⟨Ω', mΩ', Q, G, hQ, hGm, hGi, hmom, hpair, hmarg₁, hmarg₂, hlawS⟩ :=
    exists_gaussian_pair_block_rademacher hX (blockCutoff θ n) hs₁ hs₂ hSsub hvS hwS
  have hPprob := isProbabilityMeasure_tiltedMeasure₂_rademacher hX (blockCutoff θ n) hs₁ hs₂
  refine ⟨Ω', mΩ', Q, fun m ω => ∑ p ∈ primeBlockSub θ m, G p ω, hQ,
    fun m => Finset.measurable_sum _ fun p _ => hGm p,
    iIndepFun_finsetSum_of_pairwiseDisjoint hGm hGi (pairwise_disjoint_primeBlockSub θ),
    fun m hm => hlawS _ (hblockS m hm), ?_⟩
  have hZi := iIndepFun_blockSumPairAdd_tiltedMeasure₂ hX (blockCutoff θ n) hs₁ hs₂ θ

  have hcmp : ∀ m, m < r → ∀ c d : ℝ, |c| ≤ M m → |d| ≤ M m →
      (1 - blockEps θ m)
            * (Q ((fun ω => ∑ p ∈ primeBlockSub θ m, G p ω)
              ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
          ≤ ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
                (blockCutoff θ n) s₁ s₂ μ)
              ((fun ω => ∑ p ∈ primeBlockSub θ m,
                  (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
                ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
        ∧ ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
                (blockCutoff θ n) s₁ s₂ μ)
              ((fun ω => ∑ p ∈ primeBlockSub θ m,
                  (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
                ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal
          ≤ (1 + blockEps θ m)
            * (Q ((fun ω => ∑ p ∈ primeBlockSub θ m, G p ω)
              ⁻¹' (Set.Ioc c (c + blockWindow m) ×ˢ Set.Ioc d (d + blockWindow m)))).toReal := by
    intro m hm c d hc hd
    have hmr : m ≤ r := le_of_lt hm
    have hmn : m ≤ n := hmr.trans hrn
    have hBS := hblockS m hmr
    have hlawsum := hlawS (primeBlockSub θ m) hBS
    rw [sum_pair_eq G (primeBlockSub θ m)] at hlawsum
    rw [sum_pair_eq G (primeBlockSub θ m),
      sum_pair_eq (fun p ω => (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
        localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) (primeBlockSub θ m)]
    exact box_comparison_blockAdd_of_family hX hθ hmn hre₁ hre₂ (hσ m hmr)
      (hV₁ m hm).1 (hV₁ m hm).2 (hV₂ m hm).1 (hV₂ m hm).2 (hcov m hm)
      (henvc m hm) hBS hSsub hvS hwS hGm hGi hmom hpair hmarg₁ hmarg₂ hlawsum c d hc hd
  intro k hkn

  exact isBoxComparison_shift_of_indep
    (Z := fun m ω => ∑ p ∈ primeBlockSub θ m,
      (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
        localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω)))
    (N := fun m ω => ∑ p ∈ primeBlockSub θ m, G p ω)
    (w := blockWindow) (M := M) (ε := blockEps θ) (E := 1 / 4) hZi
    (iIndepFun_finsetSum_of_pairwiseDisjoint hGm hGi (pairwise_disjoint_primeBlockSub θ))
    hkn (fun m _ => blockEps_nonneg θ m) (sum_blockEps_le (by linarith) r) (by norm_num) hcmp

end RMF
end HarperUnit105

/- Source: RMF.Probability.RademacherFirstMoment -/
section HarperUnit106
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma IsRademacherRMF.setIntegral_normSq_eq (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = (tiltedMeasure f y s μ A).toReal * ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ := by
  have hZ0 : (0 : ℝ) < ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ :=
    hf.integral_norm_randomEulerProduct_sq_pos y s
  have hA0 : (0 : ℝ) ≤ ∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ :=
    setIntegral_nonneg hA fun _ _ => by positivity
  rw [hf.tiltedMeasure_apply y hs hA, ENNReal.toReal_ofReal (div_nonneg hA0 hZ0.le)]
  field_simp

lemma IsRademacherRMF.integral_normSq_shiftLine_eq (hf : IsRademacherRMF f μ) (y : ℕ) {σ : ℝ}
    (t t' : ℝ) :
    (∫ ω, ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2 ∂μ)
      = ∫ ω, ‖randomEulerProduct f y (shiftLine σ t') ω‖ ^ 2 ∂μ := by
  rw [hf.integral_norm_randomEulerProduct_sq y (shiftLine σ t),
    hf.integral_norm_randomEulerProduct_sq y (shiftLine σ t')]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hppos : 0 < p := (Nat.prime_of_mem_primesBelow hp).pos
  rw [Complex.norm_natCast_cpow_of_pos hppos, Complex.norm_natCast_cpow_of_pos hppos,
    Complex.neg_re, Complex.neg_re, re_shiftLine, re_shiftLine]

lemma integrable_uncurry_indicator_normSq_rademacher {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (_hσ0 : 0 < 1 / 2 + σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2})
    {T : Set ℝ} (hTfin : volume T ≠ ⊤) :
    Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) =>
        Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω)
      (ν.prod (volume.restrict T)) := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  
  have hpt : ∀ (t : ℝ) (ω : Ω'),
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
      = ‖∏ p ∈ Nat.primesBelow y, (1 + Y p ω * ((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))‖ ^ 2 := by
    intro t ω
    congr 2
    rw [randomEulerProduct, eulerProduct_squarefreeExtension]
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hmeas' : Measurable fun q : Ω' × ℝ => Set.indicator {q : Ω' × ℝ | q.1 ∈ L q.2}
      (fun q => ‖∏ p ∈ Nat.primesBelow y,
        (1 + Y p q.1 * ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)))‖ ^ 2) q := by
    refine Measurable.indicator ?_ hSmeas
    refine (Finset.measurable_prod _ fun p hp => ?_).norm.pow_const 2
    have h1 : Measurable fun q : Ω' × ℝ => Y p q.1 :=
      (hY.measurable p (Nat.prime_of_mem_primesBelow hp)).comp measurable_fst
    have h2 : Measurable fun q : Ω' × ℝ => ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)) :=
      ((continuous_cpow_neg_shiftLine (Nat.prime_of_mem_primesBelow hp).pos σ).measurable).comp
        measurable_snd
    exact (h1.mul h2).const_add 1
  have hAEm : AEStronglyMeasurable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    refine hmeas'.aestronglyMeasurable.congr (Filter.Eventually.of_forall ?_)
    rintro ⟨ω, t⟩
    simp only [Function.uncurry_apply_pair]
    by_cases hmem : ω ∈ L t
    · rw [Set.indicator_of_mem (show (ω, t) ∈ {q : Ω' × ℝ | q.1 ∈ L q.2} from hmem),
        Set.indicator_of_mem hmem]
      exact (hpt t ω).symm
    · rw [Set.indicator_of_notMem (show (ω, t) ∉ {q : Ω' × ℝ | q.1 ∈ L q.2} from hmem),
        Set.indicator_of_notMem hmem]
  
  have hslice : ∀ t : ℝ, Integrable (fun ω => Set.indicator (L t) (g t) ω) ν := fun t =>
    ((hf'.integrable_norm_randomEulerProduct_sq y (shiftLine σ t)).indicator (hLmeas t)).congr
      (Filter.Eventually.of_forall fun ω => rfl)
  have hnn : ∀ t ω, 0 ≤ Set.indicator (L t) (g t) ω :=
    fun t ω => Set.indicator_nonneg (fun _ _ => by rw [hgdef]; positivity) ω
  have hsliceval : ∀ t : ℝ, (∫ ω, ‖Set.indicator (L t) (g t) ω‖ ∂ν) ≤ ∫ ω, g 0 ω ∂ν := by
    intro t
    have hrw : (fun ω => ‖Set.indicator (L t) (g t) ω‖) = fun ω => Set.indicator (L t) (g t) ω :=
      funext fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ω)]
    rw [hrw, integral_indicator (hLmeas t), hgdef]
    simp only
    rw [hf'.integral_normSq_shiftLine_eq y (σ := σ) 0 t]
    exact setIntegral_le_integral
      (hf'.integrable_norm_randomEulerProduct_sq y (shiftLine σ t))
      (Filter.Eventually.of_forall fun ω => by positivity)
  refine (integrable_prod_iff' hAEm).2 ⟨Filter.Eventually.of_forall hslice, ?_⟩
  refine Integrable.mono' (integrable_const (∫ ω, g 0 ω ∂ν))
    (hAEm.norm.prod_swap).integral_prod_right' ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => by
    rw [Real.norm_eq_abs]; positivity)]
  exact hsliceval t

lemma measurable_blockSumAdd_uncurry {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    (hY : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ))) (σ : ℝ)
    (B : Finset Nat.Primes) :
    Measurable fun q : Ω' × ℝ => ∑ p ∈ B,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1) := by
  refine Finset.measurable_sum _ fun p _ => ?_
  have hrw : (fun q : Ω' × ℝ =>
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1))
      = fun q : Ω' × ℝ => Real.log ‖1 + Y ((p : Nat.Primes) : ℕ) q.1
          * (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)))‖ := rfl
  rw [hrw]
  have h1 : Measurable fun q : Ω' × ℝ => Y ((p : Nat.Primes) : ℕ) q.1 :=
    (hY p).comp measurable_fst
  have h2 : Measurable fun q : Ω' × ℝ => ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)) :=
    ((continuous_cpow_neg_shiftLine (p : Nat.Primes).2.pos σ).measurable).comp measurable_snd
  exact Real.measurable_log.comp ((h1.mul h2).const_add 1).norm

lemma measurableSet_freeStartBarrierAdd_uncurry {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ}
    (hY : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ))) (σ : ℝ) (θ : ℝ) (r n : ℕ)
    (u v : ℕ → ℝ) :
    MeasurableSet {q : Ω' × ℝ | q.1 ∈ {ω | ∀ j, r ≤ j → j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (u j) (v j)}} := by
  have hrw : {q : Ω' × ℝ | q.1 ∈ {ω | ∀ j, r ≤ j → j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (u j) (v j)}}
      = ⋂ j ∈ Set.Icc r n, {q : Ω' × ℝ | (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1))
            ∈ Set.Icc (u j) (v j)} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc, walk, Finset.sum_apply]
    constructor
    · intro h j hj
      exact h j hj.1 hj.2
    · intro h j hj1 hj2
      exact h j ⟨hj1, hj2⟩
  rw [hrw]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  have hm : Measurable fun q : Ω' × ℝ => ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1) :=
    Finset.measurable_sum _ fun m _ => measurable_blockSumAdd_uncurry hY σ _
  exact hm measurableSet_Icc

end RMF
end HarperUnit106
