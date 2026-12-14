import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Ordered
import Conjectures.Goldbach.Ogp00ElliottAll.Trace11

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MBoundsSingletonFamily

open Finset
open scoped Classical

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

theorem singleton_family_bound (system : I → OrderedPrimeSystem ι) (K : ℕ)
    (hsize : ∀ i, K ≤ (system i).size)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ N)
    (hdelta : 141 * (1 + Real.log N) / (H : ℝ) ≤ 1)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * ∑ x : ι → P,
      if (system i).Holds (integerPrimeAssignment Subtype.val x)
        then ∏ z, (gnorm (x z).val : ℝ)⁻¹ else 0) ≤
      (∑ i, weight i) * primeHarmonicMass P ^ Fintype.card ι *
        (141 * (1 + Real.log N) / (H : ℝ)) ^ K := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : 0 ≤ 141 * (1 + Real.log N) / (H : ℝ) := by positivity
  rw [mul_assoc, sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply ((system i).reciprocal_sum_bound P hP hV H N hH hN hlo hhi).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hdelta (hsize i))
    (pow_nonneg (by linarith) _)

theorem outer_singleton_family_bound
    (Ξ : I → Type*) [∀ i, Fintype (Ξ i)]
    (system : ∀ i, Ξ i → OrderedPrimeSystem ι) (K : ℕ)
    (hsize : ∀ i x, K ≤ (system i x).size)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ N)
    (hdelta : 141 * (1 + Real.log N) / (H : ℝ) ≤ 1)
    (outerWeight : ∀ i, Ξ i → ℝ) (hout : ∀ i x, 0 ≤ outerWeight i x)
    (outerMass : ℝ) (hmass : ∀ i, ∑ x, outerWeight i x ≤ outerMass)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * ∑ x, outerWeight i x * ∑ y : ι → P,
      if (system i x).Holds (integerPrimeAssignment Subtype.val y)
        then ∏ z, (gnorm (y z).val : ℝ)⁻¹ else 0) ≤
      (∑ i, weight i) * outerMass * primeHarmonicMass P ^ Fintype.card ι *
        (141 * (1 + Real.log N) / (H : ℝ)) ^ K := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : 0 ≤ 141 * (1 + Real.log N) / (H : ℝ) := by positivity
  have hs (i : I) := singleton_family_bound (system i) K (hsize i) P hP hV H N hH hN
    hlo hhi hdelta (outerWeight i) (hout i)
  rw [mul_assoc, mul_assoc, sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply (hs i).trans
  have hm := mul_le_mul_of_nonneg_right (hmass i)
    (mul_nonneg (pow_nonneg (show 0 ≤ primeHarmonicMass P by linarith) (Fintype.card ι)) (pow_nonneg hd K))
  simpa only [mul_assoc] using hm

end MBoundsSingletonFamily
