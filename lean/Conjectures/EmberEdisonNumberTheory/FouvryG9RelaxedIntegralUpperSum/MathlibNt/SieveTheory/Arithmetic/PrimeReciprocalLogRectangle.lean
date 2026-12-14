import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogScale

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogRectangle (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

open Filter Real Finset
open scoped Topology
open PrimeReciprocalLogScale

noncomputable def primeReciprocalLogRectangle
    (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  ((Finset.range (rpowFloor N a₁ + 1)).filter fun p₁ : ℕ =>
    p₁.Prime ∧ (N : ℝ) ^ a₀ < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ a₁).sum fun p₁ =>
      ((Finset.range (rpowFloor N b₁ + 1)).filter fun p₂ : ℕ =>
        p₂.Prime ∧ (N : ℝ) ^ b₀ < (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ (N : ℝ) ^ b₁).sum fun p₂ =>
          1 / ((p₁ : ℝ) * (p₂ : ℝ))

noncomputable def logarithmicRectangleMass (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  Real.log (a₁ / a₀) * Real.log (b₁ / b₀)

theorem primeReciprocalLogRectangle_eq_mul (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) :
    primeReciprocalLogRectangle N a₀ a₁ b₀ b₁ =
      primeReciprocalLogInterval N a₀ a₁ *
        primeReciprocalLogInterval N b₀ b₁ := by
  unfold primeReciprocalLogRectangle primeReciprocalLogInterval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p₁ hp₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p₂ hp₂
  simp only [one_div, mul_inv]

theorem tendsto_primeReciprocalLogRectangle {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ < a₁) (hb₀ : 0 < b₀) (hb : b₀ < b₁) :
    Tendsto (fun N : ℕ => primeReciprocalLogRectangle N a₀ a₁ b₀ b₁) atTop
      (nhds (logarithmicRectangleMass a₀ a₁ b₀ b₁)) := by
  simpa only [primeReciprocalLogRectangle_eq_mul, logarithmicRectangleMass] using
    (tendsto_primeReciprocalLogInterval ha₀ ha).mul
      (tendsto_primeReciprocalLogInterval hb₀ hb)

variable {ι : Type*}

theorem tendsto_weighted_sum_primeReciprocalLogRectangle
    (s : Finset ι) (c a₀ a₁ b₀ b₁ : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 < a₀ i) (ha : ∀ i ∈ s, a₀ i < a₁ i)
    (hb₀ : ∀ i ∈ s, 0 < b₀ i) (hb : ∀ i ∈ s, b₀ i < b₁ i) :
    Tendsto
      (fun N : ℕ => ∑ i ∈ s, c i *
        primeReciprocalLogRectangle N (a₀ i) (a₁ i) (b₀ i) (b₁ i))
      atTop
      (nhds (∑ i ∈ s, c i *
        logarithmicRectangleMass (a₀ i) (a₁ i) (b₀ i) (b₁ i))) := by
  refine tendsto_finsetSum s ?_
  intro i hi
  exact (tendsto_primeReciprocalLogRectangle
    (ha₀ i hi) (ha i hi) (hb₀ i hi) (hb i hi)).const_mul (c i)

end MathlibNt.SieveTheory.PrimeReciprocalLogRectangle
