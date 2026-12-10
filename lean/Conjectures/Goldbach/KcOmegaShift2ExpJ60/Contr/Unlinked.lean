import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.P3

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr

open Finset ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC

noncomputable section
open Classical

local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
def restrictKernel {ι : Type*} (Q : ι → Prop) (K : ι → ι → ℂ) (i j : ι) : ℂ :=
  if Q i ∧ Q j then K i j else 0

set_option maxHeartbeats 1800000 in
theorem restrict_weightedBound {ι : Type*} [Fintype ι] (Q : ι → Prop)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : weightedBound μ K B) : weightedBound μ (restrictKernel Q K) B := by
  let cut (x : ι → ℂ) (i : ι) := if Q i then x i else 0
  have hlen (x : ι → ℂ) : length₂ μ (cut x) ≤ length₂ μ x := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : Q i
    · simp [cut, hi]
    · simpa [cut, hi] using mul_nonneg (hμ i) (sq_nonneg ‖x i‖)
  intro x y
  have he : pairing μ x (matVec (restrictKernel Q K) y) =
      pairing μ (cut x) (matVec K (cut y)) := by
    rw [pairing_double_sum, pairing_double_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : Q i <;> by_cases hj : Q j <;> simp [restrictKernel, cut, hi, hj]
  rw [he]
  exact (h (cut x) (cut y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hlen x) hB) (hlen y)
      (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

set_option maxHeartbeats 1800000 in
def sharpSource (P : KcThm26.CM.KSC.SMP) (x : P.Space) : Prop :=
  let c := x.1.val.2
  let w := x.1.val.1
  ∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (49/100 : ℝ)⌋₊,
    (P.Y : ℝ) ^ (-(51/100 : ℝ)) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * rrel P.r w)

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr
