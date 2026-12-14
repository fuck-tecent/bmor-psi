import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Compare
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieve6Defs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve3Gap

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompareBridge (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset DS6
open scoped Classical

noncomputable section

theorem ds6_physical_comparison_of_pointwise {ι : Type} [Fintype ι] (B : ι → Branch)
    (hSign : sr2Eventually fun X => ∀ j k : ℕ, ¬ (j.Prime ∧ k.Prime) →
      ∑ i, (B i).coefficient * (B i).physicalValue X j k ≤ 0) : physicalComparison B := by
  obtain ⟨X₀, hX₀, hSign⟩ := hSign
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX n hn
  have hFail := (DoubleSieve3Gap.target_mem hn).2.2.1
  let S := (Icc 1 (Y X)).filter fun j => j < n ∧ n - j ≤ Y X
  have hCorr (i : ι) : (B i).correlation (dsWC (B i).whole X) X n =
      ∑ j ∈ S, (B i).physicalValue X j (n - j) := by
    cases hSlot : (B i).slot <;>
      simp only [Branch.correlation, Branch.physicalValue, hSlot, addCount, S, Complex.re_sum,
        dsWC, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hCorr, mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun j hj => hSign X hX j (n - j) ?_
  have hjn := (mem_filter.mp hj).2.1
  exact fun hp => hFail ⟨j, n - j, hp.1, hp.2, Nat.add_sub_of_le hjn.le⟩

theorem ds6_centered_gap_of {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ)
    (hPhysical : physicalComparison B) (hModel : modelLowerBound B p c) : centeredGap B p c := by
  obtain ⟨X₁, hX₁, hPhysical⟩ := hPhysical
  obtain ⟨X₂, _, hModel⟩ := hModel
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hP := hPhysical X ((le_max_left _ _).trans hX) n hn
  have hM := hModel X ((le_max_right _ _).trans hX) n hn
  simp only [mul_sub, sum_sub_distrib] at hM
  linarith only [hP, hM]

private theorem sum_addCount_re_bound (f g : ℕ → ℂ) (X : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≤ Y X) :
    |(∑ n ∈ A, addCount f g (Y X) n).re| ≤
      srAvg X (grid (P X)) (fun k => ‖expSum f (Y X) (α_k X k)‖ *
        ‖expSum g (Y X) (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖) := by
  let t (k : ℕ) := expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
    starRingEnd ℂ (gridFourier (Aℤ A) (P X) k)
  have hinv : (∑ k ∈ grid (P X), t k) = (P X : ℂ) * ∑ n ∈ A, addCount f g (Y X) n :=
    DoubleSieve3Gap.test_inversion f g X A hA
  have hre : (∑ k ∈ grid (P X), t k).re = (P X : ℝ) * (∑ n ∈ A, addCount f g (Y X) n).re := by
    rw [hinv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hP := SieveRangeShell.grid_pos X
  unfold srAvg
  apply (le_div_iff₀ hP).mpr
  calc
    _ = |(∑ k ∈ grid (P X), t k).re| := by rw [hre, abs_mul, abs_of_pos hP, mul_comm]
    _ ≤ ∑ k ∈ grid (P X), |(t k).re| := by
      rw [Complex.re_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun k _ => (Complex.abs_re_le_norm _).trans_eq (by
      simp only [t, norm_mul, Complex.norm_conj])

private theorem branch_sum_bound (b : Branch) (p : SRParams) (X : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≤ Y X) :
    |∑ n ∈ A, b.correlation (b.center p X) X n| ≤ b.mixed p X A := by
  cases hSlot : b.slot with
  | left =>
    simpa only [Branch.correlation, hSlot, Branch.mixed, dsMixed, dsWhat, Complex.re_sum, mul_comm] using
      sum_addCount_re_bound (dsWC b.decomposed X) (b.center p X) X A hA
  | right =>
    simpa only [Branch.correlation, hSlot, Branch.mixed, dsMixed, dsWhat, Complex.re_sum] using
      sum_addCount_re_bound (b.center p X) (dsWC b.decomposed X) X A hA

theorem ds6_mixed_test {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ)
    (hGap : centeredGap B p c) :
    sr2Eventually fun X => ∀ A : Finset ℕ, A ⊆ dsTargetSet X →
      c * x X * m A ≤ ∑ i, |(B i).coefficient| * (B i).mixed p X A := by
  obtain ⟨X₀, hX₀, hGap⟩ := hGap
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := fun n hn => (DoubleSieve3Gap.target_mem (hA hn)).1.2
  let S (i : ι) := ∑ n ∈ A, (B i).correlation ((B i).center p X) X n
  have hSum : ∑ i, (B i).coefficient * S i ≤ -(c * x X * m A) := calc
    _ = ∑ n ∈ A, ∑ i, (B i).coefficient * (B i).correlation ((B i).center p X) X n := by
      simp_rw [S, mul_sum]
      exact sum_comm
    _ ≤ ∑ _n ∈ A, -(c * x X) := sum_le_sum fun n hn => hGap X hX n (hA hn)
    _ = _ := by simp [m, nsmul_eq_mul, mul_comm]
  calc
    c * x X * m A ≤ -(∑ i, (B i).coefficient * S i) := by linarith only [hSum]
    _ = ∑ i, -((B i).coefficient * S i) := by rw [sum_neg_distrib]
    _ ≤ ∑ i, |(B i).coefficient| * (B i).mixed p X A := by
      refine sum_le_sum fun i _ => (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (branch_sum_bound (B i) p X A hSupp) (abs_nonneg _)

end

end Goldbach
