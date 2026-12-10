import Mathlib

/- Source: KcDeviationGlobalFormV2.Model.DeviationEvent, goldbach-proofs at b186280b, under the repository license. -/

open scoped BigOperators

/- Shared data for the exact weighted deviation event. -/
namespace Goldbach.GlobalDeviation

noncomputable def primeWeight (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

noncomputable def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def C2 : ℝ := ∏' p : ℕ, twinFactor p

noncomputable def Rprime (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), primeWeight p * primeWeight (n - p)

noncomputable def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def endpoint (n : ℕ) : ℝ :=
  Real.exp (-Real.sqrt (Real.log (n : ℝ)))

noncomputable def deviationSet (σ : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc X (2 * X)).filter (fun n =>
    Even n ∧ σ * (Rprime n - (n : ℝ) * S n) > (n : ℝ) * endpoint n)

theorem mem_deviationSet {σ : ℝ} {X n : ℕ} :
    n ∈ deviationSet σ X ↔
      (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
        σ * (Rprime n - (n : ℝ) * S n) > (n : ℝ) * endpoint n := by
  classical
  simp only [deviationSet, Finset.mem_filter, Finset.mem_Icc]

theorem deviationSet_subset_Icc (σ : ℝ) (X : ℕ) :
    deviationSet σ X ⊆ Finset.Icc X (2 * X) := by
  intro n hn
  exact Finset.mem_Icc.mpr (mem_deviationSet.mp hn).1

theorem even_of_mem_deviationSet {σ : ℝ} {X n : ℕ}
    (hn : n ∈ deviationSet σ X) : Even n :=
  (mem_deviationSet.mp hn).2.1

theorem signed_gt_of_mem_deviationSet {σ : ℝ} {X n : ℕ}
    (hn : n ∈ deviationSet σ X) :
    (n : ℝ) * endpoint n < σ * (Rprime n - (n : ℝ) * S n) :=
  (mem_deviationSet.mp hn).2.2

theorem card_deviationSet_le (σ : ℝ) (X : ℕ) :
    (deviationSet σ X).card ≤ X + 1 := by
  have h := Finset.card_le_card (deviationSet_subset_Icc σ X)
  rw [Nat.card_Icc] at h
  omega

theorem card_deviationSet_le_real (σ : ℝ) (X : ℕ) :
    ((deviationSet σ X).card : ℝ) ≤ (X : ℝ) + 1 := by
  exact_mod_cast card_deviationSet_le σ X

end Goldbach.GlobalDeviation
