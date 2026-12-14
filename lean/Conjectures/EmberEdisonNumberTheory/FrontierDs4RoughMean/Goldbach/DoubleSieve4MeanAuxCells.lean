import Conjectures.EmberEdisonNumberTheory.FrontierDs4RoughMean.Goldbach.DoubleSieve4MeanAuxDset

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanAuxCells (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Ds4M2m

open Finset
open SieveRange2Mean (primeExponent)
private theorem phi_eq_one_iff {z n : ℕ} :
    srPhi z n = 1 ↔ 0 < n ∧ ∀ q ∈ n.primeFactors, z ≤ q := by
  unfold srPhi
  split_ifs <;> simp_all
open scoped Classical

noncomputable section

theorem phi_eq_zero_of_ne {z n : ℕ} (h : srPhi z n ≠ 1) : srPhi z n = 0 := by
  unfold srPhi at *
  split_ifs at h ⊢ <;> simp_all

theorem cell_identity {X : ℕ} (hX : 1 < X)
    (H : List ℕ → ℝ) (hH : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → H l ≠ 0 → l ∈ ds4MarkBoxes)
    (G : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 (X)).filter Squarefree,
        H (d.primeFactorsList.map (ds4Cell X)) * srPhi (sr2Z X ds4Theta) d * G d =
      (ds4MarkBoxes.map fun b => H b / dsSym b * tupleBox X G b [] 1).sum := by
  have hstep1 : ∑ d ∈ (Icc 1 (X)).filter Squarefree,
        H (d.primeFactorsList.map (ds4Cell X)) * srPhi (sr2Z X ds4Theta) d * G d =
      ∑ d ∈ ((Icc 1 (X)).filter Squarefree).filter (fun d =>
          srPhi (sr2Z X ds4Theta) d = 1 ∧ d.primeFactorsList.map (ds4Cell X) ∈ ds4MarkBoxes),
        H (d.primeFactorsList.map (ds4Cell X)) * G d := by
    rw [Finset.sum_filter (fun d => srPhi (sr2Z X ds4Theta) d = 1 ∧
      d.primeFactorsList.map (ds4Cell X) ∈ ds4MarkBoxes)]
    refine sum_congr rfl fun d _ => ?_
    by_cases hphi : srPhi (sr2Z X ds4Theta) d = 1
    · by_cases hmem : d.primeFactorsList.map (ds4Cell X) ∈ ds4MarkBoxes
      · simp [hphi, hmem]
      · have : H (d.primeFactorsList.map (ds4Cell X)) = 0 := by
          by_contra hne
          exact hmem (hH _ (cells_sorted hX d) hne)
        simp [this]
    · simp [phi_eq_zero_of_ne hphi]
  rw [hstep1, ← sum_fiberwise_of_maps_to (g := fun d => d.primeFactorsList.map (ds4Cell X))
    (t := ds4MarkBoxes.toFinset) (fun d hd => List.mem_toFinset.mpr (mem_filter.mp hd).2.2),
    ← List.sum_toFinset _ markBoxes_nodup]
  refine sum_congr rfl fun b hb => ?_
  have hb' := List.mem_toFinset.mp hb
  have hset : (((Icc 1 (X)).filter Squarefree).filter (fun d =>
      srPhi (sr2Z X ds4Theta) d = 1 ∧ d.primeFactorsList.map (ds4Cell X) ∈ ds4MarkBoxes)).filter
      (fun d => d.primeFactorsList.map (ds4Cell X) = b) = dset X b := by
    ext d
    simp only [dset, mem_filter]
    constructor
    · rintro ⟨⟨⟨hI, hsq⟩, hphi, -⟩, hcb⟩
      exact ⟨hI, hsq, hphi, hcb⟩
    · rintro ⟨hI, hsq, hphi, hcb⟩
      exact ⟨⟨⟨hI, hsq⟩, hphi, hcb ▸ hb'⟩, hcb⟩
  rw [hset]
  have hconst : ∀ d ∈ dset X b, H (d.primeFactorsList.map (ds4Cell X)) * G d = H b * G d :=
    fun d hd => by rw [(mem_filter.mp hd).2.2.2]
  rw [sum_congr rfl hconst, ← mul_sum, dsum_eq hX hb' G]
  ring

end
end Goldbach.Ds4M2m
