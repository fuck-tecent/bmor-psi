import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2025 The Formal Conjectures Authors.
Minimal standalone port of the definitions from FormalConjectures/ErdosProblems/90.lean
and the EuclideanGeometry utility used by that benchmark (commit 9097e2f).
Changes: imports only Mathlib; records two target types as definitions; no benchmark
declarations, assumptions or admitted proofs are imported. See LICENSE and NOTICE.
-/

abbrev SawinPlane := EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

open scoped EuclideanGeometry
open Classical in
noncomputable def unitDistNum (points : Finset SawinPlane) : ℕ :=
  (points.sym2.filter fun q : Sym2 SawinPlane => dist q.out.1 q.out.2 = 1).card

open Classical in
theorem unitDistNum_le_choose_two (points : Finset SawinPlane) :
    unitDistNum points ≤ points.card.choose 2 := by
  rw [unitDistNum, ← Sym2.card_image_offDiag points]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq_sym, hdist⟩ := Finset.mem_filter.mp hq
  have hout : s(q.out.1, q.out.2) = q := Quot.out_eq q
  have hmem := Finset.mem_sym2_iff.mp hq_sym
  have h₁ : q.out.1 ∈ points := hmem q.out.1 (by
    have h : q.out.1 ∈ s(q.out.1, q.out.2) := Sym2.mem_iff.mpr (Or.inl rfl)
    rwa [hout] at h)
  have h₂ : q.out.2 ∈ points := hmem q.out.2 (by
    have h : q.out.2 ∈ s(q.out.1, q.out.2) := Sym2.mem_iff.mpr (Or.inr rfl)
    rwa [hout] at h)
  have hne : q.out.1 ≠ q.out.2 := by
    intro h
    simp [h] at hdist
  exact Finset.mem_image.mpr ⟨q.out, Finset.mem_offDiag.mpr ⟨h₁, h₂, hne⟩, hout⟩

end EuclideanGeometry

namespace Erdos90

open EuclideanGeometry
open scoped EuclideanGeometry

noncomputable def unitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset SawinPlane) (_ : points.card = n)}

theorem unitDistanceCounts_BddAbove (n : ℕ) : BddAbove (unitDistanceCounts n) := by
  use n.choose 2
  rintro _ ⟨points, rfl, rfl⟩
  exact unitDistNum_le_choose_two points

noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup (unitDistanceCounts n)

def SawinExplicitStatement : Prop :=
  {n : ℕ | (n : ℝ) ^ (1.014114 : ℝ) ≤ (maxUnitDistances n : ℝ)}.Infinite

def SawinLatticeReduction : Prop :=
  ∀ (d : ℕ) (_ : 1 ≤ d) (R : ℝ) (_ : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d))))
    (ρ : ℝ) (_ : 0 < ρ) (_ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ SawinPlane) (_ : Function.Injective π) (S : Finset Λ)
    (_ : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (_ : ∀ v ∈ S, ‖π v‖ = 1),
    ∃ U : Finset SawinPlane, 0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤
        2 * (unitDistNum U : ℝ)

end Erdos90


/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Formal Conjectures material: Copyright 2025 The Formal Conjectures Authors.

This standalone port includes the public formal proof credited to LRC07
in Left to Solve receipt https://lefttosolve.com/r/15043.
Commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f.
Pinned source and its complete attribution notices:
https://github.com/lefttosolve2/open-math-agents/blob/8afb54f7fbd1707e55a938c10322e1ec0c97665f/NOTICE
The code and benchmark definitions are licensed Apache-2.0, as in LICENSE.
Original mathematical work: Will Sawin, arXiv:2605.20579.
Significant local change: standalone compatibility layer, retargeted to Mathlib for prover version 4.36,
and separate candidate module packaging for a 128 KiB/file verifier.


Full license text accompanies this private source distribution in LICENSE.

-/
