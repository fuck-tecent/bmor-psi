import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Sound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Slices

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

open HeadProfSwar

private lemma h3_8_19 : ∀ q ∈ blk_8_19, 3 ≤ q.1 := by decide
private lemma hden_8_19 : denom19 = (blk_8_19.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_8_19 : (blk_8_19.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_8_19 : 2 ^ blk_8_19.length * HALF_BIAS * (denom19 * max 1 (blk_8_19.map Prod.snd).sum) < 2 ^ B := by decide

private theorem cov_8_19_s0 :
    ∀ k, 0 ≤ k → k ≤ 145 →
      (headProf18 8 19 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_19 0 false k ∧
      (headProf18 8 19 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_19 0 true k :=
  checkSlice_sound blk_8_19 denom19 0 0 145 _ _ h3_8_19 hden_8_19 hprod_8_19 hdot_8_19
    (by decide) (by rw [hp18_8_19_s0_len.1]; decide) (by rw [hp18_8_19_s0_len.2]; decide)
    slice_8_19_s0_0_145

private theorem cov_8_19_s1 :
    ∀ k, 0 ≤ k → k ≤ 144 →
      (headProf18 8 19 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_19 1 false k ∧
      (headProf18 8 19 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_19 1 true k :=
  checkSlice_sound blk_8_19 denom19 1 0 144 _ _ h3_8_19 hden_8_19 hprod_8_19 hdot_8_19
    (by decide) (by rw [hp18_8_19_s1_len.1]; decide) (by rw [hp18_8_19_s1_len.2]; decide)
    slice_8_19_s1_0_144

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

/-- Exact integer head-profile values for both sides and both flags of the (8, 19) block. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19 :
    (∀ k : Nat, 0 ≤ k → k ≤ 145 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).2 0 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).2 0 true k) ∧
    (∀ k : Nat, 0 ≤ k → k ≤ 144 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).2 1 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).2 1 true k) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_8_19_s0, BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_8_19_s1⟩
