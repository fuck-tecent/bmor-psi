import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineHeadProfile8Fold19Real
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineHeadProfiles18Sound :
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 16 47 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.2) ∧
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 16 47 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.2) ∧
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 47 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.2) ∧
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 47 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.2) ∧
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 19 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.2) ∧
    (∀ cap, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 19 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.2) := by
  have h3_16 : ∀ q ∈ blk_16_47, 3 ≤ q.1 := by decide
  have hnod_16 : (blk_16_47.map Prod.fst).Nodup := by decide
  have coverage_16 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47
  have h3_8 : ∀ q ∈ blk_8_47, 3 ≤ q.1 := by decide
  have hnod_8 : (blk_8_47.map Prod.fst).Nodup := by decide
  have coverage_8 := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47
  refine ⟨?_, ?_, ?_, ?_, foldedHeadProf18_8_19_valid⟩
  · exact headProfValid_of_exact_cover 16 47 false _ _ h3_16 hnod_16
      (by rw [hp18_16_47_s0_len.1]; decide) (by rw [hp18_16_47_s1_len.1]; decide)
      (by rw [hp18_16_47_s0_len.1]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.1]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage_16.1 k h0 (by rw [hp18_16_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage_16.2 k h0 (by rw [hp18_16_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 16 47 true _ _ h3_16 hnod_16
      (by rw [hp18_16_47_s0_len.2]; decide) (by rw [hp18_16_47_s1_len.2]; decide)
      (by rw [hp18_16_47_s0_len.2]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.2]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage_16.1 k h0 (by rw [hp18_16_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage_16.2 k h0 (by rw [hp18_16_47_s1_len.2] at hk; exact hk)).2)
  · exact headProfValid_of_exact_cover 8 47 false _ _ h3_8 hnod_8
      (by rw [hp18_8_47_s0_len.1]; decide) (by rw [hp18_8_47_s1_len.1]; decide)
      (by rw [hp18_8_47_s0_len.1]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.1]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (coverage_8.1 k h0 (by rw [hp18_8_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage_8.2 k h0 (by rw [hp18_8_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 8 47 true _ _ h3_8 hnod_8
      (by rw [hp18_8_47_s0_len.2]; decide) (by rw [hp18_8_47_s1_len.2]; decide)
      (by rw [hp18_8_47_s0_len.2]; change (maxThreshUB blk_8_47).1 ≤ _; rw [maxThreshUB_8_47])
      (by rw [hp18_8_47_s1_len.2]; change (maxThreshUB blk_8_47).2 ≤ _; rw [maxThreshUB_8_47])
      (fun k h0 hk => (coverage_8.1 k h0 (by rw [hp18_8_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage_8.2 k h0 (by rw [hp18_8_47_s1_len.2] at hk; exact hk)).2)
