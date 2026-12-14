import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQuadSieveCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQuadSieveCells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQuadSieveAll
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128Core
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128Eps
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128Cells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128All
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnvBMaxFix
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwMissPrimesData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1CheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1RoundedCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinFullValid
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Sound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes :
    (∀ {stepInv k A B : ℕ} (hk : 2 ≤ k)
      (hA : A = Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / (stepInv : ℝ))))
      (hB : B = Nat.floor (Real.exp ((k : ℝ) / (stepInv : ℝ))))
      (hA3 : 3 ≤ A) (hAB : A ≤ B),
      ∑ p ∈ BuchstabSwitchingK2.FiniteSlabs.swBinPrimes stepInv k, (1 : ℝ) / (p : ℝ) =
        ∑ i ∈ (Finset.Ico ((A + 1) / 2) ((B + 1) / 2)).filter (fun i => (2 * i + 1).Prime),
          (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ)) := by
  intro stepInv k A B hk hA hB hA3 hAB
  have hk1 : ¬ k ≤ 1 := by lia
  refine Finset.sum_nbij (fun p => (p - 1) / 2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hk1, ↓reduceIte] at hp
    rcases hp with ⟨hhi, hpr, hp3, hlo⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | hodd
      · lia
      · exact hodd
    have h1 : A < p := by
      rw [hA]; exact (Nat.floor_lt (Real.exp_pos _).le).mpr (by simpa using hlo)
    have h2 : p ≤ B := by rw [hB]; simpa using hhi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, by lia⟩, ?_⟩
    rwa [show 2 * ((p - 1) / 2) + 1 = p by lia]
  · intro p₁ hp₁ p₂ hp₂ h
    have hp1 := Finset.mem_filter.mp hp₁
    have hp2 := Finset.mem_filter.mp hp₂
    have ho1 : p₁ % 2 = 1 := by
      rcases hp1.2.1.eq_two_or_odd with h2 | ho
      · have := hp1.2.2.1; lia
      · exact ho
    have ho2 : p₂ % 2 = 1 := by
      rcases hp2.2.1.eq_two_or_odd with h2 | ho
      · have := hp2.2.2.1; lia
      · exact ho
    lia
  · intro i hi
    have hm := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    have hI := Finset.mem_Ico.mp hm.1
    set p := 2 * i + 1
    have hpA : A < p := by dsimp [p]; lia
    have hpB : p ≤ B := by dsimp [p]; lia
    have hp3 : 3 ≤ p := by lia
    have hp_mem : p ∈ swBinPrimes stepInv k := by
      simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hk1, ↓reduceIte]
      refine ⟨by simpa [← hB] using hpB, hm.2, hp3, ?_⟩
      have hfl : Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / (stepInv : ℝ))) < p := by rwa [← hA]
      simpa using (Nat.floor_lt (Real.exp_pos _).le).mp hfl
    exact ⟨p, Finset.mem_coe.mpr hp_mem, by dsimp [p]; lia⟩
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have ho : p % 2 = 1 := by
      rcases hp'.2.1.eq_two_or_odd with h2 | ho
      · have := hp'.2.2.1; lia
      · exact ho
    rw [show 2 * ((p - 1) / 2) + 1 = p by lia]
