import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompSound.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompSound.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwKernelMomentsOk
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompFam.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompFamBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompFam.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompFamHybrid
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open scoped BigOperators Classical

/--
切换分解的可靠性：铺砌检查与额外检查都通过的有限元胞证书，其中介三元组被切换组的 Q 区间覆盖，
零中介三元组非空时存在标记含零的切换组。

Soundness of the switched decomposition: for a finite cell certificate whose tiling check and
decomposition-extra check both succeed, every one-medium triple lies in the Q-span of some switch
group, and a non-empty set of zero-medium triples is witnessed by a switch group flagged as
including zero.
-/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompSound :
    ∀ {k N : ℕ} {c : BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert},
      (0 < c.stepInv) →
      (0 < c.bDen) →
      Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellTiling k c = true →
      BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellDecompExtra k c = true →
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      let qLo : BuchstabSwitchingK2.FiniteSlabs.SwitchGroupCert → ℝ := fun g =>
        let spg := BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.groupQSpan k ⟨c.yBin, c.stepInv⟩ g
        if spg.1 then Real.exp spg.2.1.val else 0
      let qHi : BuchstabSwitchingK2.FiniteSlabs.SwitchGroupCert → ℝ := fun g =>
        let spg := BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.groupQSpan k ⟨c.yBin, c.stepInv⟩ g
        if spg.1 then Real.exp spg.2.2.1.val else 0
      let incZero : BuchstabSwitchingK2.FiniteSlabs.SwitchGroupCert → Bool := fun g =>
        (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.1
      (∀ t ∈ BuchstabSwitchingK2.FiniteSlabs.oneMedTriples N Z Y,
        ∃ g ∈ c.switchGroups,
          qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g) ∧
      ((BuchstabSwitchingK2.FiniteSlabs.zeroMedTriples N Y).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true) := by
  intro k N c hsi hbDen hhi hTiling hExtra Z Y qLo qHi incZero
  exact @BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.decomp_checkCellTiling_sound
    k N c hsi hbDen hhi hTiling hExtra
