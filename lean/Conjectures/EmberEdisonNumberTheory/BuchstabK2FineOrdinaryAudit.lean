import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverAll
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.TreeCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit :
    ((∀ ch ∈ (BuchstabSwitchingK2.FiniteSlabs.allChunks ++ [BuchstabSwitchingK2.FiniteSlabs.chunk17, BuchstabSwitchingK2.FiniteSlabs.chunk18]), ∀ c ∈ ch.certs,
      ((c.stepInv == 16 || c.stepInv == 8 || c.stepInv == 4 || c.stepInv == 2 || c.stepInv == 1) &&
      Nat.ble 1 c.zBin &&
      Nat.ble c.stepInv c.zBin &&
      Nat.ble (max c.yBin (c.ordCap / 2)) (if c.stepInv == 16 then 285 else if c.stepInv == 8 then 603 else if c.stepInv == 4 then 458 else if c.stepInv == 2 then 590 else if c.stepInv == 1 then 1201 else 0) &&
      (!(Nat.blt (c.ordCap / 2) (13 * c.stepInv)) || Nat.ble (14 * c.stepInv) (if c.stepInv == 16 then 285 else if c.stepInv == 8 then 603 else if c.stepInv == 4 then 458 else if c.stepInv == 2 then 590 else if c.stepInv == 1 then 1201 else 0)) &&
      Nat.ble (4283 * c.aDen) (100 * c.aNum) &&
      Nat.ble (c.lowerCap * c.aDen) (c.aNum * c.stepInv) &&
      Nat.ble (c.ordCap * c.aDen) (c.aNum * c.stepInv) &&
      (!(c.lowerMode == 2) || c.ordFoldPrime != 0) &&
      (!(c.ordFoldPrime != 0) ||
        ((c.stepInv == 16 || c.stepInv == 8) &&
         Nat.ble (Prod.fst (if c.stepInv == 16 && c.ordFoldPrime == 19 then (48, [(3, 18), (5, 26), (7, 32), (11, 39), (13, 42), (17, 46), (19, 48)]) else if c.stepInv == 16 && c.ordFoldPrime == 47 then (62, [(3, 18), (5, 26), (7, 32), (11, 39), (13, 42), (17, 46), (19, 48), (23, 51), (29, 54), (31, 55), (37, 58), (41, 60), (43, 61), (47, 62)]) else if c.stepInv == 8 && c.ordFoldPrime == 19 then (24, [(3, 9), (5, 13), (7, 16), (11, 20), (13, 21), (17, 23), (19, 24)]) else if c.stepInv == 8 && c.ordFoldPrime == 47 then (31, [(3, 9), (5, 13), (7, 16), (11, 20), (13, 21), (17, 23), (19, 24), (23, 26), (29, 27), (31, 28), (37, 29), (41, 30), (43, 31), (47, 31)]) else (0, []))) c.zBin)) &&
      (!(c.mode == .quad) ||
        ((c.stepInv == 16 && Nat.ble (max c.lowerCap c.ordCap) 461) ||
         (c.stepInv == 8 && Nat.ble (max c.lowerCap c.ordCap) 457))) &&
      (!(c.mode == .quad) || Nat.ble c.primeLogSteps 4) &&
      Nat.ble (16 * c.bNum) (c.bDen * 2 ^ 64) &&
      Nat.ble (16 * c.zBin) (c.stepInv * 2 ^ 64) &&
      c.switchGroups.all (fun g =>
        Nat.ble (16 * ((g.cap - 1) / 3)) (c.stepInv * 2 ^ 64) &&
        Nat.ble (3 * ((g.cap - 1) / 3) + 1) g.cap)) = true) ∧
(BuchstabSwitchingK2.FiniteSlabs.checkKernelMomentsCert BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt = true) ∧
(∀ idx tm, BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt.treeMetaTab.get idx = some tm → idx < BuchstabSwitchingK2.FiniteSlabs.sharedTreeEntries.length)) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.globalProps_all18,
    BuchstabSwitchingK2.FiniteSlabs.kernelMoments_valid,
    BuchstabSwitchingK2.FiniteSlabs.treeMetaTab_bound⟩
