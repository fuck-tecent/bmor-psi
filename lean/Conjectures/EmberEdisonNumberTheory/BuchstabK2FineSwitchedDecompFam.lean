import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompFam.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompFamBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompFam.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompFamHybrid
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompFamBase (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompFamHybrid (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open scoped BigOperators Classical

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompFam :
    ∀ {k N : ℕ} {sp : BuchstabSwitchingK2.FiniteSlabs.QrCertSpec} {mp : ℕ} {idx : ℕ}
      (heven : Even N)
      (hQr : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.QrEntryValid k)
      (hget : (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.qrTreeOfChunk k).get idx = some (sp, mp))
      (hqHi_le_rHi : sp.qHi.val ≤ sp.rHi.val),
      ∃ q0 qh r0 rh : ℝ,
        BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.DecompPrimeL2Bounds (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.famQSet N sp) (fun _ => 1) q0 qh ∧
        BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.DecompPrimeL2Bounds (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swRPrimes N sp) (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swRWeight sp) r0 rh ∧
        (∀ qr, (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.chunkQrTabOf k).get idx = some qr →
          BuchstabSwitchingK2.FiniteSlabs.SciHi.MemUpper q0 qr.q0 ∧ BuchstabSwitchingK2.FiniteSlabs.SciHi.MemUpper qh qr.qh ∧
          BuchstabSwitchingK2.FiniteSlabs.SciHi.MemUpper r0 qr.r0 ∧ BuchstabSwitchingK2.FiniteSlabs.SciHi.MemUpper rh qr.rh) := by
  exact @BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.qr_Q_R_l2_bounds
