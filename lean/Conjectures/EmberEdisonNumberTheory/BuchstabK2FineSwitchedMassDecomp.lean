import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinFullValid
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1CheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQrAll
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwMapTree

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCover (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp :
    (∀ (k : ℕ) (yQ : BuchstabSwitchingK2.FiniteSlabs.RatQ) (_hyQ : yQ.WF), ∀ (ps : List (BuchstabSwitchingK2.FiniteSlabs.FamilyWitness × BuchstabSwitchingK2.FiniteSlabs.FamilyWitness)) (hasOne : Bool) (lo hi : BuchstabSwitchingK2.FiniteSlabs.RatQ) (incZ ok : Bool),
      (hasOne = true → lo.WF ∧ hi.WF) →
      (∀ pr ∈ ps, ∃ sp mp, (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.qrTreeOfChunk k).get (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.fwQrIdx pr.1) = some (sp, mp) ∧ sp.qLo.WF ∧ sp.qHi.WF) →
      let res := BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.groupQSpan.go k yQ ps hasOne lo hi incZ ok
      res.2.2.2.2 = true →
      (res.1 = true → res.2.1.WF ∧ res.2.2.1.WF) ∧
      (res.1 = true → ∀ u : ℝ, res.2.1.val < u → u ≤ res.2.2.1.val →
        (hasOne = true ∧ lo.val < u ∧ u ≤ hi.val) ∨
        ∃ pr ∈ ps, ∃ sp mp, (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.qrTreeOfChunk k).get (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.fwQrIdx pr.1) = some (sp, mp) ∧
          BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.ratEq sp.qLo yQ = false ∧ sp.qLo.val < u ∧ u ≤ sp.qHi.val) ∧
      (res.2.2.2.1 = true → incZ = true ∨
        ∃ pr ∈ ps, ∃ sp mp, (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.qrTreeOfChunk k).get (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.fwQrIdx pr.1) = some (sp, mp) ∧
          BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.ratEq sp.qLo yQ = true)) := by
  exact BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.groupQSpan_go_sound
