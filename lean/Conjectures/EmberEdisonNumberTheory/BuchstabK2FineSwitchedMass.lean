import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDisjointness.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwGroupDisjointCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1RoundedCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128All
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CitedPremisesK2

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass :
    ((∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (k : ℕ) (c : BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert) (N : ℕ)
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (hCell : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val k c)
    (hF1 : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellSmoothedF1RoundedValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val k c)
    (hDisj : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellDisjointAndBnd k c = true)
    (hExtra : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellDecompExtra k c = true)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log N)
    (hhi : Real.log N ≤ (c.bNum : ℝ) / (c.bDen : ℝ)),
∀ g ∈ c.switchGroups, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.GroupSmoothedMassHyp k c g N
      ((g.volumeRatioHi : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)) ((g.sieveGapHi : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)))) := by
  exact BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellFull_smoothed_sound
