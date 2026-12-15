import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassSoundProf2

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem checkCellFull_smoothed_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (k : ℕ) (c : FiniteCellCert) (N : ℕ)
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (hCell : CellCheckValid inv128Val k c)
    (hF1 : CellSmoothedF1RoundedValid inv128Val k c)
    (hDisj : checkCellDisjointAndBnd k c = true)
    (hExtra : checkCellDecompExtra k c = true)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log N)
    (hhi : Real.log N ≤ (c.bNum : ℝ) / (c.bDen : ℝ)) :
    ∀ g ∈ c.switchGroups, GroupSmoothedMassHyp k c g N
      ((g.volumeRatioHi : ℝ) / (SCALE : ℝ)) ((g.sieveGapHi : ℝ) / (SCALE : ℝ)) :=
  checkCellFull_smoothed_of_centre hGRH k c N (evalCellProfs_groupCentreFromProfs_sound hGRH)
    hk1 hk18 hCell hF1 hDisj hExtra heven hlo hhi

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
