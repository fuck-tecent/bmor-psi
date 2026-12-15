import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassSoundQuadCentre
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassSoundLinearCase

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProf2 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem evalCellProfs_groupCentreFromProfs_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} : GroupCentreEstimate k N c := by
  cases hm : c.mode with
  | quad => exact centreEstimate_quad hGRH hm
  | linear => exact centreEstimate_linear hGRH hm

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
