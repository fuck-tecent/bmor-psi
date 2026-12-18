import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedQrPremise.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQrSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwPremisesGlue#L8-L11,L23-L25,L92-L101,L128-L129 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 2. `QrTab` Mean-Square & Strip Soundness (`qrTreeOfChunk_valid` → `QrEntryValid`) -/

/-- Global `QrEntryValid k` for every chunk `k ∈ [1, 18]`. -/
theorem qrEntryValid_all18 (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    QrEntryValid k := by
  intro idx sp mp hget
  obtain ⟨qr, hqr, hq, hr, _, hst⟩ := qrTreeOfChunk_valid hGRH hk1 hk2 hget
  exact ⟨qr, hqr, hq, hr, hst⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
