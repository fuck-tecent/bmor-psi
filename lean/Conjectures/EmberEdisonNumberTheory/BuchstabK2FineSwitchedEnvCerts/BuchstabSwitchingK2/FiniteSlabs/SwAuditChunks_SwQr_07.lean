import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_07_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_07_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_07 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨15, 2⟩, ⟨55293, 3200⟩, ⟨111, 4⟩, ⟨4711, 128⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, true, true⟩, 146)) qrTree_07_A qrTree_07_B

theorem qrTree_07_ok :
    qrTree_07.allAt (fun idx p => match chunk07.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_07_A_ok qrTree_07_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
