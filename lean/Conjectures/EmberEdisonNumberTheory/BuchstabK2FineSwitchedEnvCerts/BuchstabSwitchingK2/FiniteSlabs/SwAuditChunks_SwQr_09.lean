import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_09_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_09_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_09 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_09 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨67, 8⟩, ⟨30761, 1600⟩, ⟨123, 4⟩, ⟨2611, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, true, true⟩, 146)) qrTree_09_A qrTree_09_B

theorem qrTree_09_ok :
    qrTree_09.allAt (fun idx p => match chunk09.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_09_A_ok qrTree_09_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
