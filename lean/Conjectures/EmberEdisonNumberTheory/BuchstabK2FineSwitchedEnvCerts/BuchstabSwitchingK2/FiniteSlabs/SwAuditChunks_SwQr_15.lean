import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_15_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_15_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_15 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_15 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨39, 2⟩, ⟨9057, 200⟩, ⟨269, 4⟩, ⟨185001, 2000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_15_A qrTree_15_B

theorem qrTree_15_ok :
    qrTree_15.allAt (fun idx p => match chunk15.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_15_A_ok qrTree_15_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
