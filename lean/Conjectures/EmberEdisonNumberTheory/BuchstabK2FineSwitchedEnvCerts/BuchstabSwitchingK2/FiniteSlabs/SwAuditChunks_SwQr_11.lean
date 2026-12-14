import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_11_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_11_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_11 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_11 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨39, 4⟩, ⟨9111, 400⟩, ⟨71, 2⟩, ⟨761, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qrTree_11_A qrTree_11_B

theorem qrTree_11_ok :
    qrTree_11.allAt (fun idx p => match chunk11.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_11_A_ok qrTree_11_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
