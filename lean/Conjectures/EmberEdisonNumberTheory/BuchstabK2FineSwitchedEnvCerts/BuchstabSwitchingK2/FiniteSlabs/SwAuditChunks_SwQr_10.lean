import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_10_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_10_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_10 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_10 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨71, 8⟩, ⟨16631, 800⟩, ⟨129, 4⟩, ⟨1385, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qrTree_10_A qrTree_10_B

theorem qrTree_10_ok :
    qrTree_10.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_10_A_ok qrTree_10_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
