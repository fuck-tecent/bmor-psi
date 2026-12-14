import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_12_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_12_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_12 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_12 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨91, 8⟩, ⟨335413, 12500⟩, ⟨165, 4⟩, ⟨55563, 1000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_12_A qrTree_12_B

theorem qrTree_12_ok :
    qrTree_12.allAt (fun idx p => match chunk12.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_12_A_ok qrTree_12_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
