import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_13_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_13_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_13 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_13 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨53, 4⟩, ⟨778451, 25000⟩, ⟨93, 2⟩, ⟨63063, 1000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_13_A qrTree_13_B

theorem qrTree_13_ok :
    qrTree_13.allAt (fun idx p => match chunk13.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_13_A_ok qrTree_13_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
