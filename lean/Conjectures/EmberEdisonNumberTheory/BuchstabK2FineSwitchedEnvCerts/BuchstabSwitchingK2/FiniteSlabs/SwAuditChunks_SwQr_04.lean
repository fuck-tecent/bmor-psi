import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_04_AA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_04_AB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_04_BA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQr_04_BB

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_04 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_04 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨23, 4⟩, ⟨10351, 800⟩, ⟨87, 4⟩, ⟨909, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218))
    (MapTree.node (some (⟨⟨10351, 800⟩, ⟨82, 5⟩, ⟨87, 4⟩, ⟨39699, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qrTree_04_AA qrTree_04_AB)
    (MapTree.node (some (⟨⟨82, 5⟩, ⟨305, 16⟩, ⟨87, 4⟩, ⟨3693, 160⟩, ⟨213, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qrTree_04_BA qrTree_04_BB)

theorem qrTree_04_ok :
    qrTree_04.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel)
    (MapTree.allAt_node (by decide +kernel) qrTree_04_AA_ok qrTree_04_AB_ok)
    (MapTree.allAt_node (by decide +kernel) qrTree_04_BA_ok qrTree_04_BB_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
