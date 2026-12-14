import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_01_AA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_01_AB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_01_BA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_01_BB

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_01 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_01 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨43, 1⟩, ⟨243, 16⟩, ⟨623, 32⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) (MapTree.node (some ((⟨43, 1⟩, ⟨3243, 160⟩, ⟨95, 4⟩, ⟨4, 5⟩, ⟨4, 5⟩), 12)) envTree_01_AA envTree_01_AB) (MapTree.node (some ((⟨43, 1⟩, ⟨243, 16⟩, ⟨291, 16⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) envTree_01_BA envTree_01_BB))

theorem envTree_01_ok :
    envTree_01.allAt (fun idx p => match chunk01.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_01_AA_ok envTree_01_AB_ok) (MapTree.allAt_node (by decide +kernel) envTree_01_BA_ok envTree_01_BB_ok))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
