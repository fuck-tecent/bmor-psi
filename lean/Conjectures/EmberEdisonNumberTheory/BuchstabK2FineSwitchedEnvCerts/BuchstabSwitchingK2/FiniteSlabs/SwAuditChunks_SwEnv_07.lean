import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_AAA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_AAB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_ABA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_ABB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_BAA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_BAB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_BBA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_07_BBB

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_07 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨5191, 64⟩, ⟨111, 4⟩, ⟨4711, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) (MapTree.node (some ((⟨5191, 64⟩, ⟨111, 4⟩, ⟨4711, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) (MapTree.node (some ((⟨5191, 64⟩, ⟨4711, 128⟩, ⟨2935, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_07_AAA envTree_07_AAB) (MapTree.node (some ((⟨5191, 64⟩, ⟨111, 4⟩, ⟨204257, 6400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_07_ABA envTree_07_ABB)) (MapTree.node (some ((⟨5191, 64⟩, ⟨111, 4⟩, ⟨4711, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) (MapTree.node (some ((⟨5191, 64⟩, ⟨4711, 128⟩, ⟨2935, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_07_BAA envTree_07_BAB) (MapTree.node (some ((⟨5191, 64⟩, ⟨111, 4⟩, ⟨204257, 6400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) envTree_07_BBA envTree_07_BBB)))

theorem envTree_07_ok :
    envTree_07.allAt (fun idx p => match chunk07.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_07_AAA_ok envTree_07_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_07_ABA_ok envTree_07_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_07_BAA_ok envTree_07_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_07_BBA_ok envTree_07_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
