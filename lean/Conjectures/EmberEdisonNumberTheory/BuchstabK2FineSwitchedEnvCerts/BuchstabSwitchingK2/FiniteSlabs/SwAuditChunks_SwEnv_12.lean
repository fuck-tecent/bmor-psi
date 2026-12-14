import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_12_A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnv_12_B

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_12 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_12 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨245, 2⟩, ⟨165, 4⟩, ⟨55563, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)) envTree_12_A envTree_12_B)

theorem envTree_12_ok :
    envTree_12.allAt (fun idx p => match chunk12.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_12_A_ok envTree_12_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
