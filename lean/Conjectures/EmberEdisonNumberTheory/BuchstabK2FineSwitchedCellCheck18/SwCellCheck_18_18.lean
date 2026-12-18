import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_18_18 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_18 : checkCellSlice inv128Val 18 1 8 ((chunk18.certs.drop 18).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_18_18_ok : ∀ c ∈ (chunk18.certs.drop 18).take 1, CellCheckValid inv128Val 18 c :=
  (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ c_18)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
