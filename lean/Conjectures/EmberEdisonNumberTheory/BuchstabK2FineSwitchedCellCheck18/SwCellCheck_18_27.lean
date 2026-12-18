import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_18_27 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_27 : checkCellSlice inv128Val 18 4 16 ((chunk18.certs.drop 27).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_18_27_ok : ∀ c ∈ (chunk18.certs.drop 27).take 1, CellCheckValid inv128Val 18 c :=
  (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 15) ⟨32, rfl⟩ ⟨8, rfl⟩ c_27)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
