import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk17

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_17_02 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_32 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 32).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_33 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 33).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_34 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 34).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_17_02_ok : ∀ c ∈ (chunk17.certs.drop 32).take 3, CellCheckValid inv128Val 17 c :=
  (list_take_mem_split 32 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_32) (list_take_mem_split 33 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_33) (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_34)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
