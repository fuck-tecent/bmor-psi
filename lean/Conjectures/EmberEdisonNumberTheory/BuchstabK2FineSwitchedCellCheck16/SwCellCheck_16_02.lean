import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_16_02 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_8 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 8).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_9 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 9).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_10 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_11 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_16_02_ok : ∀ c ∈ (chunk16.certs.drop 8).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 8 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_8) (list_take_mem_split 9 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_9) (list_take_mem_split 10 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_10) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_11))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
