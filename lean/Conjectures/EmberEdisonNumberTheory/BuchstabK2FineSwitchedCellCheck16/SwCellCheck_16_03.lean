import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_16_03 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_12 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 12).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_13 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 13).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_14 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 14).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_15 : checkCellSlice inv128Val 16 4 8 ((chunk16.certs.drop 15).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_16_03_ok : ∀ c ∈ (chunk16.certs.drop 12).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 12 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_12) (list_take_mem_split 13 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_13) (list_take_mem_split 14 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_14) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_15))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
