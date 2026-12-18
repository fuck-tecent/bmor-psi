import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_16_13 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_52 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 52).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_53 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 53).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_54 : checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 54).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_55 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 55).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_16_13_ok : ∀ c ∈ (chunk16.certs.drop 52).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 52 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_52) (list_take_mem_split 53 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_53) (list_take_mem_split 54 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_54) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_55))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
