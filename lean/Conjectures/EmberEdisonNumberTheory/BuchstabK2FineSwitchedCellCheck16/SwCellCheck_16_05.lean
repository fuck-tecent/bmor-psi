import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_16_05 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 100000 in
private theorem c_20 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 20).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_21 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 21).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_22 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 22).take 1) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem c_23 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 23).take 1) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem swCellCheck_16_05_ok : ∀ c ∈ (chunk16.certs.drop 20).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 20 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_20) (list_take_mem_split 21 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_21) (list_take_mem_split 22 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_22) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_23))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
