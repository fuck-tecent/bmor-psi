import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_15_00 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 0).take 1) [] = true := by decide +kernel
private theorem c_1 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 1).take 1) [] = true := by decide +kernel
private theorem c_2 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 2).take 1) [] = true := by decide +kernel
private theorem c_3 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 3).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_00_ok : ∀ c ∈ (chunk15.certs.drop 0).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 0 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_2) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
