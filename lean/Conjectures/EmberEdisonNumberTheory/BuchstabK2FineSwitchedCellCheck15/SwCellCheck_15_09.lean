import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_15_09 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_36 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 36).take 1) [] = true := by decide +kernel
private theorem c_37 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 37).take 1) [] = true := by decide +kernel
private theorem c_38 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 38).take 1) [] = true := by decide +kernel
private theorem c_39 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 39).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_09_ok : ∀ c ∈ (chunk15.certs.drop 36).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 36 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_36) (list_take_mem_split 37 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_37) (list_take_mem_split 38 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_38) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_39))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
