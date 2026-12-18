import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_15_07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_28 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 28).take 1) [] = true := by decide +kernel
private theorem c_29 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 29).take 1) [] = true := by decide +kernel
private theorem c_30 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 30).take 1) [] = true := by decide +kernel
private theorem c_31 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 31).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_07_ok : ∀ c ∈ (chunk15.certs.drop 28).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 28 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_28) (list_take_mem_split 29 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_29) (list_take_mem_split 30 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_30) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_31))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
