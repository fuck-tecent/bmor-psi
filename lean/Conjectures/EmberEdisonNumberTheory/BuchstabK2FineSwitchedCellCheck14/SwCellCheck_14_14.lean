import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk14

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_14_14 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_56 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 56).take 1) [] = true := by decide +kernel
private theorem c_57 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 57).take 1) [] = true := by decide +kernel
private theorem c_58 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 58).take 1) [] = true := by decide +kernel
private theorem c_59 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 59).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_14_ok : ∀ c ∈ (chunk14.certs.drop 56).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 56 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_56) (list_take_mem_split 57 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_57) (list_take_mem_split 58 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_58) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_59))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
