import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk14

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_14_16 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_64 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 64).take 1) [] = true := by decide +kernel
private theorem c_65 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 65).take 1) [] = true := by decide +kernel
private theorem c_66 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 66).take 1) [] = true := by decide +kernel
private theorem c_67 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 67).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_16_ok : ∀ c ∈ (chunk14.certs.drop 64).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 64 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_64) (list_take_mem_split 65 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_65) (list_take_mem_split 66 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_66) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_67))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
