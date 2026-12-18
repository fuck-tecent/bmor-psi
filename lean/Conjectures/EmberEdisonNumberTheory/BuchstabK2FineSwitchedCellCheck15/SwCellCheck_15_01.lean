import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_15_01 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 4).take 1) [] = true := by decide +kernel
private theorem c_5 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 5).take 1) [] = true := by decide +kernel
private theorem c_6 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 6).take 1) [] = true := by decide +kernel
private theorem c_7 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 7).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_01_ok : ∀ c ∈ (chunk15.certs.drop 4).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 4 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_6) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
