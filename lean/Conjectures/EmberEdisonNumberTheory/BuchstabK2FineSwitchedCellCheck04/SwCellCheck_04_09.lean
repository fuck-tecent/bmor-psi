import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk04

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_04_09 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_144 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 144).take 1) ((missIds_04.drop 144).take 1) = true := by decide +kernel
private theorem c_145 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 145).take 1) ((missIds_04.drop 145).take 1) = true := by decide +kernel
private theorem c_146 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 146).take 1) ((missIds_04.drop 146).take 1) = true := by decide +kernel
private theorem c_147 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 147).take 1) ((missIds_04.drop 147).take 1) = true := by decide +kernel
private theorem c_148 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 148).take 1) ((missIds_04.drop 148).take 1) = true := by decide +kernel
private theorem c_149 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 149).take 1) ((missIds_04.drop 149).take 1) = true := by decide +kernel
private theorem c_150 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 150).take 1) ((missIds_04.drop 150).take 1) = true := by decide +kernel
private theorem c_151 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 151).take 1) ((missIds_04.drop 151).take 1) = true := by decide +kernel
private theorem c_152 : checkCellSlice inv128Val 4 16 16 ((chunk04.certs.drop 152).take 1) ((missIds_04.drop 152).take 1) = true := by decide +kernel

theorem swCellCheck_04_09_ok : ∀ c ∈ (chunk04.certs.drop 144).take 9, CellCheckValid inv128Val 4 c :=
  (list_take_mem_split 144 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_144) (list_take_mem_split 145 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_145) (list_take_mem_split 146 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_146) (list_take_mem_split 147 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_147) (list_take_mem_split 148 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_148) (list_take_mem_split 149 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_149) (list_take_mem_split 150 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_150) (list_take_mem_split 151 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_151) (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_152)))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
