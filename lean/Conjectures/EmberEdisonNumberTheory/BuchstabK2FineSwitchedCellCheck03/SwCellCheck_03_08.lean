import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk03

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_03_08 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_128 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 128).take 1) ((missIds_03.drop 128).take 1) = true := by decide +kernel
private theorem c_129 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 129).take 1) ((missIds_03.drop 129).take 1) = true := by decide +kernel
private theorem c_130 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 130).take 1) ((missIds_03.drop 130).take 1) = true := by decide +kernel
private theorem c_131 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 131).take 1) ((missIds_03.drop 131).take 1) = true := by decide +kernel

theorem swCellCheck_03_08_ok : ∀ c ∈ (chunk03.certs.drop 128).take 4, CellCheckValid inv128Val 3 c :=
  (list_take_mem_split 128 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_128) (list_take_mem_split 129 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_129) (list_take_mem_split 130 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_130) (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_131))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
