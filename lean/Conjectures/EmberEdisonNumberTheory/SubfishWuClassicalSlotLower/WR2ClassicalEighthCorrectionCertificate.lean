import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock000
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock001
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock002
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock003
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock004
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock005
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock006
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock007
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock008
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock009
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock010
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock011
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock012
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock013
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock014
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock015
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock016
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock017
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock018
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock019
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock020
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock021
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock022
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock023
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock024
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock025
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock026
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock027
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock028
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock029
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock030
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionGridBlock031

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalEighthCorrectionCertificate.lean
-/

noncomputable section
namespace WuPaper.ClassicalEighthCorrection
open Finset
set_option maxHeartbeats 4000000 in
theorem all_paid (i : ℕ) (hi : i < 512) : step*payment (i) ≤ cellPayment (point (i)) (point ((i)+1)) := by
  have hj : i % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hb : i/16 < 32 := by omega
  have hh (b : Fin 32) : step*payment (16*b.val+i % 16) ≤ cellPayment (point (16*b.val+i % 16)) (point ((16*b.val+i % 16)+1)) := by
    fin_cases b
    · exact grid_block_000 ⟨i % 16,hj⟩
    · exact grid_block_001 ⟨i % 16,hj⟩
    · exact grid_block_002 ⟨i % 16,hj⟩
    · exact grid_block_003 ⟨i % 16,hj⟩
    · exact grid_block_004 ⟨i % 16,hj⟩
    · exact grid_block_005 ⟨i % 16,hj⟩
    · exact grid_block_006 ⟨i % 16,hj⟩
    · exact grid_block_007 ⟨i % 16,hj⟩
    · exact grid_block_008 ⟨i % 16,hj⟩
    · exact grid_block_009 ⟨i % 16,hj⟩
    · exact grid_block_010 ⟨i % 16,hj⟩
    · exact grid_block_011 ⟨i % 16,hj⟩
    · exact grid_block_012 ⟨i % 16,hj⟩
    · exact grid_block_013 ⟨i % 16,hj⟩
    · exact grid_block_014 ⟨i % 16,hj⟩
    · exact grid_block_015 ⟨i % 16,hj⟩
    · exact grid_block_016 ⟨i % 16,hj⟩
    · exact grid_block_017 ⟨i % 16,hj⟩
    · exact grid_block_018 ⟨i % 16,hj⟩
    · exact grid_block_019 ⟨i % 16,hj⟩
    · exact grid_block_020 ⟨i % 16,hj⟩
    · exact grid_block_021 ⟨i % 16,hj⟩
    · exact grid_block_022 ⟨i % 16,hj⟩
    · exact grid_block_023 ⟨i % 16,hj⟩
    · exact grid_block_024 ⟨i % 16,hj⟩
    · exact grid_block_025 ⟨i % 16,hj⟩
    · exact grid_block_026 ⟨i % 16,hj⟩
    · exact grid_block_027 ⟨i % 16,hj⟩
    · exact grid_block_028 ⟨i % 16,hj⟩
    · exact grid_block_029 ⟨i % 16,hj⟩
    · exact grid_block_030 ⟨i % 16,hj⟩
    · exact grid_block_031 ⟨i % 16,hj⟩
  have he : 16*(i/16)+i % 16=i := by omega
  simpa only [he] using hh ⟨i/16,hb⟩
theorem correction_lower : (194378:ℝ)/10000000 ≤ 8*(U8CanonicalMother.L-U8CanonicalMother.I) := by
  apply le_trans _ (uniform_lower payment all_paid)
  simp only [payment,← sum_div,← Nat.cast_sum,numerator_sum]
  norm_num [point,step,a,b,OriginalU8.SymbolicSmallGain.a,OriginalU8.SymbolicSmallGain.b]
end WuPaper.ClassicalEighthCorrection
