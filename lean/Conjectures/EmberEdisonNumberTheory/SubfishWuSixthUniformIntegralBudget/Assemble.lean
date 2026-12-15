import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock00.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock01.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock02.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock03.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock04.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock05.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock06.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock07.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock08.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock09.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock10.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock11.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock12.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock13.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock14.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock15.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock16.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock17.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock18.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock19.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock20.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock21.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock22.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock23.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock24.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock25.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock26.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock27.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock28.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock29.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock30.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock31.GridBlock
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPaymentBudget.Payments

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthCertificate.lean
-/

noncomputable section
namespace WuPaper.R2Xi.SixthContinuous

theorem all_panels_paid (i : ℕ) (hi : i < 1024) : payment i ≤ panelBound i := by
  have hj : i % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hb : i/32 < 32 := by omega
  have hh (b : Fin 32) : payment (32*b.val+i % 32) ≤ panelBound (32*b.val+i % 32) := by
    fin_cases b
    · exact grid_block_00 ⟨i % 32,hj⟩
    · exact grid_block_01 ⟨i % 32,hj⟩
    · exact grid_block_02 ⟨i % 32,hj⟩
    · exact grid_block_03 ⟨i % 32,hj⟩
    · exact grid_block_04 ⟨i % 32,hj⟩
    · exact grid_block_05 ⟨i % 32,hj⟩
    · exact grid_block_06 ⟨i % 32,hj⟩
    · exact grid_block_07 ⟨i % 32,hj⟩
    · exact grid_block_08 ⟨i % 32,hj⟩
    · exact grid_block_09 ⟨i % 32,hj⟩
    · exact grid_block_10 ⟨i % 32,hj⟩
    · exact grid_block_11 ⟨i % 32,hj⟩
    · exact grid_block_12 ⟨i % 32,hj⟩
    · exact grid_block_13 ⟨i % 32,hj⟩
    · exact grid_block_14 ⟨i % 32,hj⟩
    · exact grid_block_15 ⟨i % 32,hj⟩
    · exact grid_block_16 ⟨i % 32,hj⟩
    · exact grid_block_17 ⟨i % 32,hj⟩
    · exact grid_block_18 ⟨i % 32,hj⟩
    · exact grid_block_19 ⟨i % 32,hj⟩
    · exact grid_block_20 ⟨i % 32,hj⟩
    · exact grid_block_21 ⟨i % 32,hj⟩
    · exact grid_block_22 ⟨i % 32,hj⟩
    · exact grid_block_23 ⟨i % 32,hj⟩
    · exact grid_block_24 ⟨i % 32,hj⟩
    · exact grid_block_25 ⟨i % 32,hj⟩
    · exact grid_block_26 ⟨i % 32,hj⟩
    · exact grid_block_27 ⟨i % 32,hj⟩
    · exact grid_block_28 ⟨i % 32,hj⟩
    · exact grid_block_29 ⟨i % 32,hj⟩
    · exact grid_block_30 ⟨i % 32,hj⟩
    · exact grid_block_31 ⟨i % 32,hj⟩
  have he : 32*(i/32)+i % 32=i := by omega
  simpa only [he] using hh ⟨i/32,hb⟩

theorem sixth_gain_lower : (283:ℝ)/5000 ≤ continuousIntegral :=
  uniform_certificate all_panels_paid payment_total

end WuPaper.R2Xi.SixthContinuous
