import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Div07 (layout only)
-- merged from Root14 (layout only)
private theorem hRoot_3_65 : RootOK 3 65 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_R1_0 : CacheVal (projR1RawSub 3 65 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_R1_1 : CacheVal (projR1RawSub 3 65 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_R1_2 : CacheVal (projR1RawSub 3 65 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_R1_3 : CacheVal (projR1RawSub 3 65 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_65_R1_0.val cH_3_65_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_65_R1_2.val cH_3_65_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_0 : CacheVal (projR2RawSub 3 65 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_1 : CacheVal (projR2RawSub 3 65 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_2 : CacheVal (projR2RawSub 3 65 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_3 : CacheVal (projR2RawSub 3 65 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_4 : CacheVal (projR2RawSub 3 65 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_5 : CacheVal (projR2RawSub 3 65 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_6 : CacheVal (projR2RawSub 3 65 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_7 : CacheVal (projR2RawSub 3 65 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_0_exp : CacheVal (expandRowsL (bandSBit 3 65 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 16) cH_3_65_0_0.val cH_3_65_0_1.val) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 16) cH_3_65_0_2.val cH_3_65_0_3.val)) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 16) cH_3_65_0_4.val cH_3_65_0_5.val) (catRowsL (bandSBit 3 65 0 * (1 <<< (14 - 3)) * 16) cH_3_65_0_6.val cH_3_65_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_1_0 : CacheVal (projR2RawSub 3 65 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_1_1 : CacheVal (projR2RawSub 3 65 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_1_exp : CacheVal (expandRowsL (bandSBit 3 65 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 65 1 * (1 <<< (14 - 3)) * 13) cH_3_65_1_0.val cH_3_65_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_2_0 : CacheVal (projR2RawSub 3 65 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_2_1 : CacheVal (projR2RawSub 3 65 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_3_0 : CacheVal (projR2RawSub 3 65 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_3_1 : CacheVal (projR2RawSub 3 65 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_4_0 : CacheVal (projR2RawSub 3 65 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_4_1 : CacheVal (projR2RawSub 3 65 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_5_0 : CacheVal (projR2RawSub 3 65 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65_6_0 : CacheVal (projR2RawSub 3 65 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_65 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_65_R1_exp.val cH_3_65_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_65_1_exp.val (catRowsL (bandSBit 3 65 2 * (1 <<< (14 - 3)) * 10) cH_3_65_2_0.val cH_3_65_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 65 3 * (1 <<< (14 - 3)) * 8) cH_3_65_3_0.val cH_3_65_3_1.val) (catRowsL (bandSBit 3 65 4 * (1 <<< (14 - 3)) * 7) cH_3_65_4_0.val cH_3_65_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_65_5_0.val cH_3_65_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_65 : CondHist 3 65 8 := mkRootCondC hRoot_3_65 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_65 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_65 cH_3_65_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_65 cH_3_65_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_65 cH_3_65_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_65 cH_3_65_R1_3))) cH_3_65_R1_exp) (expR2 320 126 hRoot_3_65 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_65 cH_3_65_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_65 cH_3_65_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_65 cH_3_65_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_65 cH_3_65_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_65 cH_3_65_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_65 cH_3_65_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_65 cH_3_65_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_65 cH_3_65_0_7)))) cH_3_65_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_65 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_65 cH_3_65_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_65 cH_3_65_1_1)) cH_3_65_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_65 cH_3_65_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_65 cH_3_65_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_65 cH_3_65_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_65 cH_3_65_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_65 cH_3_65_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_65 cH_3_65_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_65 cH_3_65_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_65 cH_3_65_6_0))))) cH_3_65
private theorem hRoot_3_69 : RootOK 3 69 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_R1_0 : CacheVal (projR1RawSub 3 69 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_R1_1 : CacheVal (projR1RawSub 3 69 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_R1_2 : CacheVal (projR1RawSub 3 69 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_R1_3 : CacheVal (projR1RawSub 3 69 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_69_R1_0.val cH_3_69_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_69_R1_2.val cH_3_69_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_0 : CacheVal (projR2RawSub 3 69 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_1 : CacheVal (projR2RawSub 3 69 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_2 : CacheVal (projR2RawSub 3 69 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_3 : CacheVal (projR2RawSub 3 69 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_4 : CacheVal (projR2RawSub 3 69 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_5 : CacheVal (projR2RawSub 3 69 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_6 : CacheVal (projR2RawSub 3 69 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_7 : CacheVal (projR2RawSub 3 69 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_0_exp : CacheVal (expandRowsL (bandSBit 3 69 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 16) cH_3_69_0_0.val cH_3_69_0_1.val) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 16) cH_3_69_0_2.val cH_3_69_0_3.val)) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 16) cH_3_69_0_4.val cH_3_69_0_5.val) (catRowsL (bandSBit 3 69 0 * (1 <<< (14 - 3)) * 16) cH_3_69_0_6.val cH_3_69_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_1_0 : CacheVal (projR2RawSub 3 69 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_1_1 : CacheVal (projR2RawSub 3 69 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_1_exp : CacheVal (expandRowsL (bandSBit 3 69 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 69 1 * (1 <<< (14 - 3)) * 13) cH_3_69_1_0.val cH_3_69_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_2_0 : CacheVal (projR2RawSub 3 69 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_2_1 : CacheVal (projR2RawSub 3 69 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_3_0 : CacheVal (projR2RawSub 3 69 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_3_1 : CacheVal (projR2RawSub 3 69 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_4_0 : CacheVal (projR2RawSub 3 69 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_4_1 : CacheVal (projR2RawSub 3 69 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_5_0 : CacheVal (projR2RawSub 3 69 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69_6_0 : CacheVal (projR2RawSub 3 69 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_69 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_69_R1_exp.val cH_3_69_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_69_1_exp.val (catRowsL (bandSBit 3 69 2 * (1 <<< (14 - 3)) * 10) cH_3_69_2_0.val cH_3_69_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 69 3 * (1 <<< (14 - 3)) * 8) cH_3_69_3_0.val cH_3_69_3_1.val) (catRowsL (bandSBit 3 69 4 * (1 <<< (14 - 3)) * 7) cH_3_69_4_0.val cH_3_69_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_69_5_0.val cH_3_69_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_69 : CondHist 3 69 8 := mkRootCondC hRoot_3_69 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_69 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_69 cH_3_69_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_69 cH_3_69_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_69 cH_3_69_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_69 cH_3_69_R1_3))) cH_3_69_R1_exp) (expR2 320 126 hRoot_3_69 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_69 cH_3_69_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_69 cH_3_69_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_69 cH_3_69_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_69 cH_3_69_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_69 cH_3_69_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_69 cH_3_69_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_69 cH_3_69_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_69 cH_3_69_0_7)))) cH_3_69_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_69 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_69 cH_3_69_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_69 cH_3_69_1_1)) cH_3_69_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_69 cH_3_69_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_69 cH_3_69_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_69 cH_3_69_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_69 cH_3_69_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_69 cH_3_69_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_69 cH_3_69_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_69 cH_3_69_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_69 cH_3_69_6_0))))) cH_3_69
-- Split helpers (grass2333) for the open opt_v3 bundle by Minervaowl7 (MIT license): heavy caches
-- are assembled from per-row and per-coordinate caches, so each declaration needs less memory.
private def consLP_Div07 {β : Type} {F : ℕ → β} {a : ℕ} {xs : List ℕ} (c : CacheVal (F a))
    (rest : CacheVal (xs.map F)) : CacheVal ((a :: xs).map F) :=
  ⟨c.val :: rest.val, by rw [c.eq, rest.eq, List.map_cons]⟩
private def nilLP_Div07 {β : Type} (F : ℕ → β) : CacheVal (([] : List ℕ).map F) := ⟨[], rfl⟩

private def selRowsP_Div07 (d r : ℕ) (cs ws : List ℕ) : List ℕ :=
  List.zipWith (fun c w => if c % d = r then w else 0) cs ws
private theorem sumSelP_Div07 (d r : ℕ) : ∀ (cs ws : List ℕ) (acc : ℕ),
    sumMatchingRowsL d r cs (selRowsP_Div07 d r cs ws) acc = sumMatchingRowsL d r cs ws acc
  | [], _, _ => by simp [selRowsP_Div07, sumMatchingRowsL]
  | _ :: _, [], _ => by simp [selRowsP_Div07, sumMatchingRowsL]
  | c :: cs, w :: ws, acc => by
    have ih := sumSelP_Div07 d r cs ws
    simp only [selRowsP_Div07, List.zipWith_cons_cons] at ih ⊢
    simp only [sumMatchingRowsL, load_eq]
    by_cases h : c % d = r
    · simp only [h, if_true]; exact ih _
    · simp only [h, if_false]; exact ih _
private def divRowFastP_Div07 (tk f d bw wordF r : ℕ) : ℕ :=
  let n1 := tierN1 tk; let rowWF := bw * n1
  let csF := copRes f
  load ((1 <<< rowWF) - 1) fun maskF =>
  if bw = 16 then
    loadList (selRowsP_Div07 d r csF ((List.range csF.length).map fun j => (wordF >>> (rowWF * j)) &&& maskF)) fun rows16 =>
      sumMatchingRowsL d r csF rows16 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (selRowsP_Div07 d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => rwF &&& mEv)) fun evs =>
    loadList (selRowsP_Div07 d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => (rwF >>> bw) &&& mEv)) fun ods =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask
private theorem divRowsEqP_Div07 (tk f d bw wordF : ℕ) :
    computeDivHistFast tk f d bw wordF =
      packRowWordsTreeL (16 * tierN1 tk) (copRes d).length ((copRes d).map (divRowFastP_Div07 tk f d bw wordF)) := by
  unfold computeDivHistFast divRowFastP_Div07
  by_cases h : bw = 16
  · simp only [h, if_true, load_eq, loadList_eq, List.length_map, sumSelP_Div07]
  · simp only [h, if_false, load_eq, loadList_eq, loadPairList_eq, List.length_map, sumSelP_Div07]
private theorem divCacheEqP_Div07 {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L) (vs : List ℕ)
    (hvs : vs = L.map (divRowFastP_Div07 tk f d bw w)) :
    Nat.mul (computeDivHistFast tk f d bw w) 1 = packRowWordsTreeL (16 * tierN1 tk) vs.length vs := by
  show computeDivHistFast tk f d bw w * 1 = _
  rw [Nat.mul_one, divRowsEqP_Div07, hL, hvs, List.length_map]
private def divHistCacheP_Div07 {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L)
    (cs : CacheVal (L.map (divRowFastP_Div07 tk f d bw w)))
    (cp : Cache (packRowWordsTreeL (16 * tierN1 tk) cs.val.length cs.val)) :
    Cache (computeDivHistFast tk f d bw w) :=
  ⟨cp.val, by rw [cp.eq, divCacheEqP_Div07 hL cs.val cs.eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_1 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_2 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_3 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_4 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_5 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_6 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_7 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_8 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_9 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_10 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_11 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_13_12 : CacheVal (divRowFastP_Div07 3 65 13 8 h_3_65.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_13 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (divRowFastP_Div07 3 65 13 8 h_3_65.word)) :=
  consLP_Div07 cHr_3_13_1 (consLP_Div07 cHr_3_13_2 (consLP_Div07 cHr_3_13_3 (consLP_Div07 cHr_3_13_4 (consLP_Div07 cHr_3_13_5 (consLP_Div07 cHr_3_13_6 (consLP_Div07 cHr_3_13_7 (consLP_Div07 cHr_3_13_8 (consLP_Div07 cHr_3_13_9 (consLP_Div07 cHr_3_13_10 (consLP_Div07 cHr_3_13_11 (consLP_Div07 cHr_3_13_12 (nilLP_Div07 _))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_13 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_13.val.length cHs_3_13.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_13 : Cache (computeDivHistFast 3 65 13 8 h_3_65.word) :=
  divHistCacheP_Div07 (by decide) cHs_3_13 cHp_3_13
noncomputable def h_3_13 : CondHist 3 13 16 := mkDivCond h_3_65 (by decide) (by decide) (by decide) (by decide) cH_3_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_5_1 : CacheVal (divRowFastP_Div07 3 65 5 8 h_3_65.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_5_2 : CacheVal (divRowFastP_Div07 3 65 5 8 h_3_65.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_5_3 : CacheVal (divRowFastP_Div07 3 65 5 8 h_3_65.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_5_4 : CacheVal (divRowFastP_Div07 3 65 5 8 h_3_65.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_5 : CacheVal ([1, 2, 3, 4].map (divRowFastP_Div07 3 65 5 8 h_3_65.word)) :=
  consLP_Div07 cHr_3_5_1 (consLP_Div07 cHr_3_5_2 (consLP_Div07 cHr_3_5_3 (consLP_Div07 cHr_3_5_4 (nilLP_Div07 _))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_5 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_5.val.length cHs_3_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_5 : Cache (computeDivHistFast 3 65 5 8 h_3_65.word) :=
  divHistCacheP_Div07 (by decide) cHs_3_5 cHp_3_5
noncomputable def h_3_5 : CondHist 3 5 16 := mkDivCond h_3_65 (by decide) (by decide) (by decide) (by decide) cH_3_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_1 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_2 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_3 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_4 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_5 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_6 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_7 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_8 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_9 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_10 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_11 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_12 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_13 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_14 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_15 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_16 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_17 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_18 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_19 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_20 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 20) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_21 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 21) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_23_22 : CacheVal (divRowFastP_Div07 3 69 23 8 h_3_69.word 22) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_23 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22].map (divRowFastP_Div07 3 69 23 8 h_3_69.word)) :=
  consLP_Div07 cHr_3_23_1 (consLP_Div07 cHr_3_23_2 (consLP_Div07 cHr_3_23_3 (consLP_Div07 cHr_3_23_4 (consLP_Div07 cHr_3_23_5 (consLP_Div07 cHr_3_23_6 (consLP_Div07 cHr_3_23_7 (consLP_Div07 cHr_3_23_8 (consLP_Div07 cHr_3_23_9 (consLP_Div07 cHr_3_23_10 (consLP_Div07 cHr_3_23_11 (consLP_Div07 cHr_3_23_12 (consLP_Div07 cHr_3_23_13 (consLP_Div07 cHr_3_23_14 (consLP_Div07 cHr_3_23_15 (consLP_Div07 cHr_3_23_16 (consLP_Div07 cHr_3_23_17 (consLP_Div07 cHr_3_23_18 (consLP_Div07 cHr_3_23_19 (consLP_Div07 cHr_3_23_20 (consLP_Div07 cHr_3_23_21 (consLP_Div07 cHr_3_23_22 (nilLP_Div07 _))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_23 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_23.val.length cHs_3_23.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_23 : Cache (computeDivHistFast 3 69 23 8 h_3_69.word) :=
  divHistCacheP_Div07 (by decide) cHs_3_23 cHp_3_23
noncomputable def h_3_23 : CondHist 3 23 16 := mkDivCond h_3_69 (by decide) (by decide) (by decide) (by decide) cH_3_23
-- merged from Root12 (layout only)
private theorem hRoot_2_63 : RootOK 2 63 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_R1_0 : CacheVal (projR1RawSub 2 63 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_R1_1 : CacheVal (projR1RawSub 2 63 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_R1_2 : CacheVal (projR1RawSub 2 63 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_R1_3 : CacheVal (projR1RawSub 2 63 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_63_R1_0.val cH_2_63_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_63_R1_2.val cH_2_63_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_0 : CacheVal (projR2RawSub 2 63 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_1 : CacheVal (projR2RawSub 2 63 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_2 : CacheVal (projR2RawSub 2 63 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_3 : CacheVal (projR2RawSub 2 63 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_4 : CacheVal (projR2RawSub 2 63 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_5 : CacheVal (projR2RawSub 2 63 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_6 : CacheVal (projR2RawSub 2 63 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_7 : CacheVal (projR2RawSub 2 63 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_0_exp : CacheVal (expandRowsL (bandSBit 2 63 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 16) cH_2_63_0_0.val cH_2_63_0_1.val) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 16) cH_2_63_0_2.val cH_2_63_0_3.val)) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 16) cH_2_63_0_4.val cH_2_63_0_5.val) (catRowsL (bandSBit 2 63 0 * (1 <<< (14 - 2)) * 16) cH_2_63_0_6.val cH_2_63_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_1_0 : CacheVal (projR2RawSub 2 63 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_1_1 : CacheVal (projR2RawSub 2 63 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_1_exp : CacheVal (expandRowsL (bandSBit 2 63 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 63 1 * (1 <<< (14 - 2)) * 13) cH_2_63_1_0.val cH_2_63_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_2_0 : CacheVal (projR2RawSub 2 63 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_2_1 : CacheVal (projR2RawSub 2 63 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_2_exp : CacheVal (expandRowsL (bandSBit 2 63 2) (19 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 63 2 * (1 <<< (14 - 2)) * 10) cH_2_63_2_0.val cH_2_63_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_3_0 : CacheVal (projR2RawSub 2 63 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_3_1 : CacheVal (projR2RawSub 2 63 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_4_0 : CacheVal (projR2RawSub 2 63 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_4_1 : CacheVal (projR2RawSub 2 63 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_5_0 : CacheVal (projR2RawSub 2 63 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63_6_0 : CacheVal (projR2RawSub 2 63 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_63 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_63_R1_exp.val cH_2_63_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_63_1_exp.val cH_2_63_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 63 3 * (1 <<< (14 - 2)) * 8) cH_2_63_3_0.val cH_2_63_3_1.val) (catRowsL (bandSBit 2 63 4 * (1 <<< (14 - 2)) * 7) cH_2_63_4_0.val cH_2_63_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_63_5_0.val cH_2_63_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_63 : CondHist 2 63 8 := mkRootCondC hRoot_2_63 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_63 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_63 cH_2_63_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_63 cH_2_63_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_63 cH_2_63_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_63 cH_2_63_R1_3))) cH_2_63_R1_exp) (expR2 320 126 hRoot_2_63 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_63 cH_2_63_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_63 cH_2_63_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_63 cH_2_63_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_63 cH_2_63_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_63 cH_2_63_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_63 cH_2_63_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_63 cH_2_63_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_63 cH_2_63_0_7)))) cH_2_63_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_63 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_63 cH_2_63_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_63 cH_2_63_1_1)) cH_2_63_1_exp) (expR2 472 19 hRoot_2_63 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_63 cH_2_63_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_63 cH_2_63_2_1)) cH_2_63_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_63 cH_2_63_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_63 cH_2_63_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_63 cH_2_63_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_63 cH_2_63_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_63 cH_2_63_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_63 cH_2_63_6_0))))) cH_2_63
-- Split helpers (grass2333) for the open opt_v3 bundle by Minervaowl7 (MIT license): heavy caches
-- are assembled from per-row and per-coordinate caches, so each declaration needs less memory.
private def consLP {β : Type} {F : ℕ → β} {a : ℕ} {xs : List ℕ} (c : CacheVal (F a))
    (rest : CacheVal (xs.map F)) : CacheVal ((a :: xs).map F) :=
  ⟨c.val :: rest.val, by rw [c.eq, rest.eq, List.map_cons]⟩
private def nilLP {β : Type} (F : ℕ → β) : CacheVal (([] : List ℕ).map F) := ⟨[], rfl⟩

private def selRowsP (d r : ℕ) (cs ws : List ℕ) : List ℕ :=
  List.zipWith (fun c w => if c % d = r then w else 0) cs ws
private theorem sumSelP (d r : ℕ) : ∀ (cs ws : List ℕ) (acc : ℕ),
    sumMatchingRowsL d r cs (selRowsP d r cs ws) acc = sumMatchingRowsL d r cs ws acc
  | [], _, _ => by simp [selRowsP, sumMatchingRowsL]
  | _ :: _, [], _ => by simp [selRowsP, sumMatchingRowsL]
  | c :: cs, w :: ws, acc => by
    have ih := sumSelP d r cs ws
    simp only [selRowsP, List.zipWith_cons_cons] at ih ⊢
    simp only [sumMatchingRowsL, load_eq]
    by_cases h : c % d = r
    · simp only [h, if_true]; exact ih _
    · simp only [h, if_false]; exact ih _
private def divRowFastP (tk f d bw wordF r : ℕ) : ℕ :=
  let n1 := tierN1 tk; let rowWF := bw * n1
  let csF := copRes f
  load ((1 <<< rowWF) - 1) fun maskF =>
  if bw = 16 then
    loadList (selRowsP d r csF ((List.range csF.length).map fun j => (wordF >>> (rowWF * j)) &&& maskF)) fun rows16 =>
      sumMatchingRowsL d r csF rows16 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (selRowsP d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => rwF &&& mEv)) fun evs =>
    loadList (selRowsP d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => (rwF >>> bw) &&& mEv)) fun ods =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask
private theorem divRowsEqP (tk f d bw wordF : ℕ) :
    computeDivHistFast tk f d bw wordF =
      packRowWordsTreeL (16 * tierN1 tk) (copRes d).length ((copRes d).map (divRowFastP tk f d bw wordF)) := by
  unfold computeDivHistFast divRowFastP
  by_cases h : bw = 16
  · simp only [h, if_true, load_eq, loadList_eq, List.length_map, sumSelP]
  · simp only [h, if_false, load_eq, loadList_eq, loadPairList_eq, List.length_map, sumSelP]
private theorem divCacheEqP {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L) (vs : List ℕ)
    (hvs : vs = L.map (divRowFastP tk f d bw w)) :
    Nat.mul (computeDivHistFast tk f d bw w) 1 = packRowWordsTreeL (16 * tierN1 tk) vs.length vs := by
  show computeDivHistFast tk f d bw w * 1 = _
  rw [Nat.mul_one, divRowsEqP, hL, hvs, List.length_map]
private def divHistCacheP {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L)
    (cs : CacheVal (L.map (divRowFastP tk f d bw w)))
    (cp : Cache (packRowWordsTreeL (16 * tierN1 tk) cs.val.length cs.val)) :
    Cache (computeDivHistFast tk f d bw w) :=
  ⟨cp.val, by rw [cp.eq, divCacheEqP hL cs.val cs.eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_1 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_2 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_4 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_5 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_8 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_10 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_11 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_13 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_16 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_17 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_19 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_21_20 : CacheVal (divRowFastP 2 63 21 8 h_2_63.word 20) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_21 : CacheVal ([1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20].map (divRowFastP 2 63 21 8 h_2_63.word)) :=
  consLP cHr_2_21_1 (consLP cHr_2_21_2 (consLP cHr_2_21_4 (consLP cHr_2_21_5 (consLP cHr_2_21_8 (consLP cHr_2_21_10 (consLP cHr_2_21_11 (consLP cHr_2_21_13 (consLP cHr_2_21_16 (consLP cHr_2_21_17 (consLP cHr_2_21_19 (consLP cHr_2_21_20 (nilLP _))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_21 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_21.val.length cHs_2_21.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_21 : Cache (computeDivHistFast 2 63 21 8 h_2_63.word) :=
  divHistCacheP (by decide) cHs_2_21 cHp_2_21
noncomputable def h_2_21 : CondHist 2 21 16 := mkDivCond h_2_63 (by decide) (by decide) (by decide) (by decide) cH_2_21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_1 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_2 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_4 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_5 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_7 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_9_8 : CacheVal (divRowFastP 2 63 9 8 h_2_63.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_9 : CacheVal ([1, 2, 4, 5, 7, 8].map (divRowFastP 2 63 9 8 h_2_63.word)) :=
  consLP cHr_2_9_1 (consLP cHr_2_9_2 (consLP cHr_2_9_4 (consLP cHr_2_9_5 (consLP cHr_2_9_7 (consLP cHr_2_9_8 (nilLP _))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_9 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_9.val.length cHs_2_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_9 : Cache (computeDivHistFast 2 63 9 8 h_2_63.word) :=
  divHistCacheP (by decide) cHs_2_9 cHp_2_9
noncomputable def h_2_9 : CondHist 2 9 16 := mkDivCond h_2_63 (by decide) (by decide) (by decide) (by decide) cH_2_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_1 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_2 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_3 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_4 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_5 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_7_6 : CacheVal (divRowFastP 2 21 7 16 h_2_21.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_7 : CacheVal ([1, 2, 3, 4, 5, 6].map (divRowFastP 2 21 7 16 h_2_21.word)) :=
  consLP cHr_2_7_1 (consLP cHr_2_7_2 (consLP cHr_2_7_3 (consLP cHr_2_7_4 (consLP cHr_2_7_5 (consLP cHr_2_7_6 (nilLP _))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_7 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_7.val.length cHs_2_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_7 : Cache (computeDivHistFast 2 21 7 16 h_2_21.word) :=
  divHistCacheP (by decide) cHs_2_7 cHp_2_7
noncomputable def h_2_7 : CondHist 2 7 16 := mkDivCond h_2_21 (by decide) (by decide) (by decide) (by decide) cH_2_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_3_1 : CacheVal (divRowFastP 2 9 3 16 h_2_9.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_3_2 : CacheVal (divRowFastP 2 9 3 16 h_2_9.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_3 : CacheVal ([1, 2].map (divRowFastP 2 9 3 16 h_2_9.word)) :=
  consLP cHr_2_3_1 (consLP cHr_2_3_2 (nilLP _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_3 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_3.val.length cHs_2_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_3 : Cache (computeDivHistFast 2 9 3 16 h_2_9.word) :=
  divHistCacheP (by decide) cHs_2_3 cHp_2_3
noncomputable def h_2_3 : CondHist 2 3 16 := mkDivCond h_2_9 (by decide) (by decide) (by decide) (by decide) cH_2_3
end Task4791Bundle
