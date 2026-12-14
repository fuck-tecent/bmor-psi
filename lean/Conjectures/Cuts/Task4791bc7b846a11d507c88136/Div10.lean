import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root18 (layout only)
private theorem hRoot_3_95 : RootOK 3 95 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_R1_0 : CacheVal (projR1RawSub 3 95 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_R1_1 : CacheVal (projR1RawSub 3 95 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_R1_2 : CacheVal (projR1RawSub 3 95 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_R1_3 : CacheVal (projR1RawSub 3 95 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_95_R1_0.val cH_3_95_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_95_R1_2.val cH_3_95_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_0 : CacheVal (projR2RawSub 3 95 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_1 : CacheVal (projR2RawSub 3 95 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_2 : CacheVal (projR2RawSub 3 95 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_3 : CacheVal (projR2RawSub 3 95 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_4 : CacheVal (projR2RawSub 3 95 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_5 : CacheVal (projR2RawSub 3 95 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_6 : CacheVal (projR2RawSub 3 95 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_7 : CacheVal (projR2RawSub 3 95 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_0_exp : CacheVal (expandRowsL (bandSBit 3 95 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 16) cH_3_95_0_0.val cH_3_95_0_1.val) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 16) cH_3_95_0_2.val cH_3_95_0_3.val)) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 16) cH_3_95_0_4.val cH_3_95_0_5.val) (catRowsL (bandSBit 3 95 0 * (1 <<< (14 - 3)) * 16) cH_3_95_0_6.val cH_3_95_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_1_0 : CacheVal (projR2RawSub 3 95 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_1_1 : CacheVal (projR2RawSub 3 95 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_1_exp : CacheVal (expandRowsL (bandSBit 3 95 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 95 1 * (1 <<< (14 - 3)) * 13) cH_3_95_1_0.val cH_3_95_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_2_0 : CacheVal (projR2RawSub 3 95 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_2_1 : CacheVal (projR2RawSub 3 95 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_3_0 : CacheVal (projR2RawSub 3 95 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_3_1 : CacheVal (projR2RawSub 3 95 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_4_0 : CacheVal (projR2RawSub 3 95 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_4_1 : CacheVal (projR2RawSub 3 95 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_5_0 : CacheVal (projR2RawSub 3 95 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95_6_0 : CacheVal (projR2RawSub 3 95 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_95 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_95_R1_exp.val cH_3_95_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_95_1_exp.val (catRowsL (bandSBit 3 95 2 * (1 <<< (14 - 3)) * 10) cH_3_95_2_0.val cH_3_95_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 95 3 * (1 <<< (14 - 3)) * 8) cH_3_95_3_0.val cH_3_95_3_1.val) (catRowsL (bandSBit 3 95 4 * (1 <<< (14 - 3)) * 7) cH_3_95_4_0.val cH_3_95_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_95_5_0.val cH_3_95_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_95 : CondHist 3 95 8 := mkRootCondC hRoot_3_95 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_95 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_95 cH_3_95_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_95 cH_3_95_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_95 cH_3_95_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_95 cH_3_95_R1_3))) cH_3_95_R1_exp) (expR2 320 126 hRoot_3_95 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_95 cH_3_95_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_95 cH_3_95_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_95 cH_3_95_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_95 cH_3_95_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_95 cH_3_95_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_95 cH_3_95_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_95 cH_3_95_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_95 cH_3_95_0_7)))) cH_3_95_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_95 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_95 cH_3_95_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_95 cH_3_95_1_1)) cH_3_95_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_95 cH_3_95_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_95 cH_3_95_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_95 cH_3_95_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_95 cH_3_95_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_95 cH_3_95_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_95 cH_3_95_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_95 cH_3_95_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_95 cH_3_95_6_0))))) cH_3_95
private theorem hRoot_3_99 : RootOK 3 99 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_R1_0 : CacheVal (projR1RawSub 3 99 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_R1_1 : CacheVal (projR1RawSub 3 99 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_R1_2 : CacheVal (projR1RawSub 3 99 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_R1_3 : CacheVal (projR1RawSub 3 99 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_99_R1_0.val cH_3_99_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_99_R1_2.val cH_3_99_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_0 : CacheVal (projR2RawSub 3 99 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_1 : CacheVal (projR2RawSub 3 99 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_2 : CacheVal (projR2RawSub 3 99 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_3 : CacheVal (projR2RawSub 3 99 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_4 : CacheVal (projR2RawSub 3 99 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_5 : CacheVal (projR2RawSub 3 99 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_6 : CacheVal (projR2RawSub 3 99 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_7 : CacheVal (projR2RawSub 3 99 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_0_exp : CacheVal (expandRowsL (bandSBit 3 99 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 16) cH_3_99_0_0.val cH_3_99_0_1.val) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 16) cH_3_99_0_2.val cH_3_99_0_3.val)) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 16) cH_3_99_0_4.val cH_3_99_0_5.val) (catRowsL (bandSBit 3 99 0 * (1 <<< (14 - 3)) * 16) cH_3_99_0_6.val cH_3_99_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_1_0 : CacheVal (projR2RawSub 3 99 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_1_1 : CacheVal (projR2RawSub 3 99 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_1_exp : CacheVal (expandRowsL (bandSBit 3 99 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 99 1 * (1 <<< (14 - 3)) * 13) cH_3_99_1_0.val cH_3_99_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_2_0 : CacheVal (projR2RawSub 3 99 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_2_1 : CacheVal (projR2RawSub 3 99 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_3_0 : CacheVal (projR2RawSub 3 99 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_3_1 : CacheVal (projR2RawSub 3 99 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_4_0 : CacheVal (projR2RawSub 3 99 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_4_1 : CacheVal (projR2RawSub 3 99 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_5_0 : CacheVal (projR2RawSub 3 99 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99_6_0 : CacheVal (projR2RawSub 3 99 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_99 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_99_R1_exp.val cH_3_99_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_99_1_exp.val (catRowsL (bandSBit 3 99 2 * (1 <<< (14 - 3)) * 10) cH_3_99_2_0.val cH_3_99_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 99 3 * (1 <<< (14 - 3)) * 8) cH_3_99_3_0.val cH_3_99_3_1.val) (catRowsL (bandSBit 3 99 4 * (1 <<< (14 - 3)) * 7) cH_3_99_4_0.val cH_3_99_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_99_5_0.val cH_3_99_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_99 : CondHist 3 99 8 := mkRootCondC hRoot_3_99 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_99 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_99 cH_3_99_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_99 cH_3_99_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_99 cH_3_99_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_99 cH_3_99_R1_3))) cH_3_99_R1_exp) (expR2 320 126 hRoot_3_99 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_99 cH_3_99_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_99 cH_3_99_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_99 cH_3_99_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_99 cH_3_99_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_99 cH_3_99_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_99 cH_3_99_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_99 cH_3_99_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_99 cH_3_99_0_7)))) cH_3_99_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_99 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_99 cH_3_99_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_99 cH_3_99_1_1)) cH_3_99_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_99 cH_3_99_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_99 cH_3_99_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_99 cH_3_99_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_99 cH_3_99_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_99 cH_3_99_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_99 cH_3_99_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_99 cH_3_99_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_99 cH_3_99_6_0))))) cH_3_99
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
noncomputable def cHr_3_31_1 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_2 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_3 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_4 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_5 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_6 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_7 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_8 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_9 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_10 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_11 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_12 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_13 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_14 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_15 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_16 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_17 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_18 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_19 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_20 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 20) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_21 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 21) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_22 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 22) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_23 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 23) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_24 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 24) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_25 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 25) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_26 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_27 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 27) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_28 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 28) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_29 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 29) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_31_30 : CacheVal (divRowFastP 3 93 31 8 h_3_93.word 30) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_31 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].map (divRowFastP 3 93 31 8 h_3_93.word)) :=
  consLP cHr_3_31_1 (consLP cHr_3_31_2 (consLP cHr_3_31_3 (consLP cHr_3_31_4 (consLP cHr_3_31_5 (consLP cHr_3_31_6 (consLP cHr_3_31_7 (consLP cHr_3_31_8 (consLP cHr_3_31_9 (consLP cHr_3_31_10 (consLP cHr_3_31_11 (consLP cHr_3_31_12 (consLP cHr_3_31_13 (consLP cHr_3_31_14 (consLP cHr_3_31_15 (consLP cHr_3_31_16 (consLP cHr_3_31_17 (consLP cHr_3_31_18 (consLP cHr_3_31_19 (consLP cHr_3_31_20 (consLP cHr_3_31_21 (consLP cHr_3_31_22 (consLP cHr_3_31_23 (consLP cHr_3_31_24 (consLP cHr_3_31_25 (consLP cHr_3_31_26 (consLP cHr_3_31_27 (consLP cHr_3_31_28 (consLP cHr_3_31_29 (consLP cHr_3_31_30 (nilLP _))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_31 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_31.val.length cHs_3_31.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_31 : Cache (computeDivHistFast 3 93 31 8 h_3_93.word) :=
  divHistCacheP (by decide) cHs_3_31 cHp_3_31
noncomputable def h_3_31 : CondHist 3 31 16 := mkDivCond h_3_93 (by decide) (by decide) (by decide) (by decide) cH_3_31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_1 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_2 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_3 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_4 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_5 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_6 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_7 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_8 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_9 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_10 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_11 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_12 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_13 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_14 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_15 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_16 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_17 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_19_18 : CacheVal (divRowFastP 3 95 19 8 h_3_95.word 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_19 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].map (divRowFastP 3 95 19 8 h_3_95.word)) :=
  consLP cHr_3_19_1 (consLP cHr_3_19_2 (consLP cHr_3_19_3 (consLP cHr_3_19_4 (consLP cHr_3_19_5 (consLP cHr_3_19_6 (consLP cHr_3_19_7 (consLP cHr_3_19_8 (consLP cHr_3_19_9 (consLP cHr_3_19_10 (consLP cHr_3_19_11 (consLP cHr_3_19_12 (consLP cHr_3_19_13 (consLP cHr_3_19_14 (consLP cHr_3_19_15 (consLP cHr_3_19_16 (consLP cHr_3_19_17 (consLP cHr_3_19_18 (nilLP _))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_19 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_19.val.length cHs_3_19.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_19 : Cache (computeDivHistFast 3 95 19 8 h_3_95.word) :=
  divHistCacheP (by decide) cHs_3_19 cHp_3_19
noncomputable def h_3_19 : CondHist 3 19 16 := mkDivCond h_3_95 (by decide) (by decide) (by decide) (by decide) cH_3_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_1 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_2 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_4 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_5 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_7 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_8 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_10 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_13 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_14 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_16 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_17 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_19 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_20 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 20) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_23 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 23) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_25 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 25) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_26 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_28 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 28) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_29 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 29) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_31 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 31) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_33_32 : CacheVal (divRowFastP 3 99 33 8 h_3_99.word 32) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_33 : CacheVal ([1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32].map (divRowFastP 3 99 33 8 h_3_99.word)) :=
  consLP cHr_3_33_1 (consLP cHr_3_33_2 (consLP cHr_3_33_4 (consLP cHr_3_33_5 (consLP cHr_3_33_7 (consLP cHr_3_33_8 (consLP cHr_3_33_10 (consLP cHr_3_33_13 (consLP cHr_3_33_14 (consLP cHr_3_33_16 (consLP cHr_3_33_17 (consLP cHr_3_33_19 (consLP cHr_3_33_20 (consLP cHr_3_33_23 (consLP cHr_3_33_25 (consLP cHr_3_33_26 (consLP cHr_3_33_28 (consLP cHr_3_33_29 (consLP cHr_3_33_31 (consLP cHr_3_33_32 (nilLP _))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_33 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_33.val.length cHs_3_33.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_33 : Cache (computeDivHistFast 3 99 33 8 h_3_99.word) :=
  divHistCacheP (by decide) cHs_3_33 cHp_3_33
noncomputable def h_3_33 : CondHist 3 33 16 := mkDivCond h_3_99 (by decide) (by decide) (by decide) (by decide) cH_3_33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_1 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_2 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_3 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_4 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_5 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_6 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_7 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_8 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_9 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_11_10 : CacheVal (divRowFastP 3 33 11 16 h_3_33.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_11 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (divRowFastP 3 33 11 16 h_3_33.word)) :=
  consLP cHr_3_11_1 (consLP cHr_3_11_2 (consLP cHr_3_11_3 (consLP cHr_3_11_4 (consLP cHr_3_11_5 (consLP cHr_3_11_6 (consLP cHr_3_11_7 (consLP cHr_3_11_8 (consLP cHr_3_11_9 (consLP cHr_3_11_10 (nilLP _))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_11 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_11.val.length cHs_3_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_11 : Cache (computeDivHistFast 3 33 11 16 h_3_33.word) :=
  divHistCacheP (by decide) cHs_3_11 cHp_3_11
noncomputable def h_3_11 : CondHist 3 11 16 := mkDivCond h_3_33 (by decide) (by decide) (by decide) (by decide) cH_3_11
end Task4791Bundle
