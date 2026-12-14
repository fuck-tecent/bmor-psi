import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root11 (layout only)
private theorem hRoot_2_57 : RootOK 2 57 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_R1_0 : CacheVal (projR1RawSub 2 57 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_R1_1 : CacheVal (projR1RawSub 2 57 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_R1_2 : CacheVal (projR1RawSub 2 57 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_R1_3 : CacheVal (projR1RawSub 2 57 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_57_R1_0.val cH_2_57_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_57_R1_2.val cH_2_57_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_0 : CacheVal (projR2RawSub 2 57 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_1 : CacheVal (projR2RawSub 2 57 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_2 : CacheVal (projR2RawSub 2 57 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_3 : CacheVal (projR2RawSub 2 57 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_4 : CacheVal (projR2RawSub 2 57 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_5 : CacheVal (projR2RawSub 2 57 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_6 : CacheVal (projR2RawSub 2 57 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_7 : CacheVal (projR2RawSub 2 57 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_0_exp : CacheVal (expandRowsL (bandSBit 2 57 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 16) cH_2_57_0_0.val cH_2_57_0_1.val) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 16) cH_2_57_0_2.val cH_2_57_0_3.val)) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 16) cH_2_57_0_4.val cH_2_57_0_5.val) (catRowsL (bandSBit 2 57 0 * (1 <<< (14 - 2)) * 16) cH_2_57_0_6.val cH_2_57_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_1_0 : CacheVal (projR2RawSub 2 57 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_1_1 : CacheVal (projR2RawSub 2 57 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_1_exp : CacheVal (expandRowsL (bandSBit 2 57 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 57 1 * (1 <<< (14 - 2)) * 13) cH_2_57_1_0.val cH_2_57_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_2_0 : CacheVal (projR2RawSub 2 57 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_2_1 : CacheVal (projR2RawSub 2 57 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_2_exp : CacheVal (expandRowsL (bandSBit 2 57 2) (19 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 57 2 * (1 <<< (14 - 2)) * 10) cH_2_57_2_0.val cH_2_57_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_3_0 : CacheVal (projR2RawSub 2 57 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_3_1 : CacheVal (projR2RawSub 2 57 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_4_0 : CacheVal (projR2RawSub 2 57 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_4_1 : CacheVal (projR2RawSub 2 57 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_5_0 : CacheVal (projR2RawSub 2 57 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57_6_0 : CacheVal (projR2RawSub 2 57 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_57 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_57_R1_exp.val cH_2_57_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_57_1_exp.val cH_2_57_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 57 3 * (1 <<< (14 - 2)) * 8) cH_2_57_3_0.val cH_2_57_3_1.val) (catRowsL (bandSBit 2 57 4 * (1 <<< (14 - 2)) * 7) cH_2_57_4_0.val cH_2_57_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_57_5_0.val cH_2_57_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_57 : CondHist 2 57 8 := mkRootCondC hRoot_2_57 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_57 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_57 cH_2_57_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_57 cH_2_57_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_57 cH_2_57_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_57 cH_2_57_R1_3))) cH_2_57_R1_exp) (expR2 320 126 hRoot_2_57 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_57 cH_2_57_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_57 cH_2_57_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_57 cH_2_57_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_57 cH_2_57_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_57 cH_2_57_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_57 cH_2_57_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_57 cH_2_57_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_57 cH_2_57_0_7)))) cH_2_57_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_57 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_57 cH_2_57_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_57 cH_2_57_1_1)) cH_2_57_1_exp) (expR2 472 19 hRoot_2_57 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_57 cH_2_57_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_57 cH_2_57_2_1)) cH_2_57_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_57 cH_2_57_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_57 cH_2_57_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_57 cH_2_57_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_57 cH_2_57_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_57 cH_2_57_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_57 cH_2_57_6_0))))) cH_2_57
private theorem hRoot_2_55 : RootOK 2 55 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_R1_0 : CacheVal (projR1RawSub 2 55 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_R1_1 : CacheVal (projR1RawSub 2 55 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_R1_2 : CacheVal (projR1RawSub 2 55 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_R1_3 : CacheVal (projR1RawSub 2 55 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_55_R1_0.val cH_2_55_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_55_R1_2.val cH_2_55_R1_3.val))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_0 : CacheVal (projR2RawSub 2 55 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_1 : CacheVal (projR2RawSub 2 55 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_2 : CacheVal (projR2RawSub 2 55 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_3 : CacheVal (projR2RawSub 2 55 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_4 : CacheVal (projR2RawSub 2 55 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_5 : CacheVal (projR2RawSub 2 55 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_6 : CacheVal (projR2RawSub 2 55 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_7 : CacheVal (projR2RawSub 2 55 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_0_exp : CacheVal (expandRowsL (bandSBit 2 55 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 16) cH_2_55_0_0.val cH_2_55_0_1.val) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 16) cH_2_55_0_2.val cH_2_55_0_3.val)) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 16) cH_2_55_0_4.val cH_2_55_0_5.val) (catRowsL (bandSBit 2 55 0 * (1 <<< (14 - 2)) * 16) cH_2_55_0_6.val cH_2_55_0_7.val)))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_1_0 : CacheVal (projR2RawSub 2 55 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_1_1 : CacheVal (projR2RawSub 2 55 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_1_exp : CacheVal (expandRowsL (bandSBit 2 55 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 55 1 * (1 <<< (14 - 2)) * 13) cH_2_55_1_0.val cH_2_55_1_1.val)) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_2_0 : CacheVal (projR2RawSub 2 55 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_2_1 : CacheVal (projR2RawSub 2 55 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_2_exp : CacheVal (expandRowsL (bandSBit 2 55 2) (19 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 55 2 * (1 <<< (14 - 2)) * 10) cH_2_55_2_0.val cH_2_55_2_1.val)) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_3_0 : CacheVal (projR2RawSub 2 55 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_3_1 : CacheVal (projR2RawSub 2 55 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_4_0 : CacheVal (projR2RawSub 2 55 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_4_1 : CacheVal (projR2RawSub 2 55 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_5_0 : CacheVal (projR2RawSub 2 55 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55_6_0 : CacheVal (projR2RawSub 2 55 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_55 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_55_R1_exp.val cH_2_55_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_55_1_exp.val cH_2_55_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 55 3 * (1 <<< (14 - 2)) * 8) cH_2_55_3_0.val cH_2_55_3_1.val) (catRowsL (bandSBit 2 55 4 * (1 <<< (14 - 2)) * 7) cH_2_55_4_0.val cH_2_55_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_55_5_0.val cH_2_55_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def h_2_55 : CondHist 2 55 8 := mkRootCondC hRoot_2_55 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_55 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_55 cH_2_55_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_55 cH_2_55_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_55 cH_2_55_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_55 cH_2_55_R1_3))) cH_2_55_R1_exp) (expR2 320 126 hRoot_2_55 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_55 cH_2_55_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_55 cH_2_55_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_55 cH_2_55_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_55 cH_2_55_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_55 cH_2_55_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_55 cH_2_55_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_55 cH_2_55_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_55 cH_2_55_0_7)))) cH_2_55_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_55 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_55 cH_2_55_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_55 cH_2_55_1_1)) cH_2_55_1_exp) (expR2 472 19 hRoot_2_55 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_55 cH_2_55_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_55 cH_2_55_2_1)) cH_2_55_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_55 cH_2_55_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_55 cH_2_55_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_55 cH_2_55_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_55 cH_2_55_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_55 cH_2_55_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_55 cH_2_55_6_0))))) cH_2_55
end Task4791Bundle
