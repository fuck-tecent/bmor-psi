import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root08 (layout only)
private theorem hRoot_2_49 : RootOK 2 49 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_R1_0 : CacheVal (projR1RawSub 2 49 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_R1_1 : CacheVal (projR1RawSub 2 49 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_R1_2 : CacheVal (projR1RawSub 2 49 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_R1_3 : CacheVal (projR1RawSub 2 49 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_49_R1_0.val cH_2_49_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_49_R1_2.val cH_2_49_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_0 : CacheVal (projR2RawSub 2 49 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_1 : CacheVal (projR2RawSub 2 49 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_2 : CacheVal (projR2RawSub 2 49 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_3 : CacheVal (projR2RawSub 2 49 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_4 : CacheVal (projR2RawSub 2 49 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_5 : CacheVal (projR2RawSub 2 49 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_6 : CacheVal (projR2RawSub 2 49 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_7 : CacheVal (projR2RawSub 2 49 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_0_exp : CacheVal (expandRowsL (bandSBit 2 49 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 16) cH_2_49_0_0.val cH_2_49_0_1.val) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 16) cH_2_49_0_2.val cH_2_49_0_3.val)) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 16) cH_2_49_0_4.val cH_2_49_0_5.val) (catRowsL (bandSBit 2 49 0 * (1 <<< (14 - 2)) * 16) cH_2_49_0_6.val cH_2_49_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_1_0 : CacheVal (projR2RawSub 2 49 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_1_1 : CacheVal (projR2RawSub 2 49 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_1_exp : CacheVal (expandRowsL (bandSBit 2 49 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 49 1 * (1 <<< (14 - 2)) * 13) cH_2_49_1_0.val cH_2_49_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_2_0 : CacheVal (projR2RawSub 2 49 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_2_1 : CacheVal (projR2RawSub 2 49 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_3_0 : CacheVal (projR2RawSub 2 49 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_3_1 : CacheVal (projR2RawSub 2 49 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_4_0 : CacheVal (projR2RawSub 2 49 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_4_1 : CacheVal (projR2RawSub 2 49 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_5_0 : CacheVal (projR2RawSub 2 49 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49_6_0 : CacheVal (projR2RawSub 2 49 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_49 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_49_R1_exp.val cH_2_49_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_49_1_exp.val (catRowsL (bandSBit 2 49 2 * (1 <<< (14 - 2)) * 10) cH_2_49_2_0.val cH_2_49_2_1.val))) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 49 3 * (1 <<< (14 - 2)) * 8) cH_2_49_3_0.val cH_2_49_3_1.val) (catRowsL (bandSBit 2 49 4 * (1 <<< (14 - 2)) * 7) cH_2_49_4_0.val cH_2_49_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_49_5_0.val cH_2_49_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_49 : CondHist 2 49 8 := mkRootCondC hRoot_2_49 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_49 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_49 cH_2_49_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_49 cH_2_49_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_49 cH_2_49_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_49 cH_2_49_R1_3))) cH_2_49_R1_exp) (expR2 320 126 hRoot_2_49 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_49 cH_2_49_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_49 cH_2_49_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_49 cH_2_49_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_49 cH_2_49_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_49 cH_2_49_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_49 cH_2_49_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_49 cH_2_49_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_49 cH_2_49_0_7)))) cH_2_49_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_49 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_49 cH_2_49_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_49 cH_2_49_1_1)) cH_2_49_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_49 cH_2_49_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_49 cH_2_49_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_49 cH_2_49_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_49 cH_2_49_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_49 cH_2_49_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_49 cH_2_49_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_49 cH_2_49_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_49 cH_2_49_6_0))))) cH_2_49
private theorem hRoot_0_15 : RootOK 0 15 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_R1_0 : CacheVal (projR1RawSub 0 15 0 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_R1_1 : CacheVal (projR1RawSub 0 15 80 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_R1_2 : CacheVal (projR1RawSub 0 15 160 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_R1_3 : CacheVal (projR1RawSub 0 15 240 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 0))) (catRowsL (1 * (1 <<< (14 - 0)) * 160) (catRowsL (1 * (1 <<< (14 - 0)) * 80) cH_0_15_R1_0.val cH_0_15_R1_1.val) (catRowsL (1 * (1 <<< (14 - 0)) * 80) cH_0_15_R1_2.val cH_0_15_R1_3.val))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_0 : CacheVal (projR2RawSub 0 15 0 0 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_1 : CacheVal (projR2RawSub 0 15 0 16 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_2 : CacheVal (projR2RawSub 0 15 0 32 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_3 : CacheVal (projR2RawSub 0 15 0 48 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_4 : CacheVal (projR2RawSub 0 15 0 64 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_5 : CacheVal (projR2RawSub 0 15 0 80 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_6 : CacheVal (projR2RawSub 0 15 0 96 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_7 : CacheVal (projR2RawSub 0 15 0 112 14 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_0_exp : CacheVal (expandRowsL (bandSBit 0 15 0) (126 * (1 <<< (14 - 0))) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 64) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 32) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 16) cH_0_15_0_0.val cH_0_15_0_1.val) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 16) cH_0_15_0_2.val cH_0_15_0_3.val)) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 32) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 16) cH_0_15_0_4.val cH_0_15_0_5.val) (catRowsL (bandSBit 0 15 0 * (1 <<< (14 - 0)) * 16) cH_0_15_0_6.val cH_0_15_0_7.val)))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_1_0 : CacheVal (projR2RawSub 0 15 1 0 7 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_1_1 : CacheVal (projR2RawSub 0 15 1 7 7 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_1_2 : CacheVal (projR2RawSub 0 15 1 14 6 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_1_3 : CacheVal (projR2RawSub 0 15 1 20 6 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_1_exp : CacheVal (expandRowsL (bandSBit 0 15 1) (26 * (1 <<< (14 - 0))) (catRowsL (bandSBit 0 15 1 * (1 <<< (14 - 0)) * 14) (catRowsL (bandSBit 0 15 1 * (1 <<< (14 - 0)) * 7) cH_0_15_1_0.val cH_0_15_1_1.val) (catRowsL (bandSBit 0 15 1 * (1 <<< (14 - 0)) * 6) cH_0_15_1_2.val cH_0_15_1_3.val))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_2_0 : CacheVal (projR2RawSub 0 15 2 0 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_2_1 : CacheVal (projR2RawSub 0 15 2 5 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_2_2 : CacheVal (projR2RawSub 0 15 2 10 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_2_3 : CacheVal (projR2RawSub 0 15 2 15 4 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_2_exp : CacheVal (expandRowsL (bandSBit 0 15 2) (19 * (1 <<< (14 - 0))) (catRowsL (bandSBit 0 15 2 * (1 <<< (14 - 0)) * 10) (catRowsL (bandSBit 0 15 2 * (1 <<< (14 - 0)) * 5) cH_0_15_2_0.val cH_0_15_2_1.val) (catRowsL (bandSBit 0 15 2 * (1 <<< (14 - 0)) * 5) cH_0_15_2_2.val cH_0_15_2_3.val))) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_3_0 : CacheVal (projR2RawSub 0 15 3 0 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_3_1 : CacheVal (projR2RawSub 0 15 3 4 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_3_2 : CacheVal (projR2RawSub 0 15 3 8 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_3_3 : CacheVal (projR2RawSub 0 15 3 12 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_4_0 : CacheVal (projR2RawSub 0 15 4 0 4 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_4_1 : CacheVal (projR2RawSub 0 15 4 4 4 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_4_2 : CacheVal (projR2RawSub 0 15 4 8 3 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_4_3 : CacheVal (projR2RawSub 0 15 4 11 3 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_5_0 : CacheVal (projR2RawSub 0 15 5 0 4 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_5_1 : CacheVal (projR2RawSub 0 15 5 4 4 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_5_2 : CacheVal (projR2RawSub 0 15 5 8 3 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_6_0 : CacheVal (projR2RawSub 0 15 6 0 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_6_1 : CacheVal (projR2RawSub 0 15 6 3 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15_6_2 : CacheVal (projR2RawSub 0 15 6 6 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_15 : Cache (trimAndPackRowsL 0 (catRowsL (8 * (1 <<< (14 - 0)) * 491) (catRowsL (8 * (1 <<< (14 - 0)) * 446) (catRowsL (8 * (1 <<< (14 - 0)) * 320) cH_0_15_R1_exp.val cH_0_15_0_exp.val) (catRowsL (8 * (1 <<< (14 - 0)) * 26) cH_0_15_1_exp.val cH_0_15_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 0)) * 30) (catRowsL (8 * (1 <<< (14 - 0)) * 16) (catRowsL (bandSBit 0 15 3 * (1 <<< (14 - 0)) * 8) (catRowsL (bandSBit 0 15 3 * (1 <<< (14 - 0)) * 4) cH_0_15_3_0.val cH_0_15_3_1.val) (catRowsL (bandSBit 0 15 3 * (1 <<< (14 - 0)) * 4) cH_0_15_3_2.val cH_0_15_3_3.val)) (catRowsL (bandSBit 0 15 4 * (1 <<< (14 - 0)) * 8) (catRowsL (bandSBit 0 15 4 * (1 <<< (14 - 0)) * 4) cH_0_15_4_0.val cH_0_15_4_1.val) (catRowsL (bandSBit 0 15 4 * (1 <<< (14 - 0)) * 3) cH_0_15_4_2.val cH_0_15_4_3.val))) (catRowsL (8 * (1 <<< (14 - 0)) * 11) (catRowsL (bandSBit 0 15 5 * (1 <<< (14 - 0)) * 4) cH_0_15_5_0.val (catRowsL (bandSBit 0 15 5 * (1 <<< (14 - 0)) * 4) cH_0_15_5_1.val cH_0_15_5_2.val)) (catRowsL (bandSBit 0 15 6 * (1 <<< (14 - 0)) * 3) cH_0_15_6_0.val (catRowsL (bandSBit 0 15 6 * (1 <<< (14 - 0)) * 3) cH_0_15_6_1.val cH_0_15_6_2.val)))))) := by refine ⟨?v, ?c⟩; case c => conv => rhs; whnf
noncomputable def h_0_15 : CondHist 0 15 8 := mkRootCondC hRoot_0_15 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_0_15 (catOK 320 (catOK 160 (r1Chunk bands524k edges64_0 hRoot_0_15 cH_0_15_R1_0) (r1Chunk bands524k edges64_0 hRoot_0_15 cH_0_15_R1_1)) (catOK 160 (r1Chunk bands524k edges64_0 hRoot_0_15 cH_0_15_R1_2) (r1Chunk bands524k edges64_0 hRoot_0_15 cH_0_15_R1_3))) cH_0_15_R1_exp) (expR2 320 126 hRoot_0_15 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands524k edges64_0 hRoot_0_15 cH_0_15_0_0) (r2Chunk 336 bands524k edges64_0 hRoot_0_15 cH_0_15_0_1)) (catOK 32 (r2Chunk 352 bands524k edges64_0 hRoot_0_15 cH_0_15_0_2) (r2Chunk 368 bands524k edges64_0 hRoot_0_15 cH_0_15_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands524k edges64_0 hRoot_0_15 cH_0_15_0_4) (r2Chunk 400 bands524k edges64_0 hRoot_0_15 cH_0_15_0_5)) (catOK 30 (r2Chunk 416 bands524k edges64_0 hRoot_0_15 cH_0_15_0_6) (r2Chunk 432 bands524k edges64_0 hRoot_0_15 cH_0_15_0_7)))) cH_0_15_0_exp)) (catOK 45 (expR2 446 26 hRoot_0_15 (catOK 26 (catOK 14 (r2Chunk 446 bands524k edges64_0 hRoot_0_15 cH_0_15_1_0) (r2Chunk 453 bands524k edges64_0 hRoot_0_15 cH_0_15_1_1)) (catOK 12 (r2Chunk 460 bands524k edges64_0 hRoot_0_15 cH_0_15_1_2) (r2Chunk 466 bands524k edges64_0 hRoot_0_15 cH_0_15_1_3))) cH_0_15_1_exp) (expR2 472 19 hRoot_0_15 (catOK 19 (catOK 10 (r2Chunk 472 bands524k edges64_0 hRoot_0_15 cH_0_15_2_0) (r2Chunk 477 bands524k edges64_0 hRoot_0_15 cH_0_15_2_1)) (catOK 9 (r2Chunk 482 bands524k edges64_0 hRoot_0_15 cH_0_15_2_2) (r2Chunk 487 bands524k edges64_0 hRoot_0_15 cH_0_15_2_3))) cH_0_15_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (catOK 8 (r2Chunk 491 bands524k edges64_0 hRoot_0_15 cH_0_15_3_0) (r2Chunk 495 bands524k edges64_0 hRoot_0_15 cH_0_15_3_1)) (catOK 8 (r2Chunk 499 bands524k edges64_0 hRoot_0_15 cH_0_15_3_2) (r2Chunk 503 bands524k edges64_0 hRoot_0_15 cH_0_15_3_3)))) (castS8 (catOK 14 (catOK 8 (r2Chunk 507 bands524k edges64_0 hRoot_0_15 cH_0_15_4_0) (r2Chunk 511 bands524k edges64_0 hRoot_0_15 cH_0_15_4_1)) (catOK 6 (r2Chunk 515 bands524k edges64_0 hRoot_0_15 cH_0_15_4_2) (r2Chunk 518 bands524k edges64_0 hRoot_0_15 cH_0_15_4_3))))) (catOK 20 (castS8 (catOK 11 (r2Chunk 521 bands524k edges64_0 hRoot_0_15 cH_0_15_5_0) (catOK 7 (r2Chunk 525 bands524k edges64_0 hRoot_0_15 cH_0_15_5_1) (r2Chunk 529 bands524k edges64_0 hRoot_0_15 cH_0_15_5_2)))) (castS8 (catOK 9 (r2Chunk 532 bands524k edges64_0 hRoot_0_15 cH_0_15_6_0) (catOK 6 (r2Chunk 535 bands524k edges64_0 hRoot_0_15 cH_0_15_6_1) (r2Chunk 538 bands524k edges64_0 hRoot_0_15 cH_0_15_6_2))))))) cH_0_15
end Task4791Bundle
