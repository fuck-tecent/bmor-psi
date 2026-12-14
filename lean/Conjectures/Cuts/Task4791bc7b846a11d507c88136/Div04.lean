import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root10

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root07 (layout only)
private theorem hRoot_2_39 : RootOK 2 39 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_R1_0 : CacheVal (projR1RawSub 2 39 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_R1_1 : CacheVal (projR1RawSub 2 39 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_R1_2 : CacheVal (projR1RawSub 2 39 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_R1_3 : CacheVal (projR1RawSub 2 39 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_39_R1_0.val cH_2_39_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_39_R1_2.val cH_2_39_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_0 : CacheVal (projR2RawSub 2 39 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_1 : CacheVal (projR2RawSub 2 39 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_2 : CacheVal (projR2RawSub 2 39 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_3 : CacheVal (projR2RawSub 2 39 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_4 : CacheVal (projR2RawSub 2 39 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_5 : CacheVal (projR2RawSub 2 39 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_6 : CacheVal (projR2RawSub 2 39 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_7 : CacheVal (projR2RawSub 2 39 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_0_exp : CacheVal (expandRowsL (bandSBit 2 39 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 16) cH_2_39_0_0.val cH_2_39_0_1.val) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 16) cH_2_39_0_2.val cH_2_39_0_3.val)) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 16) cH_2_39_0_4.val cH_2_39_0_5.val) (catRowsL (bandSBit 2 39 0 * (1 <<< (14 - 2)) * 16) cH_2_39_0_6.val cH_2_39_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_1_0 : CacheVal (projR2RawSub 2 39 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_1_1 : CacheVal (projR2RawSub 2 39 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_1_exp : CacheVal (expandRowsL (bandSBit 2 39 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 39 1 * (1 <<< (14 - 2)) * 13) cH_2_39_1_0.val cH_2_39_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_2_0 : CacheVal (projR2RawSub 2 39 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_2_1 : CacheVal (projR2RawSub 2 39 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_3_0 : CacheVal (projR2RawSub 2 39 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_3_1 : CacheVal (projR2RawSub 2 39 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_4_0 : CacheVal (projR2RawSub 2 39 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_4_1 : CacheVal (projR2RawSub 2 39 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_5_0 : CacheVal (projR2RawSub 2 39 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39_6_0 : CacheVal (projR2RawSub 2 39 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_39 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_39_R1_exp.val cH_2_39_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_39_1_exp.val (catRowsL (bandSBit 2 39 2 * (1 <<< (14 - 2)) * 10) cH_2_39_2_0.val cH_2_39_2_1.val))) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 39 3 * (1 <<< (14 - 2)) * 8) cH_2_39_3_0.val cH_2_39_3_1.val) (catRowsL (bandSBit 2 39 4 * (1 <<< (14 - 2)) * 7) cH_2_39_4_0.val cH_2_39_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_39_5_0.val cH_2_39_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_39 : CondHist 2 39 8 := mkRootCondC hRoot_2_39 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_39 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_39 cH_2_39_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_39 cH_2_39_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_39 cH_2_39_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_39 cH_2_39_R1_3))) cH_2_39_R1_exp) (expR2 320 126 hRoot_2_39 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_39 cH_2_39_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_39 cH_2_39_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_39 cH_2_39_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_39 cH_2_39_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_39 cH_2_39_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_39 cH_2_39_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_39 cH_2_39_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_39 cH_2_39_0_7)))) cH_2_39_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_39 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_39 cH_2_39_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_39 cH_2_39_1_1)) cH_2_39_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_39 cH_2_39_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_39 cH_2_39_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_39 cH_2_39_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_39 cH_2_39_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_39 cH_2_39_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_39 cH_2_39_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_39 cH_2_39_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_39 cH_2_39_6_0))))) cH_2_39
-- merged from Root09 (layout only)
private theorem hRoot_2_51 : RootOK 2 51 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_R1_0 : CacheVal (projR1RawSub 2 51 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_R1_1 : CacheVal (projR1RawSub 2 51 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_R1_2 : CacheVal (projR1RawSub 2 51 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_R1_3 : CacheVal (projR1RawSub 2 51 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_51_R1_0.val cH_2_51_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_51_R1_2.val cH_2_51_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_0 : CacheVal (projR2RawSub 2 51 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_1 : CacheVal (projR2RawSub 2 51 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_2 : CacheVal (projR2RawSub 2 51 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_3 : CacheVal (projR2RawSub 2 51 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_4 : CacheVal (projR2RawSub 2 51 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_5 : CacheVal (projR2RawSub 2 51 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_6 : CacheVal (projR2RawSub 2 51 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_7 : CacheVal (projR2RawSub 2 51 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_0_exp : CacheVal (expandRowsL (bandSBit 2 51 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 16) cH_2_51_0_0.val cH_2_51_0_1.val) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 16) cH_2_51_0_2.val cH_2_51_0_3.val)) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 16) cH_2_51_0_4.val cH_2_51_0_5.val) (catRowsL (bandSBit 2 51 0 * (1 <<< (14 - 2)) * 16) cH_2_51_0_6.val cH_2_51_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_1_0 : CacheVal (projR2RawSub 2 51 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_1_1 : CacheVal (projR2RawSub 2 51 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_1_exp : CacheVal (expandRowsL (bandSBit 2 51 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 51 1 * (1 <<< (14 - 2)) * 13) cH_2_51_1_0.val cH_2_51_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_2_0 : CacheVal (projR2RawSub 2 51 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_2_1 : CacheVal (projR2RawSub 2 51 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_3_0 : CacheVal (projR2RawSub 2 51 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_3_1 : CacheVal (projR2RawSub 2 51 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_4_0 : CacheVal (projR2RawSub 2 51 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_4_1 : CacheVal (projR2RawSub 2 51 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_5_0 : CacheVal (projR2RawSub 2 51 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51_6_0 : CacheVal (projR2RawSub 2 51 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_51 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_51_R1_exp.val cH_2_51_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_51_1_exp.val (catRowsL (bandSBit 2 51 2 * (1 <<< (14 - 2)) * 10) cH_2_51_2_0.val cH_2_51_2_1.val))) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) (catRowsL (bandSBit 2 51 3 * (1 <<< (14 - 2)) * 8) cH_2_51_3_0.val cH_2_51_3_1.val) (catRowsL (bandSBit 2 51 4 * (1 <<< (14 - 2)) * 7) cH_2_51_4_0.val cH_2_51_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_51_5_0.val cH_2_51_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_51 : CondHist 2 51 8 := mkRootCondC hRoot_2_51 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_51 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_51 cH_2_51_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_51 cH_2_51_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_51 cH_2_51_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_51 cH_2_51_R1_3))) cH_2_51_R1_exp) (expR2 320 126 hRoot_2_51 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_51 cH_2_51_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_51 cH_2_51_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_51 cH_2_51_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_51 cH_2_51_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_51 cH_2_51_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_51 cH_2_51_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_51 cH_2_51_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_51 cH_2_51_0_7)))) cH_2_51_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_51 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_51 cH_2_51_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_51 cH_2_51_1_1)) cH_2_51_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_51 cH_2_51_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_51 cH_2_51_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_51 cH_2_51_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_51 cH_2_51_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_51 cH_2_51_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_51 cH_2_51_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_51 cH_2_51_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_51 cH_2_51_6_0))))) cH_2_51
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
noncomputable def cHr_2_13_1 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_2 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_3 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_4 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_5 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_6 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_7 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_8 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_9 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_10 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_11 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_13_12 : CacheVal (divRowFastP 2 39 13 8 h_2_39.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_13 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (divRowFastP 2 39 13 8 h_2_39.word)) :=
  consLP cHr_2_13_1 (consLP cHr_2_13_2 (consLP cHr_2_13_3 (consLP cHr_2_13_4 (consLP cHr_2_13_5 (consLP cHr_2_13_6 (consLP cHr_2_13_7 (consLP cHr_2_13_8 (consLP cHr_2_13_9 (consLP cHr_2_13_10 (consLP cHr_2_13_11 (consLP cHr_2_13_12 (nilLP _))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_13 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_13.val.length cHs_2_13.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_13 : Cache (computeDivHistFast 2 39 13 8 h_2_39.word) :=
  divHistCacheP (by decide) cHs_2_13 cHp_2_13
noncomputable def h_2_13 : CondHist 2 13 16 := mkDivCond h_2_39 (by decide) (by decide) (by decide) (by decide) cH_2_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_1 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_2 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_3 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_4 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_5 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_6 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_7 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_8 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_9 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_10 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_11 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_12 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_13 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_14 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_15 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_17_16 : CacheVal (divRowFastP 2 51 17 8 h_2_51.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_17 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map (divRowFastP 2 51 17 8 h_2_51.word)) :=
  consLP cHr_2_17_1 (consLP cHr_2_17_2 (consLP cHr_2_17_3 (consLP cHr_2_17_4 (consLP cHr_2_17_5 (consLP cHr_2_17_6 (consLP cHr_2_17_7 (consLP cHr_2_17_8 (consLP cHr_2_17_9 (consLP cHr_2_17_10 (consLP cHr_2_17_11 (consLP cHr_2_17_12 (consLP cHr_2_17_13 (consLP cHr_2_17_14 (consLP cHr_2_17_15 (consLP cHr_2_17_16 (nilLP _))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_17 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_17.val.length cHs_2_17.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_17 : Cache (computeDivHistFast 2 51 17 8 h_2_51.word) :=
  divHistCacheP (by decide) cHs_2_17 cHp_2_17
noncomputable def h_2_17 : CondHist 2 17 16 := mkDivCond h_2_51 (by decide) (by decide) (by decide) (by decide) cH_2_17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_1 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_2 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_3 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_4 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_5 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_6 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_7 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_8 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_9 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_11_10 : CacheVal (divRowFastP 2 55 11 8 h_2_55.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_11 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (divRowFastP 2 55 11 8 h_2_55.word)) :=
  consLP cHr_2_11_1 (consLP cHr_2_11_2 (consLP cHr_2_11_3 (consLP cHr_2_11_4 (consLP cHr_2_11_5 (consLP cHr_2_11_6 (consLP cHr_2_11_7 (consLP cHr_2_11_8 (consLP cHr_2_11_9 (consLP cHr_2_11_10 (nilLP _))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_11 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_11.val.length cHs_2_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_11 : Cache (computeDivHistFast 2 55 11 8 h_2_55.word) :=
  divHistCacheP (by decide) cHs_2_11 cHp_2_11
noncomputable def h_2_11 : CondHist 2 11 16 := mkDivCond h_2_55 (by decide) (by decide) (by decide) (by decide) cH_2_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_1 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_2 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_3 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_4 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_5 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_6 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_7 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_8 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_9 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_10 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_11 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_12 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_13 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_14 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_15 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_16 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_17 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_19_18 : CacheVal (divRowFastP 2 57 19 8 h_2_57.word 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_19 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].map (divRowFastP 2 57 19 8 h_2_57.word)) :=
  consLP cHr_2_19_1 (consLP cHr_2_19_2 (consLP cHr_2_19_3 (consLP cHr_2_19_4 (consLP cHr_2_19_5 (consLP cHr_2_19_6 (consLP cHr_2_19_7 (consLP cHr_2_19_8 (consLP cHr_2_19_9 (consLP cHr_2_19_10 (consLP cHr_2_19_11 (consLP cHr_2_19_12 (consLP cHr_2_19_13 (consLP cHr_2_19_14 (consLP cHr_2_19_15 (consLP cHr_2_19_16 (consLP cHr_2_19_17 (consLP cHr_2_19_18 (nilLP _))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_19 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_19.val.length cHs_2_19.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_19 : Cache (computeDivHistFast 2 57 19 8 h_2_57.word) :=
  divHistCacheP (by decide) cHs_2_19 cHp_2_19
noncomputable def h_2_19 : CondHist 2 19 16 := mkDivCond h_2_57 (by decide) (by decide) (by decide) (by decide) cH_2_19
end Task4791Bundle
