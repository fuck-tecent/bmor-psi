import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
private theorem hRoot_3_91 : RootOK 3 91 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_R1_0 : CacheVal (projR1RawSub 3 91 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_R1_1 : CacheVal (projR1RawSub 3 91 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_R1_2 : CacheVal (projR1RawSub 3 91 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_R1_3 : CacheVal (projR1RawSub 3 91 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_91_R1_0.val cH_3_91_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_91_R1_2.val cH_3_91_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_0 : CacheVal (projR2RawSub 3 91 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_1 : CacheVal (projR2RawSub 3 91 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_2 : CacheVal (projR2RawSub 3 91 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_3 : CacheVal (projR2RawSub 3 91 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_4 : CacheVal (projR2RawSub 3 91 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_5 : CacheVal (projR2RawSub 3 91 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_6 : CacheVal (projR2RawSub 3 91 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_7 : CacheVal (projR2RawSub 3 91 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_0_exp : CacheVal (expandRowsL (bandSBit 3 91 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 16) cH_3_91_0_0.val cH_3_91_0_1.val) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 16) cH_3_91_0_2.val cH_3_91_0_3.val)) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 16) cH_3_91_0_4.val cH_3_91_0_5.val) (catRowsL (bandSBit 3 91 0 * (1 <<< (14 - 3)) * 16) cH_3_91_0_6.val cH_3_91_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_1_0 : CacheVal (projR2RawSub 3 91 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_1_1 : CacheVal (projR2RawSub 3 91 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_1_exp : CacheVal (expandRowsL (bandSBit 3 91 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 91 1 * (1 <<< (14 - 3)) * 13) cH_3_91_1_0.val cH_3_91_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_2_0 : CacheVal (projR2RawSub 3 91 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_2_1 : CacheVal (projR2RawSub 3 91 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_3_0 : CacheVal (projR2RawSub 3 91 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_3_1 : CacheVal (projR2RawSub 3 91 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_4_0 : CacheVal (projR2RawSub 3 91 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_4_1 : CacheVal (projR2RawSub 3 91 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_5_0 : CacheVal (projR2RawSub 3 91 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91_6_0 : CacheVal (projR2RawSub 3 91 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_91 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_91_R1_exp.val cH_3_91_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_91_1_exp.val (catRowsL (bandSBit 3 91 2 * (1 <<< (14 - 3)) * 10) cH_3_91_2_0.val cH_3_91_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 91 3 * (1 <<< (14 - 3)) * 8) cH_3_91_3_0.val cH_3_91_3_1.val) (catRowsL (bandSBit 3 91 4 * (1 <<< (14 - 3)) * 7) cH_3_91_4_0.val cH_3_91_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_91_5_0.val cH_3_91_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_91 : CondHist 3 91 8 := mkRootCondC hRoot_3_91 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_91 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_91 cH_3_91_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_91 cH_3_91_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_91 cH_3_91_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_91 cH_3_91_R1_3))) cH_3_91_R1_exp) (expR2 320 126 hRoot_3_91 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_91 cH_3_91_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_91 cH_3_91_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_91 cH_3_91_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_91 cH_3_91_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_91 cH_3_91_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_91 cH_3_91_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_91 cH_3_91_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_91 cH_3_91_0_7)))) cH_3_91_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_91 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_91 cH_3_91_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_91 cH_3_91_1_1)) cH_3_91_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_91 cH_3_91_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_91 cH_3_91_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_91 cH_3_91_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_91 cH_3_91_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_91 cH_3_91_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_91 cH_3_91_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_91 cH_3_91_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_91 cH_3_91_6_0))))) cH_3_91
private theorem hRoot_3_93 : RootOK 3 93 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_R1_0 : CacheVal (projR1RawSub 3 93 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_R1_1 : CacheVal (projR1RawSub 3 93 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_R1_2 : CacheVal (projR1RawSub 3 93 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_R1_3 : CacheVal (projR1RawSub 3 93 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_93_R1_0.val cH_3_93_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_93_R1_2.val cH_3_93_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_0 : CacheVal (projR2RawSub 3 93 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_1 : CacheVal (projR2RawSub 3 93 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_2 : CacheVal (projR2RawSub 3 93 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_3 : CacheVal (projR2RawSub 3 93 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_4 : CacheVal (projR2RawSub 3 93 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_5 : CacheVal (projR2RawSub 3 93 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_6 : CacheVal (projR2RawSub 3 93 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_7 : CacheVal (projR2RawSub 3 93 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_0_exp : CacheVal (expandRowsL (bandSBit 3 93 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 16) cH_3_93_0_0.val cH_3_93_0_1.val) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 16) cH_3_93_0_2.val cH_3_93_0_3.val)) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 16) cH_3_93_0_4.val cH_3_93_0_5.val) (catRowsL (bandSBit 3 93 0 * (1 <<< (14 - 3)) * 16) cH_3_93_0_6.val cH_3_93_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_1_0 : CacheVal (projR2RawSub 3 93 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_1_1 : CacheVal (projR2RawSub 3 93 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_1_exp : CacheVal (expandRowsL (bandSBit 3 93 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 93 1 * (1 <<< (14 - 3)) * 13) cH_3_93_1_0.val cH_3_93_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_2_0 : CacheVal (projR2RawSub 3 93 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_2_1 : CacheVal (projR2RawSub 3 93 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_3_0 : CacheVal (projR2RawSub 3 93 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_3_1 : CacheVal (projR2RawSub 3 93 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_4_0 : CacheVal (projR2RawSub 3 93 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_4_1 : CacheVal (projR2RawSub 3 93 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_5_0 : CacheVal (projR2RawSub 3 93 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93_6_0 : CacheVal (projR2RawSub 3 93 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_93 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_93_R1_exp.val cH_3_93_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_93_1_exp.val (catRowsL (bandSBit 3 93 2 * (1 <<< (14 - 3)) * 10) cH_3_93_2_0.val cH_3_93_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 93 3 * (1 <<< (14 - 3)) * 8) cH_3_93_3_0.val cH_3_93_3_1.val) (catRowsL (bandSBit 3 93 4 * (1 <<< (14 - 3)) * 7) cH_3_93_4_0.val cH_3_93_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_93_5_0.val cH_3_93_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_93 : CondHist 3 93 8 := mkRootCondC hRoot_3_93 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_93 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_93 cH_3_93_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_93 cH_3_93_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_93 cH_3_93_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_93 cH_3_93_R1_3))) cH_3_93_R1_exp) (expR2 320 126 hRoot_3_93 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_93 cH_3_93_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_93 cH_3_93_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_93 cH_3_93_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_93 cH_3_93_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_93 cH_3_93_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_93 cH_3_93_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_93 cH_3_93_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_93 cH_3_93_0_7)))) cH_3_93_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_93 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_93 cH_3_93_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_93 cH_3_93_1_1)) cH_3_93_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_93 cH_3_93_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_93 cH_3_93_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_93 cH_3_93_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_93 cH_3_93_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_93 cH_3_93_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_93 cH_3_93_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_93 cH_3_93_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_93 cH_3_93_6_0))))) cH_3_93
end Task4791Bundle
