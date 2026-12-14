import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root15 (layout only)
private theorem hRoot_3_77 : RootOK 3 77 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_R1_0 : CacheVal (projR1RawSub 3 77 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_R1_1 : CacheVal (projR1RawSub 3 77 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_R1_2 : CacheVal (projR1RawSub 3 77 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_R1_3 : CacheVal (projR1RawSub 3 77 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_77_R1_0.val cH_3_77_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_77_R1_2.val cH_3_77_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_0 : CacheVal (projR2RawSub 3 77 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_1 : CacheVal (projR2RawSub 3 77 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_2 : CacheVal (projR2RawSub 3 77 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_3 : CacheVal (projR2RawSub 3 77 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_4 : CacheVal (projR2RawSub 3 77 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_5 : CacheVal (projR2RawSub 3 77 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_6 : CacheVal (projR2RawSub 3 77 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_7 : CacheVal (projR2RawSub 3 77 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_0_exp : CacheVal (expandRowsL (bandSBit 3 77 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 16) cH_3_77_0_0.val cH_3_77_0_1.val) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 16) cH_3_77_0_2.val cH_3_77_0_3.val)) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 16) cH_3_77_0_4.val cH_3_77_0_5.val) (catRowsL (bandSBit 3 77 0 * (1 <<< (14 - 3)) * 16) cH_3_77_0_6.val cH_3_77_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_1_0 : CacheVal (projR2RawSub 3 77 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_1_1 : CacheVal (projR2RawSub 3 77 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_1_exp : CacheVal (expandRowsL (bandSBit 3 77 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 77 1 * (1 <<< (14 - 3)) * 13) cH_3_77_1_0.val cH_3_77_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_2_0 : CacheVal (projR2RawSub 3 77 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_2_1 : CacheVal (projR2RawSub 3 77 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_3_0 : CacheVal (projR2RawSub 3 77 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_3_1 : CacheVal (projR2RawSub 3 77 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_4_0 : CacheVal (projR2RawSub 3 77 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_4_1 : CacheVal (projR2RawSub 3 77 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_5_0 : CacheVal (projR2RawSub 3 77 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77_6_0 : CacheVal (projR2RawSub 3 77 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_77 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_77_R1_exp.val cH_3_77_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_77_1_exp.val (catRowsL (bandSBit 3 77 2 * (1 <<< (14 - 3)) * 10) cH_3_77_2_0.val cH_3_77_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 77 3 * (1 <<< (14 - 3)) * 8) cH_3_77_3_0.val cH_3_77_3_1.val) (catRowsL (bandSBit 3 77 4 * (1 <<< (14 - 3)) * 7) cH_3_77_4_0.val cH_3_77_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_77_5_0.val cH_3_77_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_77 : CondHist 3 77 8 := mkRootCondC hRoot_3_77 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_77 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_77 cH_3_77_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_77 cH_3_77_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_77 cH_3_77_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_77 cH_3_77_R1_3))) cH_3_77_R1_exp) (expR2 320 126 hRoot_3_77 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_77 cH_3_77_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_77 cH_3_77_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_77 cH_3_77_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_77 cH_3_77_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_77 cH_3_77_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_77 cH_3_77_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_77 cH_3_77_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_77 cH_3_77_0_7)))) cH_3_77_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_77 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_77 cH_3_77_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_77 cH_3_77_1_1)) cH_3_77_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_77 cH_3_77_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_77 cH_3_77_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_77 cH_3_77_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_77 cH_3_77_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_77 cH_3_77_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_77 cH_3_77_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_77 cH_3_77_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_77 cH_3_77_6_0))))) cH_3_77
private theorem hRoot_3_81 : RootOK 3 81 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_R1_0 : CacheVal (projR1RawSub 3 81 0 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_R1_1 : CacheVal (projR1RawSub 3 81 80 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_R1_2 : CacheVal (projR1RawSub 3 81 160 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_R1_3 : CacheVal (projR1RawSub 3 81 240 80 bands65k.bR1 edges64_3.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 3))) (catRowsL (1 * (1 <<< (14 - 3)) * 160) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_81_R1_0.val cH_3_81_R1_1.val) (catRowsL (1 * (1 <<< (14 - 3)) * 80) cH_3_81_R1_2.val cH_3_81_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_0 : CacheVal (projR2RawSub 3 81 0 0 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_1 : CacheVal (projR2RawSub 3 81 0 16 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_2 : CacheVal (projR2RawSub 3 81 0 32 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_3 : CacheVal (projR2RawSub 3 81 0 48 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_4 : CacheVal (projR2RawSub 3 81 0 64 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_5 : CacheVal (projR2RawSub 3 81 0 80 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_6 : CacheVal (projR2RawSub 3 81 0 96 16 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_7 : CacheVal (projR2RawSub 3 81 0 112 14 (bandWord bands65k 0) (edgeWord edges64_3 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_0_exp : CacheVal (expandRowsL (bandSBit 3 81 0) (126 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 64) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 16) cH_3_81_0_0.val cH_3_81_0_1.val) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 16) cH_3_81_0_2.val cH_3_81_0_3.val)) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 32) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 16) cH_3_81_0_4.val cH_3_81_0_5.val) (catRowsL (bandSBit 3 81 0 * (1 <<< (14 - 3)) * 16) cH_3_81_0_6.val cH_3_81_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_1_0 : CacheVal (projR2RawSub 3 81 1 0 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_1_1 : CacheVal (projR2RawSub 3 81 1 13 13 (bandWord bands65k 1) (edgeWord edges64_3 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_1_exp : CacheVal (expandRowsL (bandSBit 3 81 1) (26 * (1 <<< (14 - 3))) (catRowsL (bandSBit 3 81 1 * (1 <<< (14 - 3)) * 13) cH_3_81_1_0.val cH_3_81_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_2_0 : CacheVal (projR2RawSub 3 81 2 0 10 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_2_1 : CacheVal (projR2RawSub 3 81 2 10 9 (bandWord bands65k 2) (edgeWord edges64_3 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_3_0 : CacheVal (projR2RawSub 3 81 3 0 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_3_1 : CacheVal (projR2RawSub 3 81 3 8 8 (bandWord bands65k 3) (edgeWord edges64_3 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_4_0 : CacheVal (projR2RawSub 3 81 4 0 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_4_1 : CacheVal (projR2RawSub 3 81 4 7 7 (bandWord bands65k 4) (edgeWord edges64_3 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_5_0 : CacheVal (projR2RawSub 3 81 5 0 11 (bandWord bands65k 5) (edgeWord edges64_3 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81_6_0 : CacheVal (projR2RawSub 3 81 6 0 9 (bandWord bands65k 6) (edgeWord edges64_3 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_81 : Cache (trimAndPackRowsL 3 (catRowsL (8 * (1 <<< (14 - 3)) * 491) (catRowsL (8 * (1 <<< (14 - 3)) * 446) (catRowsL (8 * (1 <<< (14 - 3)) * 320) cH_3_81_R1_exp.val cH_3_81_0_exp.val) (catRowsL (8 * (1 <<< (14 - 3)) * 26) cH_3_81_1_exp.val (catRowsL (bandSBit 3 81 2 * (1 <<< (14 - 3)) * 10) cH_3_81_2_0.val cH_3_81_2_1.val))) (catRowsL (8 * (1 <<< (14 - 3)) * 30) (catRowsL (8 * (1 <<< (14 - 3)) * 16) (catRowsL (bandSBit 3 81 3 * (1 <<< (14 - 3)) * 8) cH_3_81_3_0.val cH_3_81_3_1.val) (catRowsL (bandSBit 3 81 4 * (1 <<< (14 - 3)) * 7) cH_3_81_4_0.val cH_3_81_4_1.val)) (catRowsL (8 * (1 <<< (14 - 3)) * 11) cH_3_81_5_0.val cH_3_81_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_81 : CondHist 3 81 8 := mkRootCondC hRoot_3_81 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_3_81 (catOK 320 (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_81 cH_3_81_R1_0) (r1Chunk bands65k edges64_3 hRoot_3_81 cH_3_81_R1_1)) (catOK 160 (r1Chunk bands65k edges64_3 hRoot_3_81 cH_3_81_R1_2) (r1Chunk bands65k edges64_3 hRoot_3_81 cH_3_81_R1_3))) cH_3_81_R1_exp) (expR2 320 126 hRoot_3_81 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands65k edges64_3 hRoot_3_81 cH_3_81_0_0) (r2Chunk 336 bands65k edges64_3 hRoot_3_81 cH_3_81_0_1)) (catOK 32 (r2Chunk 352 bands65k edges64_3 hRoot_3_81 cH_3_81_0_2) (r2Chunk 368 bands65k edges64_3 hRoot_3_81 cH_3_81_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands65k edges64_3 hRoot_3_81 cH_3_81_0_4) (r2Chunk 400 bands65k edges64_3 hRoot_3_81 cH_3_81_0_5)) (catOK 30 (r2Chunk 416 bands65k edges64_3 hRoot_3_81 cH_3_81_0_6) (r2Chunk 432 bands65k edges64_3 hRoot_3_81 cH_3_81_0_7)))) cH_3_81_0_exp)) (catOK 45 (expR2 446 26 hRoot_3_81 (catOK 26 (r2Chunk 446 bands65k edges64_3 hRoot_3_81 cH_3_81_1_0) (r2Chunk 459 bands65k edges64_3 hRoot_3_81 cH_3_81_1_1)) cH_3_81_1_exp) (castS8 (catOK 19 (r2Chunk 472 bands65k edges64_3 hRoot_3_81 cH_3_81_2_0) (r2Chunk 482 bands65k edges64_3 hRoot_3_81 cH_3_81_2_1))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands65k edges64_3 hRoot_3_81 cH_3_81_3_0) (r2Chunk 499 bands65k edges64_3 hRoot_3_81 cH_3_81_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands65k edges64_3 hRoot_3_81 cH_3_81_4_0) (r2Chunk 514 bands65k edges64_3 hRoot_3_81 cH_3_81_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands65k edges64_3 hRoot_3_81 cH_3_81_5_0)) (castS8 (r2Chunk 532 bands65k edges64_3 hRoot_3_81 cH_3_81_6_0))))) cH_3_81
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
noncomputable def cHr_3_7_1 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_7_2 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_7_3 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_7_4 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_7_5 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_7_6 : CacheVal (divRowFastP 3 77 7 8 h_3_77.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_7 : CacheVal ([1, 2, 3, 4, 5, 6].map (divRowFastP 3 77 7 8 h_3_77.word)) :=
  consLP cHr_3_7_1 (consLP cHr_3_7_2 (consLP cHr_3_7_3 (consLP cHr_3_7_4 (consLP cHr_3_7_5 (consLP cHr_3_7_6 (nilLP _))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_7 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_7.val.length cHs_3_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_7 : Cache (computeDivHistFast 3 77 7 8 h_3_77.word) :=
  divHistCacheP (by decide) cHs_3_7 cHp_3_7
noncomputable def h_3_7 : CondHist 3 7 16 := mkDivCond h_3_77 (by decide) (by decide) (by decide) (by decide) cH_3_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_1 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_2 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_4 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_5 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_7 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_8 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_10 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_11 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_13 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_14 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_16 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_17 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_19 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_20 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 20) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_22 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 22) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_23 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 23) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_25 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 25) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_27_26 : CacheVal (divRowFastP 3 81 27 8 h_3_81.word 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_27 : CacheVal ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26].map (divRowFastP 3 81 27 8 h_3_81.word)) :=
  consLP cHr_3_27_1 (consLP cHr_3_27_2 (consLP cHr_3_27_4 (consLP cHr_3_27_5 (consLP cHr_3_27_7 (consLP cHr_3_27_8 (consLP cHr_3_27_10 (consLP cHr_3_27_11 (consLP cHr_3_27_13 (consLP cHr_3_27_14 (consLP cHr_3_27_16 (consLP cHr_3_27_17 (consLP cHr_3_27_19 (consLP cHr_3_27_20 (consLP cHr_3_27_22 (consLP cHr_3_27_23 (consLP cHr_3_27_25 (consLP cHr_3_27_26 (nilLP _))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_27 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_27.val.length cHs_3_27.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_27 : Cache (computeDivHistFast 3 81 27 8 h_3_81.word) :=
  divHistCacheP (by decide) cHs_3_27 cHp_3_27
noncomputable def h_3_27 : CondHist 3 27 16 := mkDivCond h_3_81 (by decide) (by decide) (by decide) (by decide) cH_3_27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_1 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_2 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_4 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_5 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_7 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_9_8 : CacheVal (divRowFastP 3 27 9 16 h_3_27.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_9 : CacheVal ([1, 2, 4, 5, 7, 8].map (divRowFastP 3 27 9 16 h_3_27.word)) :=
  consLP cHr_3_9_1 (consLP cHr_3_9_2 (consLP cHr_3_9_4 (consLP cHr_3_9_5 (consLP cHr_3_9_7 (consLP cHr_3_9_8 (nilLP _))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_9 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_9.val.length cHs_3_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_9 : Cache (computeDivHistFast 3 27 9 16 h_3_27.word) :=
  divHistCacheP (by decide) cHs_3_9 cHp_3_9
noncomputable def h_3_9 : CondHist 3 9 16 := mkDivCond h_3_27 (by decide) (by decide) (by decide) (by decide) cH_3_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_3_1 : CacheVal (divRowFastP 3 9 3 16 h_3_9.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_3_3_2 : CacheVal (divRowFastP 3 9 3 16 h_3_9.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_3_3 : CacheVal ([1, 2].map (divRowFastP 3 9 3 16 h_3_9.word)) :=
  consLP cHr_3_3_1 (consLP cHr_3_3_2 (nilLP _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_3_3 : Cache (packRowWordsTreeL (16 * tierN1 3) cHs_3_3.val.length cHs_3_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_3_3 : Cache (computeDivHistFast 3 9 3 16 h_3_9.word) :=
  divHistCacheP (by decide) cHs_3_3 cHp_3_3
noncomputable def h_3_3 : CondHist 3 3 16 := mkDivCond h_3_9 (by decide) (by decide) (by decide) (by decide) cH_3_3
end Task4791Bundle
