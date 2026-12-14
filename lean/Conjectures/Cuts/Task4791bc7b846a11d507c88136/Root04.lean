import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root05 (layout only)
private theorem hRoot_1_45 : RootOK 1 45 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_R1_0 : CacheVal (projR1RawSub 1 45 0 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_R1_1 : CacheVal (projR1RawSub 1 45 80 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_R1_2 : CacheVal (projR1RawSub 1 45 160 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_R1_3 : CacheVal (projR1RawSub 1 45 240 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 1))) (catRowsL (1 * (1 <<< (14 - 1)) * 160) (catRowsL (1 * (1 <<< (14 - 1)) * 80) cH_1_45_R1_0.val cH_1_45_R1_1.val) (catRowsL (1 * (1 <<< (14 - 1)) * 80) cH_1_45_R1_2.val cH_1_45_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_0 : CacheVal (projR2RawSub 1 45 0 0 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_1 : CacheVal (projR2RawSub 1 45 0 16 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_2 : CacheVal (projR2RawSub 1 45 0 32 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_3 : CacheVal (projR2RawSub 1 45 0 48 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_4 : CacheVal (projR2RawSub 1 45 0 64 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_5 : CacheVal (projR2RawSub 1 45 0 80 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_6 : CacheVal (projR2RawSub 1 45 0 96 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_7 : CacheVal (projR2RawSub 1 45 0 112 14 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_0_exp : CacheVal (expandRowsL (bandSBit 1 45 0) (126 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 64) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 32) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 16) cH_1_45_0_0.val cH_1_45_0_1.val) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 16) cH_1_45_0_2.val cH_1_45_0_3.val)) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 32) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 16) cH_1_45_0_4.val cH_1_45_0_5.val) (catRowsL (bandSBit 1 45 0 * (1 <<< (14 - 1)) * 16) cH_1_45_0_6.val cH_1_45_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_1_0 : CacheVal (projR2RawSub 1 45 1 0 13 (bandWord bands262k 1) (edgeWord edges64_1 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_1_1 : CacheVal (projR2RawSub 1 45 1 13 13 (bandWord bands262k 1) (edgeWord edges64_1 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_1_exp : CacheVal (expandRowsL (bandSBit 1 45 1) (26 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 45 1 * (1 <<< (14 - 1)) * 13) cH_1_45_1_0.val cH_1_45_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_2_0 : CacheVal (projR2RawSub 1 45 2 0 10 (bandWord bands262k 2) (edgeWord edges64_1 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_2_1 : CacheVal (projR2RawSub 1 45 2 10 9 (bandWord bands262k 2) (edgeWord edges64_1 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_2_exp : CacheVal (expandRowsL (bandSBit 1 45 2) (19 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 45 2 * (1 <<< (14 - 1)) * 10) cH_1_45_2_0.val cH_1_45_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_3_0 : CacheVal (projR2RawSub 1 45 3 0 8 (bandWord bands262k 3) (edgeWord edges64_1 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_3_1 : CacheVal (projR2RawSub 1 45 3 8 8 (bandWord bands262k 3) (edgeWord edges64_1 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_4_0 : CacheVal (projR2RawSub 1 45 4 0 7 (bandWord bands262k 4) (edgeWord edges64_1 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_4_1 : CacheVal (projR2RawSub 1 45 4 7 7 (bandWord bands262k 4) (edgeWord edges64_1 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_5_0 : CacheVal (projR2RawSub 1 45 5 0 11 (bandWord bands262k 5) (edgeWord edges64_1 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45_6_0 : CacheVal (projR2RawSub 1 45 6 0 9 (bandWord bands262k 6) (edgeWord edges64_1 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_45 : Cache (trimAndPackRowsL 1 (catRowsL (8 * (1 <<< (14 - 1)) * 491) (catRowsL (8 * (1 <<< (14 - 1)) * 446) (catRowsL (8 * (1 <<< (14 - 1)) * 320) cH_1_45_R1_exp.val cH_1_45_0_exp.val) (catRowsL (8 * (1 <<< (14 - 1)) * 26) cH_1_45_1_exp.val cH_1_45_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 1)) * 30) (catRowsL (8 * (1 <<< (14 - 1)) * 16) (catRowsL (bandSBit 1 45 3 * (1 <<< (14 - 1)) * 8) cH_1_45_3_0.val cH_1_45_3_1.val) (catRowsL (bandSBit 1 45 4 * (1 <<< (14 - 1)) * 7) cH_1_45_4_0.val cH_1_45_4_1.val)) (catRowsL (8 * (1 <<< (14 - 1)) * 11) cH_1_45_5_0.val cH_1_45_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_45 : CondHist 1 45 8 := mkRootCondC hRoot_1_45 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_1_45 (catOK 320 (catOK 160 (r1Chunk bands262k edges64_1 hRoot_1_45 cH_1_45_R1_0) (r1Chunk bands262k edges64_1 hRoot_1_45 cH_1_45_R1_1)) (catOK 160 (r1Chunk bands262k edges64_1 hRoot_1_45 cH_1_45_R1_2) (r1Chunk bands262k edges64_1 hRoot_1_45 cH_1_45_R1_3))) cH_1_45_R1_exp) (expR2 320 126 hRoot_1_45 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands262k edges64_1 hRoot_1_45 cH_1_45_0_0) (r2Chunk 336 bands262k edges64_1 hRoot_1_45 cH_1_45_0_1)) (catOK 32 (r2Chunk 352 bands262k edges64_1 hRoot_1_45 cH_1_45_0_2) (r2Chunk 368 bands262k edges64_1 hRoot_1_45 cH_1_45_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands262k edges64_1 hRoot_1_45 cH_1_45_0_4) (r2Chunk 400 bands262k edges64_1 hRoot_1_45 cH_1_45_0_5)) (catOK 30 (r2Chunk 416 bands262k edges64_1 hRoot_1_45 cH_1_45_0_6) (r2Chunk 432 bands262k edges64_1 hRoot_1_45 cH_1_45_0_7)))) cH_1_45_0_exp)) (catOK 45 (expR2 446 26 hRoot_1_45 (catOK 26 (r2Chunk 446 bands262k edges64_1 hRoot_1_45 cH_1_45_1_0) (r2Chunk 459 bands262k edges64_1 hRoot_1_45 cH_1_45_1_1)) cH_1_45_1_exp) (expR2 472 19 hRoot_1_45 (catOK 19 (r2Chunk 472 bands262k edges64_1 hRoot_1_45 cH_1_45_2_0) (r2Chunk 482 bands262k edges64_1 hRoot_1_45 cH_1_45_2_1)) cH_1_45_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands262k edges64_1 hRoot_1_45 cH_1_45_3_0) (r2Chunk 499 bands262k edges64_1 hRoot_1_45 cH_1_45_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands262k edges64_1 hRoot_1_45 cH_1_45_4_0) (r2Chunk 514 bands262k edges64_1 hRoot_1_45 cH_1_45_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands262k edges64_1 hRoot_1_45 cH_1_45_5_0)) (castS8 (r2Chunk 532 bands262k edges64_1 hRoot_1_45 cH_1_45_6_0))))) cH_1_45
private theorem hRoot_1_33 : RootOK 1 33 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_R1_0 : CacheVal (projR1RawSub 1 33 0 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_R1_1 : CacheVal (projR1RawSub 1 33 80 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_R1_2 : CacheVal (projR1RawSub 1 33 160 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_R1_3 : CacheVal (projR1RawSub 1 33 240 80 bands262k.bR1 edges64_1.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 1))) (catRowsL (1 * (1 <<< (14 - 1)) * 160) (catRowsL (1 * (1 <<< (14 - 1)) * 80) cH_1_33_R1_0.val cH_1_33_R1_1.val) (catRowsL (1 * (1 <<< (14 - 1)) * 80) cH_1_33_R1_2.val cH_1_33_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_0 : CacheVal (projR2RawSub 1 33 0 0 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_1 : CacheVal (projR2RawSub 1 33 0 16 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_2 : CacheVal (projR2RawSub 1 33 0 32 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_3 : CacheVal (projR2RawSub 1 33 0 48 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_4 : CacheVal (projR2RawSub 1 33 0 64 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_5 : CacheVal (projR2RawSub 1 33 0 80 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_6 : CacheVal (projR2RawSub 1 33 0 96 16 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_7 : CacheVal (projR2RawSub 1 33 0 112 14 (bandWord bands262k 0) (edgeWord edges64_1 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_0_exp : CacheVal (expandRowsL (bandSBit 1 33 0) (126 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 64) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 32) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 16) cH_1_33_0_0.val cH_1_33_0_1.val) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 16) cH_1_33_0_2.val cH_1_33_0_3.val)) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 32) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 16) cH_1_33_0_4.val cH_1_33_0_5.val) (catRowsL (bandSBit 1 33 0 * (1 <<< (14 - 1)) * 16) cH_1_33_0_6.val cH_1_33_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_1_0 : CacheVal (projR2RawSub 1 33 1 0 13 (bandWord bands262k 1) (edgeWord edges64_1 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_1_1 : CacheVal (projR2RawSub 1 33 1 13 13 (bandWord bands262k 1) (edgeWord edges64_1 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_1_exp : CacheVal (expandRowsL (bandSBit 1 33 1) (26 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 33 1 * (1 <<< (14 - 1)) * 13) cH_1_33_1_0.val cH_1_33_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_2_0 : CacheVal (projR2RawSub 1 33 2 0 10 (bandWord bands262k 2) (edgeWord edges64_1 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_2_1 : CacheVal (projR2RawSub 1 33 2 10 9 (bandWord bands262k 2) (edgeWord edges64_1 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_2_exp : CacheVal (expandRowsL (bandSBit 1 33 2) (19 * (1 <<< (14 - 1))) (catRowsL (bandSBit 1 33 2 * (1 <<< (14 - 1)) * 10) cH_1_33_2_0.val cH_1_33_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_3_0 : CacheVal (projR2RawSub 1 33 3 0 8 (bandWord bands262k 3) (edgeWord edges64_1 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_3_1 : CacheVal (projR2RawSub 1 33 3 8 8 (bandWord bands262k 3) (edgeWord edges64_1 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_4_0 : CacheVal (projR2RawSub 1 33 4 0 7 (bandWord bands262k 4) (edgeWord edges64_1 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_4_1 : CacheVal (projR2RawSub 1 33 4 7 7 (bandWord bands262k 4) (edgeWord edges64_1 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_5_0 : CacheVal (projR2RawSub 1 33 5 0 11 (bandWord bands262k 5) (edgeWord edges64_1 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33_6_0 : CacheVal (projR2RawSub 1 33 6 0 9 (bandWord bands262k 6) (edgeWord edges64_1 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_33 : Cache (trimAndPackRowsL 1 (catRowsL (8 * (1 <<< (14 - 1)) * 491) (catRowsL (8 * (1 <<< (14 - 1)) * 446) (catRowsL (8 * (1 <<< (14 - 1)) * 320) cH_1_33_R1_exp.val cH_1_33_0_exp.val) (catRowsL (8 * (1 <<< (14 - 1)) * 26) cH_1_33_1_exp.val cH_1_33_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 1)) * 30) (catRowsL (8 * (1 <<< (14 - 1)) * 16) (catRowsL (bandSBit 1 33 3 * (1 <<< (14 - 1)) * 8) cH_1_33_3_0.val cH_1_33_3_1.val) (catRowsL (bandSBit 1 33 4 * (1 <<< (14 - 1)) * 7) cH_1_33_4_0.val cH_1_33_4_1.val)) (catRowsL (8 * (1 <<< (14 - 1)) * 11) cH_1_33_5_0.val cH_1_33_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_33 : CondHist 1 33 8 := mkRootCondC hRoot_1_33 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_1_33 (catOK 320 (catOK 160 (r1Chunk bands262k edges64_1 hRoot_1_33 cH_1_33_R1_0) (r1Chunk bands262k edges64_1 hRoot_1_33 cH_1_33_R1_1)) (catOK 160 (r1Chunk bands262k edges64_1 hRoot_1_33 cH_1_33_R1_2) (r1Chunk bands262k edges64_1 hRoot_1_33 cH_1_33_R1_3))) cH_1_33_R1_exp) (expR2 320 126 hRoot_1_33 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands262k edges64_1 hRoot_1_33 cH_1_33_0_0) (r2Chunk 336 bands262k edges64_1 hRoot_1_33 cH_1_33_0_1)) (catOK 32 (r2Chunk 352 bands262k edges64_1 hRoot_1_33 cH_1_33_0_2) (r2Chunk 368 bands262k edges64_1 hRoot_1_33 cH_1_33_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands262k edges64_1 hRoot_1_33 cH_1_33_0_4) (r2Chunk 400 bands262k edges64_1 hRoot_1_33 cH_1_33_0_5)) (catOK 30 (r2Chunk 416 bands262k edges64_1 hRoot_1_33 cH_1_33_0_6) (r2Chunk 432 bands262k edges64_1 hRoot_1_33 cH_1_33_0_7)))) cH_1_33_0_exp)) (catOK 45 (expR2 446 26 hRoot_1_33 (catOK 26 (r2Chunk 446 bands262k edges64_1 hRoot_1_33 cH_1_33_1_0) (r2Chunk 459 bands262k edges64_1 hRoot_1_33 cH_1_33_1_1)) cH_1_33_1_exp) (expR2 472 19 hRoot_1_33 (catOK 19 (r2Chunk 472 bands262k edges64_1 hRoot_1_33 cH_1_33_2_0) (r2Chunk 482 bands262k edges64_1 hRoot_1_33 cH_1_33_2_1)) cH_1_33_2_exp))) (catOK 50 (catOK 30 (castS8 (catOK 16 (r2Chunk 491 bands262k edges64_1 hRoot_1_33 cH_1_33_3_0) (r2Chunk 499 bands262k edges64_1 hRoot_1_33 cH_1_33_3_1))) (castS8 (catOK 14 (r2Chunk 507 bands262k edges64_1 hRoot_1_33 cH_1_33_4_0) (r2Chunk 514 bands262k edges64_1 hRoot_1_33 cH_1_33_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands262k edges64_1 hRoot_1_33 cH_1_33_5_0)) (castS8 (r2Chunk 532 bands262k edges64_1 hRoot_1_33 cH_1_33_6_0))))) cH_1_33
end Task4791Bundle
