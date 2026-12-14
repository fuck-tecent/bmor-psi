import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPipe

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
private theorem hRoot_0_9 : RootOK 0 9 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_R1_0 : CacheVal (projR1RawSub 0 9 0 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_R1_1 : CacheVal (projR1RawSub 0 9 80 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_R1_2 : CacheVal (projR1RawSub 0 9 160 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_R1_3 : CacheVal (projR1RawSub 0 9 240 80 bands524k.bR1 edges64_0.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 0))) (catRowsL (1 * (1 <<< (14 - 0)) * 160) (catRowsL (1 * (1 <<< (14 - 0)) * 80) cH09_R1_0.val cH09_R1_1.val) (catRowsL (1 * (1 <<< (14 - 0)) * 80) cH09_R1_2.val cH09_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_0 : CacheVal (projR2RawSub 0 9 0 0 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_1 : CacheVal (projR2RawSub 0 9 0 16 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_2 : CacheVal (projR2RawSub 0 9 0 32 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_3 : CacheVal (projR2RawSub 0 9 0 48 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_4 : CacheVal (projR2RawSub 0 9 0 64 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_5 : CacheVal (projR2RawSub 0 9 0 80 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_6 : CacheVal (projR2RawSub 0 9 0 96 16 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_7 : CacheVal (projR2RawSub 0 9 0 112 14 (bandWord bands524k 0) (edgeWord edges64_0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_0_exp : CacheVal (expandRowsL (bandSBit 0 9 0) (126 * (1 <<< (14 - 0))) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 64) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 32) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 16) cH09_0_0.val cH09_0_1.val) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 16) cH09_0_2.val cH09_0_3.val)) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 32) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 16) cH09_0_4.val cH09_0_5.val) (catRowsL (bandSBit 0 9 0 * (1 <<< (14 - 0)) * 16) cH09_0_6.val cH09_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_1_0 : CacheVal (projR2RawSub 0 9 1 0 7 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_1_1 : CacheVal (projR2RawSub 0 9 1 7 7 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_1_2 : CacheVal (projR2RawSub 0 9 1 14 6 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_1_3 : CacheVal (projR2RawSub 0 9 1 20 6 (bandWord bands524k 1) (edgeWord edges64_0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_1_exp : CacheVal (expandRowsL (bandSBit 0 9 1) (26 * (1 <<< (14 - 0))) (catRowsL (bandSBit 0 9 1 * (1 <<< (14 - 0)) * 14) (catRowsL (bandSBit 0 9 1 * (1 <<< (14 - 0)) * 7) cH09_1_0.val cH09_1_1.val) (catRowsL (bandSBit 0 9 1 * (1 <<< (14 - 0)) * 6) cH09_1_2.val cH09_1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_2_0 : CacheVal (projR2RawSub 0 9 2 0 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_2_1 : CacheVal (projR2RawSub 0 9 2 5 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_2_2 : CacheVal (projR2RawSub 0 9 2 10 5 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_2_3 : CacheVal (projR2RawSub 0 9 2 15 4 (bandWord bands524k 2) (edgeWord edges64_0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_3_0 : CacheVal (projR2RawSub 0 9 3 0 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_3_1 : CacheVal (projR2RawSub 0 9 3 4 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_3_2 : CacheVal (projR2RawSub 0 9 3 8 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_3_3 : CacheVal (projR2RawSub 0 9 3 12 4 (bandWord bands524k 3) (edgeWord edges64_0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_4_0 : CacheVal (projR2RawSub 0 9 4 0 4 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_4_1 : CacheVal (projR2RawSub 0 9 4 4 4 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_4_2 : CacheVal (projR2RawSub 0 9 4 8 3 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_4_3 : CacheVal (projR2RawSub 0 9 4 11 3 (bandWord bands524k 4) (edgeWord edges64_0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_5_0 : CacheVal (projR2RawSub 0 9 5 0 4 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_5_1 : CacheVal (projR2RawSub 0 9 5 4 4 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_5_2 : CacheVal (projR2RawSub 0 9 5 8 3 (bandWord bands524k 5) (edgeWord edges64_0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_6_0 : CacheVal (projR2RawSub 0 9 6 0 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_6_1 : CacheVal (projR2RawSub 0 9 6 3 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH09_6_2 : CacheVal (projR2RawSub 0 9 6 6 3 (bandWord bands524k 6) (edgeWord edges64_0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHist524_9 : Cache (trimAndPackRowsL 0 (catRowsL (8 * (1 <<< (14 - 0)) * 491) (catRowsL (8 * (1 <<< (14 - 0)) * 446) (catRowsL (8 * (1 <<< (14 - 0)) * 320) cH09_R1_exp.val cH09_0_exp.val) (catRowsL (8 * (1 <<< (14 - 0)) * 26) cH09_1_exp.val (catRowsL (bandSBit 0 9 2 * (1 <<< (14 - 0)) * 10) (catRowsL (bandSBit 0 9 2 * (1 <<< (14 - 0)) * 5) cH09_2_0.val cH09_2_1.val) (catRowsL (bandSBit 0 9 2 * (1 <<< (14 - 0)) * 5) cH09_2_2.val cH09_2_3.val)))) (catRowsL (8 * (1 <<< (14 - 0)) * 30) (catRowsL (8 * (1 <<< (14 - 0)) * 16) (catRowsL (bandSBit 0 9 3 * (1 <<< (14 - 0)) * 8) (catRowsL (bandSBit 0 9 3 * (1 <<< (14 - 0)) * 4) cH09_3_0.val cH09_3_1.val) (catRowsL (bandSBit 0 9 3 * (1 <<< (14 - 0)) * 4) cH09_3_2.val cH09_3_3.val)) (catRowsL (bandSBit 0 9 4 * (1 <<< (14 - 0)) * 8) (catRowsL (bandSBit 0 9 4 * (1 <<< (14 - 0)) * 4) cH09_4_0.val cH09_4_1.val) (catRowsL (bandSBit 0 9 4 * (1 <<< (14 - 0)) * 3) cH09_4_2.val cH09_4_3.val))) (catRowsL (8 * (1 <<< (14 - 0)) * 11) (catRowsL (bandSBit 0 9 5 * (1 <<< (14 - 0)) * 4) cH09_5_0.val (catRowsL (bandSBit 0 9 5 * (1 <<< (14 - 0)) * 4) cH09_5_1.val cH09_5_2.val)) (catRowsL (bandSBit 0 9 6 * (1 <<< (14 - 0)) * 3) cH09_6_0.val (catRowsL (bandSBit 0 9 6 * (1 <<< (14 - 0)) * 3) cH09_6_1.val cH09_6_2.val)))))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def hist524_9 : CondHist 0 9 8 := mkRootCondC hRoot_0_9 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_0_9 (catOK 320 (catOK 160 (r1Chunk bands524k edges64_0 hRoot_0_9 cH09_R1_0) (r1Chunk bands524k edges64_0 hRoot_0_9 cH09_R1_1)) (catOK 160 (r1Chunk bands524k edges64_0 hRoot_0_9 cH09_R1_2) (r1Chunk bands524k edges64_0 hRoot_0_9 cH09_R1_3))) cH09_R1_exp) (expR2 320 126 hRoot_0_9 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands524k edges64_0 hRoot_0_9 cH09_0_0) (r2Chunk 336 bands524k edges64_0 hRoot_0_9 cH09_0_1)) (catOK 32 (r2Chunk 352 bands524k edges64_0 hRoot_0_9 cH09_0_2) (r2Chunk 368 bands524k edges64_0 hRoot_0_9 cH09_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands524k edges64_0 hRoot_0_9 cH09_0_4) (r2Chunk 400 bands524k edges64_0 hRoot_0_9 cH09_0_5)) (catOK 30 (r2Chunk 416 bands524k edges64_0 hRoot_0_9 cH09_0_6) (r2Chunk 432 bands524k edges64_0 hRoot_0_9 cH09_0_7)))) cH09_0_exp)) (catOK 45 (expR2 446 26 hRoot_0_9 (catOK 26 (catOK 14 (r2Chunk 446 bands524k edges64_0 hRoot_0_9 cH09_1_0) (r2Chunk 453 bands524k edges64_0 hRoot_0_9 cH09_1_1)) (catOK 12 (r2Chunk 460 bands524k edges64_0 hRoot_0_9 cH09_1_2) (r2Chunk 466 bands524k edges64_0 hRoot_0_9 cH09_1_3))) cH09_1_exp) (castS8 (catOK 19 (catOK 10 (r2Chunk 472 bands524k edges64_0 hRoot_0_9 cH09_2_0) (r2Chunk 477 bands524k edges64_0 hRoot_0_9 cH09_2_1)) (catOK 9 (r2Chunk 482 bands524k edges64_0 hRoot_0_9 cH09_2_2) (r2Chunk 487 bands524k edges64_0 hRoot_0_9 cH09_2_3)))))) (catOK 50 (catOK 30 (castS8 (catOK 16 (catOK 8 (r2Chunk 491 bands524k edges64_0 hRoot_0_9 cH09_3_0) (r2Chunk 495 bands524k edges64_0 hRoot_0_9 cH09_3_1)) (catOK 8 (r2Chunk 499 bands524k edges64_0 hRoot_0_9 cH09_3_2) (r2Chunk 503 bands524k edges64_0 hRoot_0_9 cH09_3_3)))) (castS8 (catOK 14 (catOK 8 (r2Chunk 507 bands524k edges64_0 hRoot_0_9 cH09_4_0) (r2Chunk 511 bands524k edges64_0 hRoot_0_9 cH09_4_1)) (catOK 6 (r2Chunk 515 bands524k edges64_0 hRoot_0_9 cH09_4_2) (r2Chunk 518 bands524k edges64_0 hRoot_0_9 cH09_4_3))))) (catOK 20 (castS8 (catOK 11 (r2Chunk 521 bands524k edges64_0 hRoot_0_9 cH09_5_0) (catOK 7 (r2Chunk 525 bands524k edges64_0 hRoot_0_9 cH09_5_1) (r2Chunk 529 bands524k edges64_0 hRoot_0_9 cH09_5_2)))) (castS8 (catOK 9 (r2Chunk 532 bands524k edges64_0 hRoot_0_9 cH09_6_0) (catOK 6 (r2Chunk 535 bands524k edges64_0 hRoot_0_9 cH09_6_1) (r2Chunk 538 bands524k edges64_0 hRoot_0_9 cH09_6_2))))))) cHist524_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_0 : Cache (primRow0Fast 0 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_1 : Cache (primRow0Fast 1 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_2 : Cache (primRow0Fast 2 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_3 : Cache (primRow0Fast 3 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_4 : Cache (primRow0Fast 4 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP524_5 : Cache (primRow0Fast 5 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim524k_raw : Cache (sumListWordsL [cP524_0.val, cP524_1.val, cP524_2.val, cP524_3.val, cP524_4.val, cP524_5.val] 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
private def mkCacheOf {x : ℕ} (v : ℕ) (h : v = x) : Cache x :=
  ⟨v, by rw [h]; exact (Nat.mul_one x).symm⟩
noncomputable def cPrim524k : Cache (computePrimHist0Fast hist524_9.word) :=
  mkCacheOf cPrim524k_raw.val (by
    rw [cPrim524k_raw.eq, cP524_0.eq, cP524_1.eq, cP524_2.eq, cP524_3.eq, cP524_4.eq, cP524_5.eq, ← computePrimHist0Fast_split])
noncomputable def primHist524k : PrimHist 0 := mkPrimHist0Fast hist524_9 cPrim524k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim262k : Cache (computeCoarsenPrimFast 0 primHist524k.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def primHist262k : PrimHist 1 := coarsenPrimHistFast (by decide) primHist524k cPrim262k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim131k : Cache (computeCoarsenPrimFast 1 primHist262k.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def primHist131k : PrimHist 2 := coarsenPrimHistFast (by decide) primHist262k cPrim131k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim65k : Cache (computeCoarsenPrimFast 2 primHist131k.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def primHist65k : PrimHist 3 := coarsenPrimHistFast (by decide) primHist131k cPrim65k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prim65k_mod_eq : (primHist65k.word % ((1 <<< 28) - 1)) = 141719357 := by decide +kernel
theorem count_one_total {tk : ℕ} (htk : tk < 4) :
    ∑ i ∈ range (tierN1 tk), count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) = 141719357 := by
  rw [sum_count_one_eq_card htk]
  have hmod := Low43.HistLanes.word_mod 28 (tierN1 3) (fun i => count 1 Bval (logBin (tierR 3)) 1 0 (tierO 3 + i))
  rw [Nat.ModEq, Low43.HistLanes.total] at hmod
  have hpw : Low43.HistLanes.packed 28 (tierN1 3) (fun i => count 1 Bval (logBin (tierR 3)) 1 0 (tierO 3 + i)) = primHist65k.word :=
    primHist65k.hword.symm
  rw [hpw, sum_count_one_eq_card (by decide), Nat.mod_eq_of_lt card_atom_lt_2p28,
    ← Nat.one_shiftLeft 28, prim65k_mod_eq] at hmod
  exact hmod.symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_1 : Cache (load primHist524k.word fun pw => spreadG 17 (tierW 0) 56 (tierN1 0) pw) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_2 : Cache ((cP0_1.val * cP0_1.val) &&& ((1 <<< (56 * tierLenK 0 2)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3 : Cache (((cP0_2.val &&& ((1 <<< (56 * tierLenK 0 3)) - 1)) * (cP0_1.val &&& ((1 <<< (56 * tierLenK 0 3)) - 1))) &&& ((1 <<< (56 * tierLenK 0 3)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_4 : Cache (((cP0_2.val &&& ((1 <<< (56 * tierLenK 0 4)) - 1)) * (cP0_2.val &&& ((1 <<< (56 * tierLenK 0 4)) - 1))) &&& ((1 <<< (56 * tierLenK 0 4)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_5 : Cache (((cP0_4.val &&& ((1 <<< (56 * tierLenK 0 5)) - 1)) * (cP0_1.val &&& ((1 <<< (56 * tierLenK 0 5)) - 1))) &&& ((1 <<< (56 * tierLenK 0 5)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_6 : Cache (((cP0_3.val &&& ((1 <<< (56 * tierLenK 0 6)) - 1)) * (cP0_3.val &&& ((1 <<< (56 * tierLenK 0 6)) - 1))) &&& ((1 <<< (56 * tierLenK 0 6)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_7 : Cache (((cP0_6.val &&& ((1 <<< (56 * tierLenK 0 7)) - 1)) * (cP0_1.val &&& ((1 <<< (56 * tierLenK 0 7)) - 1))) &&& ((1 <<< (56 * tierLenK 0 7)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim0_pL : Cache (mpPL 0 56 cP0_1.val cP0_3.val cP0_5.val cP0_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim0_nL : Cache (mpNL 0 56 cP0_2.val cP0_4.val cP0_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim0_pH : Cache (mpPH 0 56 cP0_1.val cP0_3.val cP0_5.val cP0_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrim0_nH : Cache (mpNH 0 56 cP0_2.val cP0_4.val cP0_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cPrim0_caps :
    (allLeConst 56 (tierN1 0) cP0_1.val (primMaxK 0 1) && allLeConst 56 (tierLenK 0 2) cP0_2.val (primMaxK 0 2) &&
     allLeConst 56 (tierLenK 0 3) cP0_3.val (primMaxK 0 3) && allLeConst 56 (tierLenK 0 4) cP0_4.val (primMaxK 0 4) &&
     allLeConst 56 (tierLenK 0 5) cP0_5.val (primMaxK 0 5) && allLeConst 56 (tierLenK 0 6) cP0_6.val (primMaxK 0 6) &&
     allLeConst 56 (tierLenK 0 7) cP0_7.val (primMaxK 0 7)) = true := by decide +kernel
noncomputable def cPrimRes524k : CacheVal (computePrimResult 0 primHist524k.word) :=
  ⟨⟨cPrim0_pL.val, cPrim0_nL.val, cPrim0_pH.val, cPrim0_nH.val, true⟩, by
    have h1 : cP0_1.val = spreadG 17 (tierW 0) 56 (tierN1 0) primHist524k.word := by rw [cP0_1.eq, load_eq]
    rw [computePrimResult_unfold 0 primHist524k.word cP0_1.val cP0_2.val cP0_3.val cP0_4.val cP0_5.val cP0_6.val cP0_7.val (by decide)
      h1 cP0_2.eq cP0_3.eq cP0_4.eq cP0_5.eq cP0_6.eq cP0_7.eq, cPrim0_caps,
      ← mp4_eq 0 56 cP0_1.val cP0_2.val cP0_3.val cP0_4.val cP0_5.val cP0_6.val cP0_7.val,
      cPrim0_pL.eq, cPrim0_nL.eq, cPrim0_pH.eq, cPrim0_nH.eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrimRes262k : CacheVal (computePrimResult 1 primHist262k.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrimRes131k : CacheVal (computePrimResult 2 primHist131k.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cPrimRes65k  : CacheVal (computePrimResult 3 primHist65k.word)  := by refine ⟨?v, ?c⟩; case c => reduce; rfl
private theorem primCaps_ok_0 : cPrimRes524k.val.capsOK = true := rfl
private theorem primCaps_ok_1 : cPrimRes262k.val.capsOK = true := by decide +kernel
private theorem primCaps_ok_2 : cPrimRes131k.val.capsOK = true := by decide +kernel
private theorem primCaps_ok_3 : cPrimRes65k.val.capsOK  = true := by decide +kernel
private theorem prim_step_bound {tk k : ℕ} (htk : tk < 4) (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hprev : ∀ b < tierLenK tk k, count 1 Bval (logBin (tierR tk)) k 0 (k * tierO tk + b) ≤ primMaxK tk k) :
    ∀ b < tierLenK tk (k + 1), count 1 Bval (logBin (tierR tk)) (k + 1) 0 ((k + 1) * tierO tk + b) < 2 ^ 55 := by
  intro b hb
  rw [count_one_add_conv]
  have hL_le : tierLenK tk (k + 1) ≤ tierLenK tk k := by
    unfold tierLenK; have := Nat.mul_le_mul_right (tierO tk) (show k ≤ k + 1 by omega); omega
  have hzero1 : ∀ m, m < tierO tk ∨ tierO tk + tierN1 tk ≤ m → count 1 Bval (logBin (tierR tk)) 1 0 m = 0 := fun m hm =>
    count_one_zero_gen fun a => by have := atom_bin_bounds_a htk a; omega
  have hzeroK : ∀ j < k * tierO tk, count 1 Bval (logBin (tierR tk)) k 0 j = 0 := fun j hj =>
    count_zero_of_lt_mul_o (logBin_good (tierR tk) Bval) (fun m h47 hB => (atom_bin_bounds htk h47 hB).1) k 0 j hj
  have hbound : ∑ j ∈ range ((k + 1) * tierO tk + b + 1),
      count 1 Bval (logBin (tierR tk)) k 0 j * count 1 Bval (logBin (tierR tk)) 1 0 ((k + 1) * tierO tk + b - j) ≤
      primMaxK tk k * ∑ i ∈ range (tierN1 tk), count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) := by
    have hsplit := Finset.sum_le_sum (s := range ((k + 1) * tierO tk + b + 1)) fun j hj => show
        count 1 Bval (logBin (tierR tk)) k 0 j * count 1 Bval (logBin (tierR tk)) 1 0 ((k + 1) * tierO tk + b - j) ≤
        primMaxK tk k * count 1 Bval (logBin (tierR tk)) 1 0 ((k + 1) * tierO tk + b - j) by
      have hjle := mem_range.mp hj
      by_cases hlt : j < k * tierO tk
      · rw [hzeroK j hlt, Nat.zero_mul]; exact Nat.zero_le _
      · by_cases hgt : k * tierO tk + b < j
        · rw [hzero1 _ (Or.inl (by rw [Nat.add_mul, Nat.one_mul] at hjle ⊢; omega)), Nat.mul_zero, Nat.mul_zero]
        · have := hprev (j - k * tierO tk) (by omega)
          rw [Nat.add_sub_cancel' (by omega)] at this; exact Nat.mul_le_mul_right _ this
    refine hsplit.trans ?_; rw [← Finset.mul_sum]; refine Nat.mul_le_mul_left _ ?_
    have hsub1 : ∀ j, (k + 1) * tierO tk + b - j = (k + 1) * tierO tk + b + 1 - 1 - j := fun j => by omega
    simp_rw [hsub1]; rw [Finset.sum_range_reflect (fun t => count 1 Bval (logBin (tierR tk)) 1 0 t)]
    have hsub : (range ((k + 1) * tierO tk + b + 1)).filter (fun t => tierO tk ≤ t ∧ t < tierO tk + tierN1 tk) ⊆
        (range (tierN1 tk)).image (fun i => tierO tk + i) := fun t ht => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨t - tierO tk, mem_range.mpr (by omega), Nat.add_sub_cancel' h1⟩
    calc ∑ t ∈ range ((k + 1) * tierO tk + b + 1), count 1 Bval (logBin (tierR tk)) 1 0 t
        = ∑ t ∈ (range ((k + 1) * tierO tk + b + 1)).filter (fun t => tierO tk ≤ t ∧ t < tierO tk + tierN1 tk),
            count 1 Bval (logBin (tierR tk)) 1 0 t := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : tierO tk ≤ t ∧ t < tierO tk + tierN1 tk
          · simp [h]
          · simp [h]; exact hzero1 t (by omega)
      _ ≤ ∑ t ∈ (range (tierN1 tk)).image (fun i => tierO tk + i), count 1 Bval (logBin (tierR tk)) 1 0 t := Finset.sum_le_sum_of_subset hsub
      _ = ∑ i ∈ range (tierN1 tk), count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) := Finset.sum_image (fun a _ b _ h => by omega)
  rw [count_one_total htk] at hbound
  have hlt55 : primMaxK tk k * 141719357 < 2 ^ 55 := by interval_cases tk <;> interval_cases k <;> decide
  omega
private theorem prim_result_sound {tk : ℕ} (htk : tk < 4) (P : PrimHist tk)
    (res : PrimResult) (hres : res = computePrimResult tk P.word) (hok : res.capsOK = true) :
    (∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, count 1 Bval (logBin (tierR tk)) k 0 b ≤ primMaxK tk k) ∧
    (∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, count 1 Bval (logBin (tierR tk)) k 0 b < 2 ^ (tierW tk - 1)) ∧
    let T := tierOf tk
    let lo1 := fun i => 420 * loSum 1 Bval (logBin (tierR tk)) 1 0 (T.J i) + 140 * loSum 1 Bval (logBin (tierR tk)) 3 0 (T.J i) +
      84 * loSum 1 Bval (logBin (tierR tk)) 5 0 (T.J i) + 60 * loSum 1 Bval (logBin (tierR tk)) 7 0 (T.J i)
    let hi2 := fun i => 210 * hiSum 1 Bval (logBin (tierR tk)) 2 0 (T.J i) + 105 * hiSum 1 Bval (logBin (tierR tk)) 4 0 (T.J i) +
      70 * hiSum 1 Bval (logBin (tierR tk)) 6 0 (T.J i)
    let hi1 := fun i => 420 * hiSum 1 Bval (logBin (tierR tk)) 1 0 (T.J i) + 140 * hiSum 1 Bval (logBin (tierR tk)) 3 0 (T.J i) +
      84 * hiSum 1 Bval (logBin (tierR tk)) 5 0 (T.J i) + 60 * hiSum 1 Bval (logBin (tierR tk)) 7 0 (T.J i)
    let lo2 := fun i => 210 * loSum 1 Bval (logBin (tierR tk)) 2 0 (T.J i) + 105 * loSum 1 Bval (logBin (tierR tk)) 4 0 (T.J i) +
      70 * loSum 1 Bval (logBin (tierR tk)) 6 0 (T.J i)
    res.pL = packed 128 (tierNC tk) lo1 ∧ res.nL = packed 128 (tierNC tk) hi2 ∧
    res.pH = packed 128 (tierNC tk) hi1 ∧ res.nH = packed 128 (tierNC tk) lo2 ∧
    (∀ i < tierNC tk, lo1 i ≤ orbitCap tk ∧ hi2 i ≤ orbitCap tk ∧ hi1 i ≤ orbitCap tk ∧ lo2 i ≤ orbitCap tk) := by
  have hmax_half : ∀ k, 1 ≤ k → k ≤ 7 → primMaxK tk k < 2 ^ (tierW tk - 1) := fun k hk1 hk7 => by interval_cases tk <;> interval_cases k <;> decide
  have hmax_55 : ∀ k, 1 ≤ k → k ≤ 7 → primMaxK tk k < 2 ^ 55 := fun k hk1 hk7 => by interval_cases tk <;> interval_cases k <;> decide
  have hL24 : ∀ k, 1 ≤ k → k ≤ 7 → tierLenK tk k < 2 ^ 24 := fun k hk1 hk7 => by interval_cases tk <;> interval_cases k <;> decide
  have hn1_L1 : tierN1 tk ≤ tierLenK tk 1 := by interval_cases tk <;> decide
  have hn1_24 : tierN1 tk < 2 ^ 24 := by interval_cases tk <;> decide
  have hL2 : tierN1 tk ≤ tierLenK tk 2 := by interval_cases tk <;> decide
  have ho_pos : 0 < tierO tk := by interval_cases tk <;> decide
  have hw1_pos : 0 < tierW tk := by interval_cases tk <;> decide
  have hw1_ge16 : 16 ≤ tierW tk := by interval_cases tk <;> decide
  have hw1_le56 : tierW tk ≤ 56 := by interval_cases tk <;> decide
  have hJ : ∀ i, (tierOf tk).J i = tierJ0 tk + tierStride tk * i := fun i => by interval_cases tk <;> rfl
  have hzeroK : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b < k * tierO tk, count 1 Bval (logBin (tierR tk)) k 0 b = 0 :=
    fun k _ _ b hb => count_zero_of_lt_mul_o (logBin_good (tierR tk) Bval) (fun m h47 hB => (atom_bin_bounds htk h47 hB).1) k 0 b hb
  have hzero1_hi : ∀ i, tierN1 tk ≤ i → count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) = 0 := fun i hi =>
    count_one_zero_gen fun a => by have := atom_bin_bounds_a htk a; omega
  let cF := fun k t => count 1 Bval (logBin (tierR tk)) k 0 (k * tierO tk + t)
  have hconv : ∀ a b, 1 ≤ a → a ≤ 7 → 1 ≤ b → b ≤ 7 → ∀ t, cF (a + b) t = ∑ j ∈ range (t + 1), cF a j * cF b (t - j) := fun a b ha ha7 hb hb7 t => by
    dsimp only [cF]; rw [count_one_add_conv]
    rw [show (a + b) * tierO tk + t + 1 = a * tierO tk + (b * tierO tk + t + 1) by ring, Finset.sum_range_add]
    have hz1 : ∑ x ∈ range (a * tierO tk), count 1 Bval (logBin (tierR tk)) a 0 x *
        count 1 Bval (logBin (tierR tk)) b 0 ((a + b) * tierO tk + t - x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hzeroK a ha ha7 x (mem_range.mp hx), Nat.zero_mul]
    rw [hz1, Nat.zero_add, show b * tierO tk + t + 1 = (t + 1) + b * tierO tk by ring, Finset.sum_range_add]
    have hbo : 0 < b * tierO tk := Nat.mul_pos (by omega) ho_pos
    have hz2 : ∑ x ∈ range (b * tierO tk), count 1 Bval (logBin (tierR tk)) a 0 (a * tierO tk + (t + 1 + x)) *
        count 1 Bval (logBin (tierR tk)) b 0 ((a + b) * tierO tk + t - (a * tierO tk + (t + 1 + x))) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzeroK b hb hb7 _ (by rw [Nat.add_mul]; omega), Nat.mul_zero]
    rw [hz2, Nat.add_zero]; refine Finset.sum_congr rfl fun j hj => by congr 2; rw [Nat.add_mul]; have := mem_range.mp hj; omega
  set P1 := spreadG 17 (tierW tk) 56 (tierN1 tk) P.word
  set P2 := (P1 * P1) &&& ((1 <<< (56 * tierLenK tk 2)) - 1)
  set P3 := ((P2 &&& ((1 <<< (56 * tierLenK tk 3)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 3)) - 1))) &&& ((1 <<< (56 * tierLenK tk 3)) - 1)
  set P4 := ((P2 &&& ((1 <<< (56 * tierLenK tk 4)) - 1)) * (P2 &&& ((1 <<< (56 * tierLenK tk 4)) - 1))) &&& ((1 <<< (56 * tierLenK tk 4)) - 1)
  set P5 := ((P4 &&& ((1 <<< (56 * tierLenK tk 5)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 5)) - 1))) &&& ((1 <<< (56 * tierLenK tk 5)) - 1)
  set P6 := ((P3 &&& ((1 <<< (56 * tierLenK tk 6)) - 1)) * (P3 &&& ((1 <<< (56 * tierLenK tk 6)) - 1))) &&& ((1 <<< (56 * tierLenK tk 6)) - 1)
  set P7 := ((P6 &&& ((1 <<< (56 * tierLenK tk 7)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 7)) - 1))) &&& ((1 <<< (56 * tierLenK tk 7)) - 1)
  have hres_unf := hres.trans (computePrimResult_unfold tk P.word P1 P2 P3 P4 P5 P6 P7 htk rfl rfl rfl rfl rfl rfl rfl)
  rw [hres_unf] at hok; dsimp only at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩, hok5⟩, hok6⟩, hok7⟩ := hok
  have hfitP1 : Fits (tierW tk) (tierN1 tk) (cF 1) := fun i hi => by
    dsimp only [cF]; rw [Nat.one_mul]
    exact (count_one_lt_2p16 htk hi).trans_le (Nat.pow_le_pow_right (by decide) hw1_ge16)
  have hP1 : P1 = packed 56 (tierN1 tk) (cF 1) := by
    dsimp only [P1]; rw [P.hword, show packed (tierW tk) (tierN1 tk) (fun i => count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i)) = packed (tierW tk) (tierN1 tk) (cF 1) from pack_congr _ _ fun i _ => by simp [cF],
      spreadG_eq 17 hw1_pos hw1_le56 _ hfitP1]
  have hP1_L : ∀ L, tierN1 tk ≤ L → packed 56 (tierN1 tk) (cF 1) = packed 56 L (cF 1) := fun L hL => by
    unfold packed word; conv_rhs => rw [show L = tierN1 tk + (L - tierN1 tk) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ range (L - tierN1 tk), cF 1 (tierN1 tk + x) * (2 ^ 56) ^ (tierN1 tk + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [cF]; rw [Nat.one_mul, hzero1_hi _ (by omega), Nat.zero_mul]
    rw [hz, Nat.add_zero]
  have hP1_trim : ∀ L, packed 56 (tierN1 tk) (cF 1) &&& ((1 <<< (56 * L)) - 1) = packed 56 L (cF 1) := fun L => by
    by_cases hle : tierN1 tk ≤ L
    · rw [hP1_L L hle, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (packed_lt 56 L (cF 1) fun i _ => by
          by_cases hi : i < tierN1 tk
          · dsimp only [cF]; rw [Nat.one_mul]; exact (count_one_lt_2p16 htk hi).trans (by decide)
          · dsimp only [cF]; rw [Nat.one_mul, hzero1_hi i (by omega)]; decide)]
    · exact packed_and_pref (by decide) (by omega) (cF 1) fun i hi => by
        dsimp only [cF]; rw [Nat.one_mul]; exact (count_one_lt_2p16 htk hi).trans (by decide)
  have h1_le : ∀ b < tierLenK tk 1, cF 1 b ≤ primMaxK tk 1 := fun b _ => by
    by_cases hb : b < tierN1 tk
    · rw [hP1] at hok1
      exact of_allLeConst (by decide) hn1_24 (fun i hi => by dsimp only [cF]; rw [Nat.one_mul]; exact (count_one_lt_2p16 htk hi).trans (by decide))
        (hmax_55 1 (by decide) (by decide)) hok1 hb
    · dsimp only [cF]; rw [Nat.one_mul, hzero1_hi b (by omega)]; exact Nat.zero_le _
  have hstep : ∀ a b k, 1 ≤ a → 1 ≤ b → a + b = k → k ≤ 7 →
      (∀ t < tierLenK tk (k - 1), cF (k - 1) t ≤ primMaxK tk (k - 1)) →
      ∀ (Wa Wb : ℕ), Wa = packed 56 (tierLenK tk k) (cF a) → Wb = packed 56 (tierLenK tk k) (cF b) →
      allLeConst 56 (tierLenK tk k) ((Wa * Wb) &&& ((1 <<< (56 * tierLenK tk k)) - 1)) (primMaxK tk k) = true →
      ((Wa * Wb) &&& ((1 <<< (56 * tierLenK tk k)) - 1)) = packed 56 (tierLenK tk k) (cF k) ∧
      (∀ t < tierLenK tk k, cF k t ≤ primMaxK tk k) := by
    intro a b k ha hb hab hk7 hprev Wa Wb hWa hWb hokK
    have hlt55 : ∀ t < tierLenK tk k, cF k t < 2 ^ 55 := by
      have := prim_step_bound htk (k := k - 1) (by omega) (by omega) hprev
      rwa [show k - 1 + 1 = k by omega] at this
    have hPk : (Wa * Wb) &&& ((1 <<< (56 * tierLenK tk k)) - 1) = packed 56 (tierLenK tk k) (cF k) := by
      rw [hWa, hWb, packed_mul_mod_eq (by decide) (cF a) (cF b) (fun t ht => by rw [← hconv a b ha (by omega) hb (by omega), hab]; exact (hlt55 t ht).trans (by decide))]
      exact pack_congr 56 _ fun t _ => by rw [← hconv a b ha (by omega) hb (by omega), hab]
    rw [hPk] at hokK
    exact ⟨hPk, fun t ht => of_allLeConst (by decide) (hL24 k (by omega) hk7) hlt55 (hmax_55 k (by omega) hk7) hokK ht⟩
  have htrim : ∀ a k, 1 ≤ a → a ≤ k → k ≤ 7 → (∀ t < tierLenK tk a, cF a t ≤ primMaxK tk a) →
      packed 56 (tierLenK tk a) (cF a) &&& ((1 <<< (56 * tierLenK tk k)) - 1) = packed 56 (tierLenK tk k) (cF a) :=
    fun a k ha hak hk7 hle => packed_and_pref (by decide) (by unfold tierLenK; have := Nat.mul_le_mul_right (tierO tk) hak; omega) (cF a)
      fun i hi => (hle i hi).trans_lt ((hmax_55 a ha (by omega)).trans (by decide))
  obtain ⟨hP2, h2_le⟩ : P2 = packed 56 (tierLenK tk 2) (cF 2) ∧ ∀ t < tierLenK tk 2, cF 2 t ≤ primMaxK tk 2 :=
    hstep 1 1 2 (by decide) (by decide) rfl (by decide) h1_le P1 P1 (hP1.trans (hP1_L _ hL2)) (hP1.trans (hP1_L _ hL2)) hok2
  obtain ⟨hP3, h3_le⟩ : P3 = packed 56 (tierLenK tk 3) (cF 3) ∧ ∀ t < tierLenK tk 3, cF 3 t ≤ primMaxK tk 3 :=
    hstep 2 1 3 (by decide) (by decide) rfl (by decide) h2_le _ _ (by rw [hP2]; exact htrim 2 3 (by decide) (by decide) (by decide) h2_le) (by rw [hP1]; exact hP1_trim _) hok3
  obtain ⟨hP4, h4_le⟩ : P4 = packed 56 (tierLenK tk 4) (cF 4) ∧ ∀ t < tierLenK tk 4, cF 4 t ≤ primMaxK tk 4 :=
    hstep 2 2 4 (by decide) (by decide) rfl (by decide) h3_le _ _ (by rw [hP2]; exact htrim 2 4 (by decide) (by decide) (by decide) h2_le) (by rw [hP2]; exact htrim 2 4 (by decide) (by decide) (by decide) h2_le) hok4
  obtain ⟨hP5, h5_le⟩ : P5 = packed 56 (tierLenK tk 5) (cF 5) ∧ ∀ t < tierLenK tk 5, cF 5 t ≤ primMaxK tk 5 :=
    hstep 4 1 5 (by decide) (by decide) rfl (by decide) h4_le _ _ (by rw [hP4]; exact htrim 4 5 (by decide) (by decide) (by decide) h4_le) (by rw [hP1]; exact hP1_trim _) hok5
  obtain ⟨hP6, h6_le⟩ : P6 = packed 56 (tierLenK tk 6) (cF 6) ∧ ∀ t < tierLenK tk 6, cF 6 t ≤ primMaxK tk 6 :=
    hstep 3 3 6 (by decide) (by decide) rfl (by decide) h5_le _ _ (by rw [hP3]; exact htrim 3 6 (by decide) (by decide) (by decide) h3_le) (by rw [hP3]; exact htrim 3 6 (by decide) (by decide) (by decide) h3_le) hok6
  obtain ⟨hP7, h7_le⟩ : P7 = packed 56 (tierLenK tk 7) (cF 7) ∧ ∀ t < tierLenK tk 7, cF 7 t ≤ primMaxK tk 7 :=
    hstep 6 1 7 (by decide) (by decide) rfl (by decide) h6_le _ _ (by rw [hP6]; exact htrim 6 7 (by decide) (by decide) (by decide) h6_le) (by rw [hP1]; exact hP1_trim _) hok7
  have hall_le : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, count 1 Bval (logBin (tierR tk)) k 0 b ≤ primMaxK tk k := fun k hk1 hk7 b hb => by
    by_cases hlt : b < k * tierO tk
    · rw [hzeroK k hk1 hk7 b hlt]; exact Nat.zero_le _
    · have ht : b - k * tierO tk < tierLenK tk k := by unfold tierLenK; omega
      have h' : cF k (b - k * tierO tk) ≤ primMaxK tk k := by interval_cases k <;> [exact h1_le _ ht; exact h2_le _ ht; exact h3_le _ ht; exact h4_le _ ht; exact h5_le _ ht; exact h6_le _ ht; exact h7_le _ ht]
      simpa only [cF, Nat.add_sub_cancel' (show k * tierO tk ≤ b by omega)] using h'
  have hall_half : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, count 1 Bval (logBin (tierR tk)) k 0 b < 2 ^ (tierW tk - 1) :=
    fun k hk1 hk7 b hb => (hall_le k hk1 hk7 b hb).trans_lt (hmax_half k hk1 hk7)
  have hfitK : ∀ m, 1 ≤ m → m ≤ 7 → Fits 56 (tierLenK tk m) (cF m) := fun m hm1 hm7 i hi =>
    (hall_le m hm1 hm7 _ (by unfold tierLenK at hi; omega)).trans_lt ((hmax_55 m hm1 hm7).trans (by decide))
  have hmp := momentPipe_eq htk (w := 56) (by decide) (by decide)
    (packed 56 (tierLenK tk 1) (cF 1)) (packed 56 (tierLenK tk 2) (cF 2)) (packed 56 (tierLenK tk 3) (cF 3))
    (packed 56 (tierLenK tk 4) (cF 4)) (packed 56 (tierLenK tk 5) (cF 5)) (packed 56 (tierLenK tk 6) (cF 6))
    (packed 56 (tierLenK tk 7) (cF 7)) (fun k b => count 1 Bval (logBin (tierR tk)) k 0 b)
    (fun k hk1 hk7 b hb => (hall_half k hk1 hk7 b hb).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hzeroK
    (fun k hk1 hk7 t ht => by interval_cases k <;> (simp only; rw [lane_packed 56 _ _ (hfitK _ (by decide) (by decide)), if_pos ht]))
  refine ⟨hall_le, hall_half, ?_⟩
  have hmp_p : momentPipe tk 56 P1 P2 P3 P4 P5 P6 P7 =
      (packed 128 (tierNC tk) (fun i => 420 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 1), b * count 1 Bval (logBin (tierR tk)) 1 0 b) +
        140 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 3), b * count 1 Bval (logBin (tierR tk)) 3 0 b) +
        84 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 5), b * count 1 Bval (logBin (tierR tk)) 5 0 b) +
        60 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 7), b * count 1 Bval (logBin (tierR tk)) 7 0 b)),
       packed 128 (tierNC tk) (fun i => 210 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 2) * count 1 Bval (logBin (tierR tk)) 2 0 b) +
        105 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 4) * count 1 Bval (logBin (tierR tk)) 4 0 b) +
        70 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 6) * count 1 Bval (logBin (tierR tk)) 6 0 b)),
       packed 128 (tierNC tk) (fun i => 420 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 1) * count 1 Bval (logBin (tierR tk)) 1 0 b) +
        140 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 3) * count 1 Bval (logBin (tierR tk)) 3 0 b) +
        84 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 5) * count 1 Bval (logBin (tierR tk)) 5 0 b) +
        60 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1), (b + 7) * count 1 Bval (logBin (tierR tk)) 7 0 b)),
       packed 128 (tierNC tk) (fun i => 210 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 2), b * count 1 Bval (logBin (tierR tk)) 2 0 b) +
        105 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 4), b * count 1 Bval (logBin (tierR tk)) 4 0 b) +
        70 * (∑ b ∈ range (tierJ0 tk + tierStride tk * i + 1 - 6), b * count 1 Bval (logBin (tierR tk)) 6 0 b))) := by
    rw [hP1, hP1_L (tierLenK tk 1) hn1_L1, hP2, hP3, hP4, hP5, hP6, hP7]; exact hmp.1
  rw [hres_unf, hmp_p]
  refine ⟨by simp only [loSum, hiSum, hJ], by simp only [loSum, hiSum, hJ],
    by simp only [loSum, hiSum, hJ], by simp only [loSum, hiSum, hJ],
    by simpa only [loSum, hiSum, hJ] using hmp.2⟩
theorem count_one_lt_halfW {tk k b : ℕ} (htk : tk < 4) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hb : b ≤ tierTopBin tk) :
    count 1 Bval (logBin (tierR tk)) k 0 b < 2 ^ (tierW tk - 1) := by
  interval_cases tk
  · exact (prim_result_sound (by decide) primHist524k cPrimRes524k.val cPrimRes524k.eq primCaps_ok_0).2.1 k hk1 hk7 b hb
  · exact (prim_result_sound (by decide) primHist262k cPrimRes262k.val cPrimRes262k.eq primCaps_ok_1).2.1 k hk1 hk7 b hb
  · exact (prim_result_sound (by decide) primHist131k cPrimRes131k.val cPrimRes131k.eq primCaps_ok_2).2.1 k hk1 hk7 b hb
  · exact (prim_result_sound (by decide) primHist65k  cPrimRes65k.val  cPrimRes65k.eq  primCaps_ok_3).2.1 k hk1 hk7 b hb
noncomputable def mkPrincipalData {tk : ℕ} (htk : tk < 4) (P : PrimHist tk)
    (res : PrimResult) (hres : res = computePrimResult tk P.word) (hok : res.capsOK = true) :
    PrincipalData (tierOf tk) where
  pL := res.pL; nL := res.nL; pH := res.pH; nH := res.nH; bpL := 0; bnL := 0; bpH := 0; bnH := 0
  pL_fn := fun i => 420 * loSum 1 Bval (logBin (tierR tk)) 1 0 ((tierOf tk).J i) + 140 * loSum 1 Bval (logBin (tierR tk)) 3 0 ((tierOf tk).J i) +
    84 * loSum 1 Bval (logBin (tierR tk)) 5 0 ((tierOf tk).J i) + 60 * loSum 1 Bval (logBin (tierR tk)) 7 0 ((tierOf tk).J i)
  nL_fn := fun i => 210 * hiSum 1 Bval (logBin (tierR tk)) 2 0 ((tierOf tk).J i) + 105 * hiSum 1 Bval (logBin (tierR tk)) 4 0 ((tierOf tk).J i) +
    70 * hiSum 1 Bval (logBin (tierR tk)) 6 0 ((tierOf tk).J i)
  pH_fn := fun i => 420 * hiSum 1 Bval (logBin (tierR tk)) 1 0 ((tierOf tk).J i) + 140 * hiSum 1 Bval (logBin (tierR tk)) 3 0 ((tierOf tk).J i) +
    84 * hiSum 1 Bval (logBin (tierR tk)) 5 0 ((tierOf tk).J i) + 60 * hiSum 1 Bval (logBin (tierR tk)) 7 0 ((tierOf tk).J i)
  nH_fn := fun i => 210 * loSum 1 Bval (logBin (tierR tk)) 2 0 ((tierOf tk).J i) + 105 * loSum 1 Bval (logBin (tierR tk)) 4 0 ((tierOf tk).J i) +
    70 * loSum 1 Bval (logBin (tierR tk)) 6 0 ((tierOf tk).J i)
  bpL_fn := fun _ => 0; bnL_fn := fun _ => 0; bpH_fn := fun _ => 0; bnH_fn := fun _ => 0
  pL_eq := by have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
              have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
              rw [hnw, hnc]; exact (prim_result_sound htk P res hres hok).2.2.1
  nL_eq := by have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
              have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
              rw [hnw, hnc]; exact (prim_result_sound htk P res hres hok).2.2.2.1
  pH_eq := by have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
              have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
              rw [hnw, hnc]; exact (prim_result_sound htk P res hres hok).2.2.2.2.1
  nH_eq := by have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
              have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
              rw [hnw, hnc]; exact (prim_result_sound htk P res hres hok).2.2.2.2.2.1
  bpL_eq := by simp [packed, word]
  bnL_eq := by simp [packed, word]
  bpH_eq := by simp [packed, word]
  bnH_eq := by simp [packed, word]
  cap := orbitCap tk
  hcap_lt := by have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
                rw [hnw]; interval_cases tk <;> decide
  pL_le := fun i hi => by have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                          exact ((prim_result_sound htk P res hres hok).2.2.2.2.2.2 i (hnc ▸ hi)).1
  nL_le := fun i hi => by have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                          exact ((prim_result_sound htk P res hres hok).2.2.2.2.2.2 i (hnc ▸ hi)).2.1
  pH_le := fun i hi => by have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                          exact ((prim_result_sound htk P res hres hok).2.2.2.2.2.2 i (hnc ▸ hi)).2.2.1
  nH_le := fun i hi => by have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
                          exact ((prim_result_sound htk P res hres hok).2.2.2.2.2.2 i (hnc ▸ hi)).2.2.2
  bpL_le := fun _ _ => Nat.zero_le _; bnL_le := fun _ _ => Nat.zero_le _
  bpH_le := fun _ _ => Nat.zero_le _; bnH_le := fun _ _ => Nat.zero_le _
  specLo := fun i _ => by have hB : (tierOf tk).B = Bval := by interval_cases tk <;> rfl
                          have hbin : (tierOf tk).bin = logBin (tierR tk) := by interval_cases tk <;> rfl
                          rw [hB, hbin]; unfold shortLo420; simp
  specHi := fun i _ => by have hB : (tierOf tk).B = Bval := by interval_cases tk <;> rfl
                          have hbin : (tierOf tk).bin = logBin (tierR tk) := by interval_cases tk <;> rfl
                          rw [hB, hbin]; unfold shortHi420; simp
noncomputable def prim524k : PrincipalData tier524k := mkPrincipalData (by decide) primHist524k cPrimRes524k.val cPrimRes524k.eq primCaps_ok_0
noncomputable def prim262k : PrincipalData tier262k := mkPrincipalData (by decide) primHist262k cPrimRes262k.val cPrimRes262k.eq primCaps_ok_1
noncomputable def prim131k : PrincipalData tier131k := mkPrincipalData (by decide) primHist131k cPrimRes131k.val cPrimRes131k.eq primCaps_ok_2
noncomputable def prim65k  : PrincipalData tier65k  := mkPrincipalData (by decide) primHist65k  cPrimRes65k.val  cPrimRes65k.eq  primCaps_ok_3
noncomputable def primOf : (tk : ℕ) → PrincipalData (tierOf tk)
  | 0 => prim524k | 1 => prim262k | 2 => prim131k | _ + 3 => prim65k
noncomputable def primResValOf : ℕ → PrimResult
  | 0 => cPrimRes524k.val | 1 => cPrimRes262k.val | 2 => cPrimRes131k.val | _ => cPrimRes65k.val
end Task4791Tiers
