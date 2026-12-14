import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDBands123
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
-- merged from Root13 (layout only)
private theorem hRoot_2_105 : RootOK 2 105 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_0 : CacheVal (projR1RawSub 2 105 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_1 : CacheVal (projR1RawSub 2 105 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_2 : CacheVal (projR1RawSub 2 105 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_3 : CacheVal (projR1RawSub 2 105 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_105_R1_0.val cH_2_105_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_105_R1_2.val cH_2_105_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_0 : CacheVal (projR2RawSub 2 105 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_1 : CacheVal (projR2RawSub 2 105 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_2 : CacheVal (projR2RawSub 2 105 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_3 : CacheVal (projR2RawSub 2 105 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_4 : CacheVal (projR2RawSub 2 105 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_5 : CacheVal (projR2RawSub 2 105 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_6 : CacheVal (projR2RawSub 2 105 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_7 : CacheVal (projR2RawSub 2 105 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_exp : CacheVal (expandRowsL (bandSBit 2 105 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_0.val cH_2_105_0_1.val) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_2.val cH_2_105_0_3.val)) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_4.val cH_2_105_0_5.val) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_6.val cH_2_105_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_0 : CacheVal (projR2RawSub 2 105 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_1 : CacheVal (projR2RawSub 2 105 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_exp : CacheVal (expandRowsL (bandSBit 2 105 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 1 * (1 <<< (14 - 2)) * 13) cH_2_105_1_0.val cH_2_105_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_0 : CacheVal (projR2RawSub 2 105 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_1 : CacheVal (projR2RawSub 2 105 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_exp : CacheVal (expandRowsL (bandSBit 2 105 2) (19 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 2 * (1 <<< (14 - 2)) * 10) cH_2_105_2_0.val cH_2_105_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_0 : CacheVal (projR2RawSub 2 105 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_1 : CacheVal (projR2RawSub 2 105 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_exp : CacheVal (expandRowsL (bandSBit 2 105 3) (16 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 3 * (1 <<< (14 - 2)) * 8) cH_2_105_3_0.val cH_2_105_3_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_4_0 : CacheVal (projR2RawSub 2 105 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_4_1 : CacheVal (projR2RawSub 2 105 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_5_0 : CacheVal (projR2RawSub 2 105 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_6_0 : CacheVal (projR2RawSub 2 105 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_105_R1_exp.val cH_2_105_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_105_1_exp.val cH_2_105_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) cH_2_105_3_exp.val (catRowsL (bandSBit 2 105 4 * (1 <<< (14 - 2)) * 7) cH_2_105_4_0.val cH_2_105_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_105_5_0.val cH_2_105_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_105 : CondHist 2 105 8 := mkRootCondC hRoot_2_105 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_105 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_3))) cH_2_105_R1_exp) (expR2 320 126 hRoot_2_105 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_105 cH_2_105_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_105 cH_2_105_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_105 cH_2_105_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_105 cH_2_105_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_105 cH_2_105_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_105 cH_2_105_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_105 cH_2_105_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_105 cH_2_105_0_7)))) cH_2_105_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_105 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_105 cH_2_105_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_105 cH_2_105_1_1)) cH_2_105_1_exp) (expR2 472 19 hRoot_2_105 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_105 cH_2_105_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_105 cH_2_105_2_1)) cH_2_105_2_exp))) (catOK 50 (catOK 30 (expR2 491 16 hRoot_2_105 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_105 cH_2_105_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_105 cH_2_105_3_1)) cH_2_105_3_exp) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_105 cH_2_105_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_105 cH_2_105_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_105 cH_2_105_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_105 cH_2_105_6_0))))) cH_2_105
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
noncomputable def cHr_2_35_1 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_2 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_3 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_4 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_6 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_8 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_9 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_11 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_12 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_13 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_16 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_17 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_18 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_19 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_22 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 22) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_23 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 23) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_24 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 24) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_26 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_27 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 27) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_29 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 29) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_31 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 31) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_32 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 32) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_33 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 33) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_35_34 : CacheVal (divRowFastP 2 105 35 8 h_2_105.word 34) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_35 : CacheVal ([1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34].map (divRowFastP 2 105 35 8 h_2_105.word)) :=
  consLP cHr_2_35_1 (consLP cHr_2_35_2 (consLP cHr_2_35_3 (consLP cHr_2_35_4 (consLP cHr_2_35_6 (consLP cHr_2_35_8 (consLP cHr_2_35_9 (consLP cHr_2_35_11 (consLP cHr_2_35_12 (consLP cHr_2_35_13 (consLP cHr_2_35_16 (consLP cHr_2_35_17 (consLP cHr_2_35_18 (consLP cHr_2_35_19 (consLP cHr_2_35_22 (consLP cHr_2_35_23 (consLP cHr_2_35_24 (consLP cHr_2_35_26 (consLP cHr_2_35_27 (consLP cHr_2_35_29 (consLP cHr_2_35_31 (consLP cHr_2_35_32 (consLP cHr_2_35_33 (consLP cHr_2_35_34 (nilLP _))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_35 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_35.val.length cHs_2_35.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_35 : Cache (computeDivHistFast 2 105 35 8 h_2_105.word) :=
  divHistCacheP (by decide) cHs_2_35 cHp_2_35
noncomputable def h_2_35 : CondHist 2 35 16 := mkDivCond h_2_105 (by decide) (by decide) (by decide) (by decide) cH_2_35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_1 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_2 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_4 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_7 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_8 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_11 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_13 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_15_14 : CacheVal (divRowFastP 2 105 15 8 h_2_105.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_15 : CacheVal ([1, 2, 4, 7, 8, 11, 13, 14].map (divRowFastP 2 105 15 8 h_2_105.word)) :=
  consLP cHr_2_15_1 (consLP cHr_2_15_2 (consLP cHr_2_15_4 (consLP cHr_2_15_7 (consLP cHr_2_15_8 (consLP cHr_2_15_11 (consLP cHr_2_15_13 (consLP cHr_2_15_14 (nilLP _))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_15 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_15.val.length cHs_2_15.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_15 : Cache (computeDivHistFast 2 105 15 8 h_2_105.word) :=
  divHistCacheP (by decide) cHs_2_15 cHp_2_15
noncomputable def h_2_15 : CondHist 2 15 16 := mkDivCond h_2_105 (by decide) (by decide) (by decide) (by decide) cH_2_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_5_1 : CacheVal (divRowFastP 2 15 5 16 h_2_15.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_5_2 : CacheVal (divRowFastP 2 15 5 16 h_2_15.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_5_3 : CacheVal (divRowFastP 2 15 5 16 h_2_15.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_2_5_4 : CacheVal (divRowFastP 2 15 5 16 h_2_15.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_2_5 : CacheVal ([1, 2, 3, 4].map (divRowFastP 2 15 5 16 h_2_15.word)) :=
  consLP cHr_2_5_1 (consLP cHr_2_5_2 (consLP cHr_2_5_3 (consLP cHr_2_5_4 (nilLP _))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_2_5 : Cache (packRowWordsTreeL (16 * tierN1 2) cHs_2_5.val.length cHs_2_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_2_5 : Cache (computeDivHistFast 2 15 5 16 h_2_15.word) :=
  divHistCacheP (by decide) cHs_2_5 cHp_2_5
noncomputable def h_2_5 : CondHist 2 5 16 := mkDivCond h_2_15 (by decide) (by decide) (by decide) (by decide) cH_2_5
end Task4791Bundle
