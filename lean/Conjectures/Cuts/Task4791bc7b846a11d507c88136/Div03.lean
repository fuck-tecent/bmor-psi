import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root06

namespace Task4791Bundle
open Task4791Tiers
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

private def divRowRowsP (tk f d bw : ℕ) (rowsF : List ℕ) (r : ℕ) : ℕ :=
  let n1 := tierN1 tk
  let csF := copRes f
  if bw = 16 then
    sumMatchingRowsL d r csF rowsF 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (selRowsP d r csF (rowsF.map fun rwF => rwF &&& mEv)) fun evs =>
    loadList (selRowsP d r csF (rowsF.map fun rwF => (rwF >>> bw) &&& mEv)) fun ods =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask
private theorem divRowsRowsEqP (tk f d bw : ℕ) (rowsF : List ℕ) :
    computeDivRowsFast tk f d bw rowsF = (copRes d).map (divRowRowsP tk f d bw rowsF) := by
  unfold computeDivRowsFast divRowRowsP
  by_cases h : bw = 16
  · simp only [h, if_true]
  · simp only [h, if_false, load_eq, loadList_eq, loadPairList_eq, sumSelP]
private def divRowsCacheP {tk f d bw : ℕ} {rowsF : List ℕ} {L : List ℕ} (hL : copRes d = L)
    (cs : CacheVal (L.map (divRowRowsP tk f d bw rowsF))) : CacheVal (computeDivRowsFast tk f d bw rowsF) :=
  ⟨cs.val, by rw [cs.eq, divRowsRowsEqP, hL]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_1 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_2 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_3 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_4 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_5 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_6 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_7 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_8 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_9 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_11_10 : CacheVal (divRowFastP 1 33 11 8 h_1_33.word 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_1_11 : CacheVal ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (divRowFastP 1 33 11 8 h_1_33.word)) :=
  consLP cHr_1_11_1 (consLP cHr_1_11_2 (consLP cHr_1_11_3 (consLP cHr_1_11_4 (consLP cHr_1_11_5 (consLP cHr_1_11_6 (consLP cHr_1_11_7 (consLP cHr_1_11_8 (consLP cHr_1_11_9 (consLP cHr_1_11_10 (nilLP _))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_1_11 : Cache (packRowWordsTreeL (16 * tierN1 1) cHs_1_11.val.length cHs_1_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_1_11 : Cache (computeDivHistFast 1 33 11 8 h_1_33.word) :=
  divHistCacheP (by decide) cHs_1_11 cHp_1_11
noncomputable def h_1_11 : CondHist 1 11 16 := mkDivCond h_1_33 (by decide) (by decide) (by decide) (by decide) cH_1_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_1 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_2 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_4 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_7 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_8 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_11 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_13 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_15_14 : CacheVal (divRowFastP 1 45 15 8 h_1_45.word 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_1_15 : CacheVal ([1, 2, 4, 7, 8, 11, 13, 14].map (divRowFastP 1 45 15 8 h_1_45.word)) :=
  consLP cHr_1_15_1 (consLP cHr_1_15_2 (consLP cHr_1_15_4 (consLP cHr_1_15_7 (consLP cHr_1_15_8 (consLP cHr_1_15_11 (consLP cHr_1_15_13 (consLP cHr_1_15_14 (nilLP _))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_1_15 : Cache (packRowWordsTreeL (16 * tierN1 1) cHs_1_15.val.length cHs_1_15.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_1_15 : Cache (computeDivHistFast 1 45 15 8 h_1_45.word) :=
  divHistCacheP (by decide) cHs_1_15 cHp_1_15
noncomputable def h_1_15 : CondHist 1 15 16 := mkDivCond h_1_45 (by decide) (by decide) (by decide) (by decide) cH_1_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_5_1 : CacheVal (divRowFastP 1 15 5 16 h_1_15.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_5_2 : CacheVal (divRowFastP 1 15 5 16 h_1_15.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_5_3 : CacheVal (divRowFastP 1 15 5 16 h_1_15.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_5_4 : CacheVal (divRowFastP 1 15 5 16 h_1_15.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_1_5 : CacheVal ([1, 2, 3, 4].map (divRowFastP 1 15 5 16 h_1_15.word)) :=
  consLP cHr_1_5_1 (consLP cHr_1_5_2 (consLP cHr_1_5_3 (consLP cHr_1_5_4 (nilLP _))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_1_5 : Cache (packRowWordsTreeL (16 * tierN1 1) cHs_1_5.val.length cHs_1_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_1_5 : Cache (computeDivHistFast 1 15 5 16 h_1_15.word) :=
  divHistCacheP (by decide) cHs_1_5 cHp_1_5
noncomputable def h_1_5 : CondHist 1 5 16 := mkDivCond h_1_15 (by decide) (by decide) (by decide) (by decide) cH_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_1 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_2 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_3 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_4 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_6 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_7 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_8 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_9 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_11 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_12 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_13 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_14 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_16 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_17 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_18 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 18) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_19 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_21 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 21) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_22 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 22) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_23 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 23) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_1_25_24 : CacheVal (divRowRowsP 1 75 25 8 h_1_75.rows 24) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_1_25 : CacheVal ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24].map (divRowRowsP 1 75 25 8 h_1_75.rows)) :=
  consLP cHr_1_25_1 (consLP cHr_1_25_2 (consLP cHr_1_25_3 (consLP cHr_1_25_4 (consLP cHr_1_25_6 (consLP cHr_1_25_7 (consLP cHr_1_25_8 (consLP cHr_1_25_9 (consLP cHr_1_25_11 (consLP cHr_1_25_12 (consLP cHr_1_25_13 (consLP cHr_1_25_14 (consLP cHr_1_25_16 (consLP cHr_1_25_17 (consLP cHr_1_25_18 (consLP cHr_1_25_19 (consLP cHr_1_25_21 (consLP cHr_1_25_22 (consLP cHr_1_25_23 (consLP cHr_1_25_24 (nilLP _))))))))))))))))))))
noncomputable def cH_1_25 : CacheVal (computeDivRowsFast 1 75 25 8 h_1_75.rows) :=
  divRowsCacheP (by decide) cHs_1_25
noncomputable def h_1_25 : CondHistRows 1 25 16 := mkDivCondRows h_1_75 (by decide) (by decide) (by decide) (by decide) cH_1_25
end Task4791Bundle
