import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_3_1 : CacheVal (divRowFastP 0 9 3 8 hist524_9.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_3_2 : CacheVal (divRowFastP 0 9 3 8 hist524_9.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_0_3 : CacheVal ([1, 2].map (divRowFastP 0 9 3 8 hist524_9.word)) :=
  consLP cHr_0_3_1 (consLP cHr_0_3_2 (nilLP _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_0_3 : Cache (packRowWordsTreeL (16 * tierN1 0) cHs_0_3.val.length cHs_0_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_0_3 : Cache (computeDivHistFast 0 9 3 8 hist524_9.word) :=
  divHistCacheP (by decide) cHs_0_3 cHp_0_3
noncomputable def h_0_3 : CondHist 0 3 16 := mkDivCond hist524_9 (by decide) (by decide) (by decide) (by decide) cH_0_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_5_1 : CacheVal (divRowFastP 0 15 5 8 h_0_15.word 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_5_2 : CacheVal (divRowFastP 0 15 5 8 h_0_15.word 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_5_3 : CacheVal (divRowFastP 0 15 5 8 h_0_15.word 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHr_0_5_4 : CacheVal (divRowFastP 0 15 5 8 h_0_15.word 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cHs_0_5 : CacheVal ([1, 2, 3, 4].map (divRowFastP 0 15 5 8 h_0_15.word)) :=
  consLP cHr_0_5_1 (consLP cHr_0_5_2 (consLP cHr_0_5_3 (consLP cHr_0_5_4 (nilLP _))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHp_0_5 : Cache (packRowWordsTreeL (16 * tierN1 0) cHs_0_5.val.length cHs_0_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cH_0_5 : Cache (computeDivHistFast 0 15 5 8 h_0_15.word) :=
  divHistCacheP (by decide) cHs_0_5 cHp_0_5
noncomputable def h_0_5 : CondHist 0 5 16 := mkDivCond h_0_15 (by decide) (by decide) (by decide) (by decide) cH_0_5
end Task4791Bundle
