import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
-- Split helpers (grass2333) for the open opt_v3 bundle by Minervaowl7 (MIT license): heavy caches
-- are assembled from per-row and per-coordinate caches, so each declaration needs less memory.
private def consLP {β : Type} {F : ℕ → β} {a : ℕ} {xs : List ℕ} (c : CacheVal (F a))
    (rest : CacheVal (xs.map F)) : CacheVal ((a :: xs).map F) :=
  ⟨c.val :: rest.val, by rw [c.eq, rest.eq, List.map_cons]⟩
private def nilLP {β : Type} (F : ℕ → β) : CacheVal (([] : List ℕ).map F) := ⟨[], rfl⟩

private def orbitRowsP (tk f bw w : ℕ) : List ℕ :=
  (List.range (copRes f).length).map fun j =>
    (w >>> (bw * tierN1 tk * j)) &&& ((1 <<< (bw * tierN1 tk)) - 1)
private def orbitCoordP (tk f bw : ℕ) (rows : List ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ)
    (r : ℕ) : Bool × ℕ :=
  let n1 := tierN1 tk; let w := tierW tk
  let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
  let cops := copRes f
  let cols := cops.map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  let biasC := 1 <<< 15
  load ((1 <<< (w * n1)) - 1) fun fullMask =>
  load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
  load (Low43.CommonBands.repeatBits w2 nHalf biasC) fun bHalf =>
  load (Low43.CommonBands.repeatBits w n1 biasC) fun biasW =>
  loadPairList (mkSpreadMasksL 17 w2 (2 * w)) fun sm =>
    loadPair (accumPosNegL r ((rows.map fun rw => rw &&& mEv).zip cols) 0 0) fun accE =>
    loadPair (accumPosNegL r ((rows.map fun rw => (rw >>> bw) &&& mEv).zip cols) 0 0) fun accO =>
    load (bHalf + accE.1 - accE.2) fun uE =>
    load (bHalf + accO.1 - accO.2) fun uO =>
    load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uE) fun sE =>
    load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uO) fun sO =>
    load ((sE + (sO <<< w)) &&& fullMask) fun sFull =>
      if biasW ≤ sFull then (false, sFull - biasW) else (true, biasW - sFull)
private theorem a1CoordsP (tk f bw w : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    buildOrbitInputSM tk f bw w S ind = (List.range S.d).map (orbitCoordP tk f bw (orbitRowsP tk f bw w) S ind) := by
  unfold buildOrbitInputSM orbitCoordP orbitRowsP
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map, Function.comp_def]
private theorem a1RowsCoordsP (tk f bw : ℕ) (rows : List ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    buildOrbitInputRowsSM tk f bw rows S ind = (List.range S.d).map (orbitCoordP tk f bw rows S ind) := by
  unfold buildOrbitInputRowsSM orbitCoordP
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map, Function.comp_def]
private def a1CacheP {tk f bw w : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ} {L : List ℕ}
    (cR : CacheVal (orbitRowsP tk f bw w)) (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw cR.val S ind))) : CacheVal (buildOrbitInputSM tk f bw w S ind) :=
  ⟨cs.val, by rw [cs.eq, a1CoordsP, cR.eq, hL]⟩
private def a1CacheW {tk f bw w : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ} {L : List ℕ}
    (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw (orbitRowsP tk f bw w) S ind))) : CacheVal (buildOrbitInputSM tk f bw w S ind) :=
  ⟨cs.val, by rw [cs.eq, a1CoordsP, hL]⟩
private def a1RowsCacheP {tk f bw : ℕ} {rows : List ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    {L : List ℕ} (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw rows S ind))) : CacheVal (buildOrbitInputRowsSM tk f bw rows S ind) :=
  ⟨cs.val, by rw [cs.eq, a1RowsCoordsP, hL]⟩

private def chkRowsP (tk d : ℕ) (wbs : List (List ℕ)) (qs : List QuadMod) (rows : List (List ℤ))
    (th : List ℕ) : Bool :=
  loadList ((List.range (tierModS tk)).map fun j =>
    stitchBandsF (tierModW tk) (subLensMod tk j) (wbs.getD j []) th) fun thrWs =>
  withModCtx tk fun ctx =>
    rows.all fun row =>
      decide (row.length = d) &&
      orbitRowModOKF (tierModW tk) (tierModS tk) (orbitCap tk) (Task4791Bridge.listMax th) ctx.os thrWs qs ctx.bias row
private theorem chkRowsP_app {tk d : ℕ} {wbs : List (List ℕ)} {qs : List QuadMod} {th : List ℕ}
    {a b : List (List ℤ)} (ha : chkRowsP tk d wbs qs a th = true) (hb : chkRowsP tk d wbs qs b th = true) :
    chkRowsP tk d wbs qs (a ++ b) th = true := by
  unfold chkRowsP at ha hb ⊢
  simp only [loadList_eq, withModCtx_eq, List.all_append, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩
private theorem chkRowsP_sound {tk : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {wbs : List (List ℕ)} {tw : Tower7SM}
    {rows rows' : List (List ℤ)} {th : List ℕ} {L : List ℕ} (hL : List.range S.d = L)
    (cq : CacheVal (L.map (quadAtModWith tk (mkModCtx tk) tw)))
    (hth : th.length = (tierLens tk).length) (hp : rows' = rows)
    (h : chkRowsP tk S.d wbs cq.val rows' th = true) :
    checkOrbitEnvUniformFromTwMod tk S wbs tw rows th = true := by
  subst hp
  have hq : cq.val = (List.range S.d).map (quadAtModWith tk (mkModCtx tk) tw) := by rw [cq.eq, hL]
  unfold chkRowsP at h
  rw [hq] at h
  unfold checkOrbitEnvUniformFromTwMod
  simp only [loadList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hth, h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_0 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_1 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_2 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_3 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_4 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_19_1_5 : CacheVal (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_19_1 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 2 19 16 (orbitRowsP 2 19 16 h_2_19.word) specL9 (indFn ind_19_1))) :=
  consLP cA1c_2_19_1_0 (consLP cA1c_2_19_1_1 (consLP cA1c_2_19_1_2 (consLP cA1c_2_19_1_3 (consLP cA1c_2_19_1_4 (consLP cA1c_2_19_1_5 (nilLP _))))))
noncomputable def cA1_2_19_1 : CacheVal (buildOrbitInputSM 2 19 16 h_2_19.word specL9 (indFn ind_19_1)) :=
  a1CacheW (by decide) cA1s_2_19_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_19_1 : CacheVal (towerA2SM specL9 2 cA1_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_19_1 : CacheVal (towerA3SM specL9 2 cA1_2_19_1.val cA2_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_19_1 : CacheVal (towerA4 specL9 2 cA2_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_19_1 : CacheVal (towerA5 specL9 2 cA2_2_19_1.val cA3_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_19_1 : CacheVal (towerA6 specL9 2 cA3_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_19_1 : CacheVal (towerA7 specL9 2 cA3_2_19_1.val cA4_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_19_1 : Tower7SM := ⟨cA1_2_19_1.val, cA2_2_19_1.val, cA3_2_19_1.val, cA4_2_19_1.val, cA5_2_19_1.val, cA6_2_19_1.val, cA7_2_19_1.val⟩
def th_2_19_1 : List ℕ := [355684474, 330865651, 347800135, 344192685, 358990079, 374916797, 346379957, 307719482]
def blk_2_19_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_2_19_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_2_19_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_2_19_1 : List (List ℕ × List (List ℤ)) := [blk_2_19_1_0, blk_2_19_1_1, blk_2_19_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_0.1 blk_2_19_1_0.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_0.1 blk_2_19_1_0.2 th_2_19_1 = true) := ⟨p_2_19_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_1.1 blk_2_19_1_1.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_1.1 blk_2_19_1_1.2 th_2_19_1 = true) := ⟨p_2_19_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_2.1 blk_2_19_1_2.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_2.1 blk_2_19_1_2.2 th_2_19_1 = true) := ⟨p_2_19_1_2⟩
noncomputable def envOrb_2_19_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_19 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_19_1) (by decide +kernel)
    cA1_2_19_1 cA2_2_19_1 cA3_2_19_1 cA4_2_19_1 cA5_2_19_1 cA6_2_19_1 cA7_2_19_1
    rowsL9 th_2_19_1 blks_2_19_1 rfl (by decide +kernel) tw_2_19_1 rfl (by
      intro blk hblk
      simp only [blks_2_19_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_19_1_0
      · exact p_2_19_1_1
      · exact p_2_19_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_1_0 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL12 (indFn ind_35_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_1_1 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL12 (indFn ind_35_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_1_2 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL12 (indFn ind_35_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_1_3 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL12 (indFn ind_35_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_35_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL12 (indFn ind_35_1))) :=
  consLP cA1c_2_35_1_0 (consLP cA1c_2_35_1_1 (consLP cA1c_2_35_1_2 (consLP cA1c_2_35_1_3 (nilLP _))))
noncomputable def cA1_2_35_1 : CacheVal (buildOrbitInputSM 2 35 16 h_2_35.word specL12 (indFn ind_35_1)) :=
  a1CacheW (by decide) cA1s_2_35_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_35_1 : CacheVal (towerA2SM specL12 2 cA1_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_35_1 : CacheVal (towerA3SM specL12 2 cA1_2_35_1.val cA2_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_35_1 : CacheVal (towerA4 specL12 2 cA2_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_35_1 : CacheVal (towerA5 specL12 2 cA2_2_35_1.val cA3_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_35_1 : CacheVal (towerA6 specL12 2 cA3_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_35_1 : CacheVal (towerA7 specL12 2 cA3_2_35_1.val cA4_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_35_1 : Tower7SM := ⟨cA1_2_35_1.val, cA2_2_35_1.val, cA3_2_35_1.val, cA4_2_35_1.val, cA5_2_35_1.val, cA6_2_35_1.val, cA7_2_35_1.val⟩
def th_2_35_1 : List ℕ := [293933942, 296544840, 431019722, 335375263, 315147632, 398820657, 338248223, 381883548]
def blk_2_35_1_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_35_1_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_35_1 : List (List ℕ × List (List ℤ)) := [blk_2_35_1_0, blk_2_35_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_0.1 blk_2_35_1_0.2 th_2_35_1 = true := by decide +kernel
private def _sync_2_35_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_0.1 blk_2_35_1_0.2 th_2_35_1 = true) := ⟨p_2_35_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_1.1 blk_2_35_1_1.2 th_2_35_1 = true := by decide +kernel
private def _sync_2_35_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_1.1 blk_2_35_1_1.2 th_2_35_1 = true) := ⟨p_2_35_1_1⟩
noncomputable def envOrb_2_35_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_35 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_35_1) (by decide +kernel)
    cA1_2_35_1 cA2_2_35_1 cA3_2_35_1 cA4_2_35_1 cA5_2_35_1 cA6_2_35_1 cA7_2_35_1
    rowsL12 th_2_35_1 blks_2_35_1 rfl (by decide +kernel) tw_2_35_1 rfl (by
      intro blk hblk
      simp only [blks_2_35_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_35_1_0
      · exact p_2_35_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_5) (by decide +kernel)
    rowsL6 [137706655, 132328414, 112309977, 129824526, 99105052, 155648428, 168501464, 164870719] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_12_0 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_12) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_12_1 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_12) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_12_2 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_12) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_12_3 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_12) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_91_12 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_12))) :=
  consLP cA1c_3_91_12_0 (consLP cA1c_3_91_12_1 (consLP cA1c_3_91_12_2 (consLP cA1c_3_91_12_3 (nilLP _))))
noncomputable def cA1_3_91_12 : CacheVal (buildOrbitInputSM 3 91 8 h_3_91.word specL12 (indFn ind_91_12)) :=
  a1CacheW (by decide) cA1s_3_91_12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_91_12 : CacheVal (towerA2SM specL12 3 cA1_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_91_12 : CacheVal (towerA3SM specL12 3 cA1_3_91_12.val cA2_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_91_12 : CacheVal (towerA4 specL12 3 cA2_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_91_12 : CacheVal (towerA5 specL12 3 cA2_3_91_12.val cA3_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_91_12 : CacheVal (towerA6 specL12 3 cA3_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_91_12 : CacheVal (towerA7 specL12 3 cA3_3_91_12.val cA4_3_91_12.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_91_12 : Tower7SM := ⟨cA1_3_91_12.val, cA2_3_91_12.val, cA3_3_91_12.val, cA4_3_91_12.val, cA5_3_91_12.val, cA6_3_91_12.val, cA7_3_91_12.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_12_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_12 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_12_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_12 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_12_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_12 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_12_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_12 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_91_12 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_91_12)) :=
  consLP cQm_3_91_12_0 (consLP cQm_3_91_12_1 (consLP cQm_3_91_12_2 (consLP cQm_3_91_12_3 (nilLP _))))
def rc_3_91_12_0 : List (List ℤ) := [rowsL12.getD 0 [], rowsL12.getD 1 [], rowsL12.getD 2 [], rowsL12.getD 3 [], rowsL12.getD 4 [], rowsL12.getD 5 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_91_12_0 : chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_12.val rc_3_91_12_0 [190557291, 200290564, 190278821, 182758224, 169100956, 168661732, 211208140, 188569837] = true := by decide +kernel
private def _sq_3_91_12_0 : PLift (chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_12.val rc_3_91_12_0 [190557291, 200290564, 190278821, 182758224, 169100956, 168661732, 211208140, 188569837] = true) := ⟨pq_3_91_12_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_12 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_12) (by decide +kernel)
    cA1_3_91_12 cA2_3_91_12 cA3_3_91_12 cA4_3_91_12 cA5_3_91_12 cA6_3_91_12 cA7_3_91_12
    rowsL12 [190557291, 200290564, 190278821, 182758224, 169100956, 168661732, 211208140, 188569837] tw_3_91_12 rfl (chkRowsP_sound (by decide) cQms_3_91_12 (by decide) (by decide +kernel)
      pq_3_91_12_0)
end Task4791Bundle
