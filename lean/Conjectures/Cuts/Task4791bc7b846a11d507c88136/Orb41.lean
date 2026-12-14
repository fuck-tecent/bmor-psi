import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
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
noncomputable def cA1c_3_17_0_0 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_1 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_2 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_3 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_4 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_5 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_6 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_17_0_7 : CacheVal (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_17_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 17 16 (orbitRowsP 3 17 16 h_3_17.word) specL16 (indFn ind_17_0))) :=
  consLP cA1c_3_17_0_0 (consLP cA1c_3_17_0_1 (consLP cA1c_3_17_0_2 (consLP cA1c_3_17_0_3 (consLP cA1c_3_17_0_4 (consLP cA1c_3_17_0_5 (consLP cA1c_3_17_0_6 (consLP cA1c_3_17_0_7 (nilLP _))))))))
noncomputable def cA1_3_17_0 : CacheVal (buildOrbitInputSM 3 17 16 h_3_17.word specL16 (indFn ind_17_0)) :=
  a1CacheW (by decide) cA1s_3_17_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_17_0 : CacheVal (towerA2SM specL16 3 cA1_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_17_0 : CacheVal (towerA3SM specL16 3 cA1_3_17_0.val cA2_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_17_0 : CacheVal (towerA4 specL16 3 cA2_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_17_0 : CacheVal (towerA5 specL16 3 cA2_3_17_0.val cA3_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_17_0 : CacheVal (towerA6 specL16 3 cA3_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_17_0 : CacheVal (towerA7 specL16 3 cA3_3_17_0.val cA4_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_17_0 : Tower7SM := ⟨cA1_3_17_0.val, cA2_3_17_0.val, cA3_3_17_0.val, cA4_3_17_0.val, cA5_3_17_0.val, cA6_3_17_0.val, cA7_3_17_0.val⟩
def th_3_17_0 : List ℕ := [238518190, 226808928, 238153928, 265743025, 287319075, 259835697, 206859935, 275410004]
def blk_3_17_0_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_17_0_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_17_0_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_17_0_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_17_0 : List (List ℕ × List (List ℤ)) := [blk_3_17_0_0, blk_3_17_0_1, blk_3_17_0_2, blk_3_17_0_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_0.1 blk_3_17_0_0.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_0.1 blk_3_17_0_0.2 th_3_17_0 = true) := ⟨p_3_17_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_1.1 blk_3_17_0_1.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_1.1 blk_3_17_0_1.2 th_3_17_0 = true) := ⟨p_3_17_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_2.1 blk_3_17_0_2.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_2.1 blk_3_17_0_2.2 th_3_17_0 = true) := ⟨p_3_17_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_3.1 blk_3_17_0_3.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_3.1 blk_3_17_0_3.2 th_3_17_0 = true) := ⟨p_3_17_0_3⟩
noncomputable def envOrb_3_17_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_17 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_17_0) (by decide +kernel)
    cA1_3_17_0 cA2_3_17_0 cA3_3_17_0 cA4_3_17_0 cA5_3_17_0 cA6_3_17_0 cA7_3_17_0
    rowsL16 th_3_17_0 blks_3_17_0 rfl (by decide +kernel) tw_3_17_0 rfl (by
      intro blk hblk
      simp only [blks_3_17_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_17_0_0
      · exact p_3_17_0_1
      · exact p_3_17_0_2
      · exact p_3_17_0_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_17_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_17 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_17_2) (by decide +kernel)
    rowsL4 [94274626, 87778137, 73086183, 98134508, 107851121, 76851966, 75131028, 80438420] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_1_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_1_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_1_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_1_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_1))) :=
  consLP cA1c_3_85_1_0 (consLP cA1c_3_85_1_1 (consLP cA1c_3_85_1_2 (consLP cA1c_3_85_1_3 (nilLP _))))
noncomputable def cA1_3_85_1 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL8 (indFn ind_85_1)) :=
  a1CacheW (by decide) cA1s_3_85_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_1 : CacheVal (towerA2SM specL8 3 cA1_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_1 : CacheVal (towerA3SM specL8 3 cA1_3_85_1.val cA2_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_1 : CacheVal (towerA4 specL8 3 cA2_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_1 : CacheVal (towerA5 specL8 3 cA2_3_85_1.val cA3_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_1 : CacheVal (towerA6 specL8 3 cA3_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_1 : CacheVal (towerA7 specL8 3 cA3_3_85_1.val cA4_3_85_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_1 : Tower7SM := ⟨cA1_3_85_1.val, cA2_3_85_1.val, cA3_3_85_1.val, cA4_3_85_1.val, cA5_3_85_1.val, cA6_3_85_1.val, cA7_3_85_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_1_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_1 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_1_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_1 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_1_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_1 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_1_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_1 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_85_1 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_85_1)) :=
  consLP cQm_3_85_1_0 (consLP cQm_3_85_1_1 (consLP cQm_3_85_1_2 (consLP cQm_3_85_1_3 (nilLP _))))
def rc_3_85_1_0 : List (List ℤ) := [rowsL8.getD 0 [], rowsL8.getD 1 [], rowsL8.getD 2 [], rowsL8.getD 3 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_85_1_0 : chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_1.val rc_3_85_1_0 [155935038, 157037619, 167979890, 187227797, 177260791, 188859229, 203739039, 163384114] = true := by decide +kernel
private def _sq_3_85_1_0 : PLift (chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_1.val rc_3_85_1_0 [155935038, 157037619, 167979890, 187227797, 177260791, 188859229, 203739039, 163384114] = true) := ⟨pq_3_85_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_1) (by decide +kernel)
    cA1_3_85_1 cA2_3_85_1 cA3_3_85_1 cA4_3_85_1 cA5_3_85_1 cA6_3_85_1 cA7_3_85_1
    rowsL8 [155935038, 157037619, 167979890, 187227797, 177260791, 188859229, 203739039, 163384114] tw_3_85_1 rfl (chkRowsP_sound (by decide) cQms_3_85_1 (by decide) (by decide +kernel)
      pq_3_85_1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_4 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_5 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_6 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_7_7 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_7 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_7))) :=
  consLP cA1c_3_85_7_0 (consLP cA1c_3_85_7_1 (consLP cA1c_3_85_7_2 (consLP cA1c_3_85_7_3 (consLP cA1c_3_85_7_4 (consLP cA1c_3_85_7_5 (consLP cA1c_3_85_7_6 (consLP cA1c_3_85_7_7 (nilLP _))))))))
noncomputable def cA1_3_85_7 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_7)) :=
  a1CacheW (by decide) cA1s_3_85_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_7 : CacheVal (towerA2SM specL16 3 cA1_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_7 : CacheVal (towerA3SM specL16 3 cA1_3_85_7.val cA2_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_7 : CacheVal (towerA4 specL16 3 cA2_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_7 : CacheVal (towerA5 specL16 3 cA2_3_85_7.val cA3_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_7 : CacheVal (towerA6 specL16 3 cA3_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_7 : CacheVal (towerA7 specL16 3 cA3_3_85_7.val cA4_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_7 : Tower7SM := ⟨cA1_3_85_7.val, cA2_3_85_7.val, cA3_3_85_7.val, cA4_3_85_7.val, cA5_3_85_7.val, cA6_3_85_7.val, cA7_3_85_7.val⟩
def th_3_85_7 : List ℕ := [407228770, 369767805, 395147040, 379827877, 379165780, 412620343, 330346014, 354371073]
def blk_3_85_7_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_7_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_7_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_7_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_7 : List (List ℕ × List (List ℤ)) := [blk_3_85_7_0, blk_3_85_7_1, blk_3_85_7_2, blk_3_85_7_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_0.1 blk_3_85_7_0.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_0.1 blk_3_85_7_0.2 th_3_85_7 = true) := ⟨p_3_85_7_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_1.1 blk_3_85_7_1.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_1.1 blk_3_85_7_1.2 th_3_85_7 = true) := ⟨p_3_85_7_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_2.1 blk_3_85_7_2.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_2.1 blk_3_85_7_2.2 th_3_85_7 = true) := ⟨p_3_85_7_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_3.1 blk_3_85_7_3.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_3.1 blk_3_85_7_3.2 th_3_85_7 = true) := ⟨p_3_85_7_3⟩
noncomputable def envOrb_3_85_7 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_7) (by decide +kernel)
    cA1_3_85_7 cA2_3_85_7 cA3_3_85_7 cA4_3_85_7 cA5_3_85_7 cA6_3_85_7 cA7_3_85_7
    rowsL16 th_3_85_7 blks_3_85_7 rfl (by decide +kernel) tw_3_85_7 rfl (by
      intro blk hblk
      simp only [blks_3_85_7, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_7_0
      · exact p_3_85_7_1
      · exact p_3_85_7_2
      · exact p_3_85_7_3)
end Task4791Bundle
