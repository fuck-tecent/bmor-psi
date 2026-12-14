import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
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
noncomputable def cA1c_1_7_0_0 : CacheVal (orbitCoordP 1 7 16 (orbitRowsP 1 7 16 h_1_7.word) specL6 (indFn ind_7_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_7_0_1 : CacheVal (orbitCoordP 1 7 16 (orbitRowsP 1 7 16 h_1_7.word) specL6 (indFn ind_7_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_7_0 : CacheVal ([0, 1].map (orbitCoordP 1 7 16 (orbitRowsP 1 7 16 h_1_7.word) specL6 (indFn ind_7_0))) :=
  consLP cA1c_1_7_0_0 (consLP cA1c_1_7_0_1 (nilLP _))
noncomputable def cA1_1_7_0 : CacheVal (buildOrbitInputSM 1 7 16 h_1_7.word specL6 (indFn ind_7_0)) :=
  a1CacheW (by decide) cA1s_1_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_7_0 : CacheVal (towerA2SM specL6 1 cA1_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_7_0 : CacheVal (towerA3SM specL6 1 cA1_1_7_0.val cA2_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_7_0 : CacheVal (towerA4 specL6 1 cA2_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_7_0 : CacheVal (towerA5 specL6 1 cA2_1_7_0.val cA3_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_7_0 : CacheVal (towerA6 specL6 1 cA3_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_7_0 : CacheVal (towerA7 specL6 1 cA3_1_7_0.val cA4_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_7_0 : CacheVal (buildTower7SM specL6 1 cA1_1_7_0.val) := mkTower7SMC cA1_1_7_0 cA2_1_7_0 cA3_1_7_0 cA4_1_7_0 cA5_1_7_0 cA6_1_7_0 cA7_1_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_7_0 : CacheVal (quadAtSM 1 cTw_1_7_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_7_0 : CacheVal (quadAtSM 1 cTw_1_7_0.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_7_0 : CacheVal (computeOrbitQuads 1 7 16 h_1_7.word specL6 (indFn ind_7_0)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_1_7_0 cTw_1_7_0
    [cR0_1_7_0.val, cR1_1_7_0.val] (by
      change _ = [quadAtSM 1 cTw_1_7_0.val 0, quadAtSM 1 cTw_1_7_0.val 1]
      rw [cR0_1_7_0.eq, cR1_1_7_0.eq])
noncomputable def dirOrb_1_7_0 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel) cQ_1_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_17_1_0 : CacheVal (orbitCoordP 2 17 16 (orbitRowsP 2 17 16 h_2_17.word) specL8 (indFn ind_17_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_17_1_1 : CacheVal (orbitCoordP 2 17 16 (orbitRowsP 2 17 16 h_2_17.word) specL8 (indFn ind_17_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_17_1_2 : CacheVal (orbitCoordP 2 17 16 (orbitRowsP 2 17 16 h_2_17.word) specL8 (indFn ind_17_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_17_1_3 : CacheVal (orbitCoordP 2 17 16 (orbitRowsP 2 17 16 h_2_17.word) specL8 (indFn ind_17_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_17_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 17 16 (orbitRowsP 2 17 16 h_2_17.word) specL8 (indFn ind_17_1))) :=
  consLP cA1c_2_17_1_0 (consLP cA1c_2_17_1_1 (consLP cA1c_2_17_1_2 (consLP cA1c_2_17_1_3 (nilLP _))))
noncomputable def cA1_2_17_1 : CacheVal (buildOrbitInputSM 2 17 16 h_2_17.word specL8 (indFn ind_17_1)) :=
  a1CacheW (by decide) cA1s_2_17_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_17_1 : CacheVal (towerA2SM specL8 2 cA1_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_17_1 : CacheVal (towerA3SM specL8 2 cA1_2_17_1.val cA2_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_17_1 : CacheVal (towerA4 specL8 2 cA2_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_17_1 : CacheVal (towerA5 specL8 2 cA2_2_17_1.val cA3_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_17_1 : CacheVal (towerA6 specL8 2 cA3_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_17_1 : CacheVal (towerA7 specL8 2 cA3_2_17_1.val cA4_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_17_1 : Tower7SM := ⟨cA1_2_17_1.val, cA2_2_17_1.val, cA3_2_17_1.val, cA4_2_17_1.val, cA5_2_17_1.val, cA6_2_17_1.val, cA7_2_17_1.val⟩
def th_2_17_1 : List ℕ := [178537541, 235859018, 273069342, 240521199, 258920396, 280666176, 234070976, 285725345]
def blk_2_17_1_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL8.getD 0 [], rowsL8.getD 1 []])
def blk_2_17_1_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL8.getD 2 [], rowsL8.getD 3 []])
def blks_2_17_1 : List (List ℕ × List (List ℤ)) := [blk_2_17_1_0, blk_2_17_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_0.1 blk_2_17_1_0.2 th_2_17_1 = true := by decide +kernel
private def _sync_2_17_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_0.1 blk_2_17_1_0.2 th_2_17_1 = true) := ⟨p_2_17_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_1.1 blk_2_17_1_1.2 th_2_17_1 = true := by decide +kernel
private def _sync_2_17_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_1.1 blk_2_17_1_1.2 th_2_17_1 = true) := ⟨p_2_17_1_1⟩
noncomputable def envOrb_2_17_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_17 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_17_1) (by decide +kernel)
    cA1_2_17_1 cA2_2_17_1 cA3_2_17_1 cA4_2_17_1 cA5_2_17_1 cA6_2_17_1 cA7_2_17_1
    rowsL8 th_2_17_1 blks_2_17_1 rfl (by decide +kernel) tw_2_17_1 rfl (by
      intro blk hblk
      simp only [blks_2_17_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_17_1_0
      · exact p_2_17_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_17_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_17 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_17_3) (by decide +kernel)
    rowsL2 [84560122, 86237407, 80529560, 91416254, 113254979, 74223163, 102618990, 127704431] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_5_1 : CacheVal (buildOrbitInputSM 3 5 16 h_3_5.word specL2 (indFn ind_5_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_5_1 : CacheVal (towerA2SM specL2 3 cA1_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_5_1 : CacheVal (towerA3SM specL2 3 cA1_3_5_1.val cA2_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_5_1 : CacheVal (towerA4 specL2 3 cA2_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_5_1 : CacheVal (towerA5 specL2 3 cA2_3_5_1.val cA3_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_5_1 : CacheVal (towerA6 specL2 3 cA3_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_5_1 : CacheVal (towerA7 specL2 3 cA3_3_5_1.val cA4_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_5_1 : CacheVal (buildTower7SM specL2 3 cA1_3_5_1.val) := mkTower7SMC cA1_3_5_1 cA2_3_5_1 cA3_3_5_1 cA4_3_5_1 cA5_3_5_1 cA6_3_5_1 cA7_3_5_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_5_1 : CacheVal (quadAtSM 3 cTw_3_5_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_5_1 : CacheVal (computeOrbitQuads 3 5 16 h_3_5.word specL2 (indFn ind_5_1)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_5_1 cTw_3_5_1
    [cR0_3_5_1.val] (by
      change _ = [quadAtSM 3 cTw_3_5_1.val 0]
      rw [cR0_3_5_1.eq])
noncomputable def dirOrb_3_5_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel) cQ_3_5_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_5_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_5_1 rowsL2 [38504102, 39737445, 44118096, 34811067, 32656839, 53133062, 39859043, 52964613] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_7_0 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_7) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_7_1 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_7) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_7_2 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_7) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_7_3 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_7) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_77_7 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_7))) :=
  consLP cA1c_3_77_7_0 (consLP cA1c_3_77_7_1 (consLP cA1c_3_77_7_2 (consLP cA1c_3_77_7_3 (nilLP _))))
noncomputable def cA1_3_77_7 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL10 (indFn ind_77_7)) :=
  a1CacheW (by decide) cA1s_3_77_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_7 : CacheVal (towerA2SM specL10 3 cA1_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_7 : CacheVal (towerA3SM specL10 3 cA1_3_77_7.val cA2_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_7 : CacheVal (towerA4 specL10 3 cA2_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_7 : CacheVal (towerA5 specL10 3 cA2_3_77_7.val cA3_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_7 : CacheVal (towerA6 specL10 3 cA3_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_7 : CacheVal (towerA7 specL10 3 cA3_3_77_7.val cA4_3_77_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_7 : Tower7SM := ⟨cA1_3_77_7.val, cA2_3_77_7.val, cA3_3_77_7.val, cA4_3_77_7.val, cA5_3_77_7.val, cA6_3_77_7.val, cA7_3_77_7.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_7_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_7 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_7_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_7 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_7_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_7 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_7_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_7 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_77_7 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_77_7)) :=
  consLP cQm_3_77_7_0 (consLP cQm_3_77_7_1 (consLP cQm_3_77_7_2 (consLP cQm_3_77_7_3 (nilLP _))))
def rc_3_77_7_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_77_7_0 : chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_77_7.val rc_3_77_7_0 [168593334, 133904779, 135331022, 145767428, 298694479, 300224003, 236122148, 228042308] = true := by decide +kernel
private def _sq_3_77_7_0 : PLift (chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_77_7.val rc_3_77_7_0 [168593334, 133904779, 135331022, 145767428, 298694479, 300224003, 236122148, 228042308] = true) := ⟨pq_3_77_7_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_7 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_77_7) (by decide +kernel)
    cA1_3_77_7 cA2_3_77_7 cA3_3_77_7 cA4_3_77_7 cA5_3_77_7 cA6_3_77_7 cA7_3_77_7
    rowsL10 [168593334, 133904779, 135331022, 145767428, 298694479, 300224003, 236122148, 228042308] tw_3_77_7 rfl (chkRowsP_sound (by decide) cQms_3_77_7 (by decide) (by decide +kernel)
      pq_3_77_7_0)
end Task4791Bundle
