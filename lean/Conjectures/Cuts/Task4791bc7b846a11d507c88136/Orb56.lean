import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
-- orbit part split from Orb28 (layout only)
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
noncomputable def cA1c_1_45_2_0 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL12 (indFn ind_45_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_2_1 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL12 (indFn ind_45_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_2_2 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL12 (indFn ind_45_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_2_3 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL12 (indFn ind_45_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_45_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL12 (indFn ind_45_2))) :=
  consLP cA1c_1_45_2_0 (consLP cA1c_1_45_2_1 (consLP cA1c_1_45_2_2 (consLP cA1c_1_45_2_3 (nilLP _))))
noncomputable def cA1_1_45_2 : CacheVal (buildOrbitInputSM 1 45 8 h_1_45.word specL12 (indFn ind_45_2)) :=
  a1CacheW (by decide) cA1s_1_45_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_45_2 : CacheVal (towerA2SM specL12 1 cA1_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_45_2 : CacheVal (towerA3SM specL12 1 cA1_1_45_2.val cA2_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_45_2 : CacheVal (towerA4 specL12 1 cA2_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_45_2 : CacheVal (towerA5 specL12 1 cA2_1_45_2.val cA3_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_45_2 : CacheVal (towerA6 specL12 1 cA3_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_45_2 : CacheVal (towerA7 specL12 1 cA3_1_45_2.val cA4_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_45_2 : Tower7SM := ⟨cA1_1_45_2.val, cA2_1_45_2.val, cA3_1_45_2.val, cA4_1_45_2.val, cA5_1_45_2.val, cA6_1_45_2.val, cA7_1_45_2.val⟩
def th_1_45_2 : List ℕ := [1006199901, 949865931, 701550227, 653908231, 732826252, 704845299, 878769782, 853837675]
def blk_1_45_2_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_1_45_2_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_1_45_2 : List (List ℕ × List (List ℤ)) := [blk_1_45_2_0, blk_1_45_2_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_2_0 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_0.1 blk_1_45_2_0.2 th_1_45_2 = true := by decide +kernel
private def _sync_1_45_2_0 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_0.1 blk_1_45_2_0.2 th_1_45_2 = true) := ⟨p_1_45_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_2_1 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_1.1 blk_1_45_2_1.2 th_1_45_2 = true := by decide +kernel
private def _sync_1_45_2_1 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_1.1 blk_1_45_2_1.2 th_1_45_2 = true) := ⟨p_1_45_2_1⟩
noncomputable def envOrb_1_45_2 : EnvOrbit 1 :=
  mkEnvOrbitBlocksMod h_1_45 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_45_2) (by decide +kernel)
    cA1_1_45_2 cA2_1_45_2 cA3_1_45_2 cA4_1_45_2 cA5_1_45_2 cA6_1_45_2 cA7_1_45_2
    rowsL12 th_1_45_2 blks_1_45_2 rfl (by decide +kernel) tw_1_45_2 rfl (by
      intro blk hblk
      simp only [blks_1_45_2, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_1_45_2_0
      · exact p_1_45_2_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_29 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_29_3) (by decide +kernel)
    rowsL4 [88700889, 119624961, 147372700, 100201111, 79131582, 122579454, 180317986, 153893024] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_0_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_0_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_0_2 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_0_3 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_0))) :=
  consLP cA1c_3_65_0_0 (consLP cA1c_3_65_0_1 (consLP cA1c_3_65_0_2 (consLP cA1c_3_65_0_3 (nilLP _))))
noncomputable def cA1_3_65_0 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_0)) :=
  a1CacheW (by decide) cA1s_3_65_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_0 : CacheVal (towerA2SM specL12 3 cA1_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_0 : CacheVal (towerA3SM specL12 3 cA1_3_65_0.val cA2_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_0 : CacheVal (towerA4 specL12 3 cA2_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_0 : CacheVal (towerA5 specL12 3 cA2_3_65_0.val cA3_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_0 : CacheVal (towerA6 specL12 3 cA3_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_0 : CacheVal (towerA7 specL12 3 cA3_3_65_0.val cA4_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_0 : CacheVal (buildTower7SM specL12 3 cA1_3_65_0.val) := mkTower7SMC cA1_3_65_0 cA2_3_65_0 cA3_3_65_0 cA4_3_65_0 cA5_3_65_0 cA6_3_65_0 cA7_3_65_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_0 : CacheVal (quadPairSM 3 cTw_3_65_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_0 : CacheVal (quadPairSM 3 cTw_3_65_0.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_0 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_0)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_0 cTw_3_65_0
    [cP0_3_65_0.val.1, cP0_3_65_0.val.2, cP1_3_65_0.val.1, cP1_3_65_0.val.2] (by
      have h0 : cP0_3_65_0.val = (quadAtSM 3 cTw_3_65_0.val 0, quadAtSM 3 cTw_3_65_0.val 1) := cP0_3_65_0.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_0.val = (quadAtSM 3 cTw_3_65_0.val 2, quadAtSM 3 cTw_3_65_0.val 3) := cP1_3_65_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_0.val 0, quadAtSM 3 cTw_3_65_0.val 1, quadAtSM 3 cTw_3_65_0.val 2, quadAtSM 3 cTw_3_65_0.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_0) (by decide +kernel) cQ_3_65_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_9_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_9) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_9_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_9) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_9 : CacheVal ([0, 1].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_9))) :=
  consLP cA1c_3_65_9_0 (consLP cA1c_3_65_9_1 (nilLP _))
noncomputable def cA1_3_65_9 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_9)) :=
  a1CacheW (by decide) cA1s_3_65_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_9 : CacheVal (towerA2SM specL4 3 cA1_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_9 : CacheVal (towerA3SM specL4 3 cA1_3_65_9.val cA2_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_9 : CacheVal (towerA4 specL4 3 cA2_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_9 : CacheVal (towerA5 specL4 3 cA2_3_65_9.val cA3_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_9 : CacheVal (towerA6 specL4 3 cA3_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_9 : CacheVal (towerA7 specL4 3 cA3_3_65_9.val cA4_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_9 : CacheVal (buildTower7SM specL4 3 cA1_3_65_9.val) := mkTower7SMC cA1_3_65_9 cA2_3_65_9 cA3_3_65_9 cA4_3_65_9 cA5_3_65_9 cA6_3_65_9 cA7_3_65_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_9 : CacheVal (quadPairSM 3 cTw_3_65_9.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_9 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_9)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_9 cTw_3_65_9
    [cP0_3_65_9.val.1, cP0_3_65_9.val.2] (by
      have h0 : cP0_3_65_9.val = (quadAtSM 3 cTw_3_65_9.val 0, quadAtSM 3 cTw_3_65_9.val 1) := cP0_3_65_9.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_9.val 0, quadAtSM 3 cTw_3_65_9.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_9 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_9) (by decide +kernel) cQ_3_65_9
end Task4791Bundle
