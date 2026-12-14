import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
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
noncomputable def cA1_1_7_2 : CacheVal (buildOrbitInputSM 1 7 16 h_1_7.word specL2 (indFn ind_7_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_7_2 : CacheVal (towerA2SM specL2 1 cA1_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_7_2 : CacheVal (towerA3SM specL2 1 cA1_1_7_2.val cA2_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_7_2 : CacheVal (towerA4 specL2 1 cA2_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_7_2 : CacheVal (towerA5 specL2 1 cA2_1_7_2.val cA3_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_7_2 : CacheVal (towerA6 specL2 1 cA3_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_7_2 : CacheVal (towerA7 specL2 1 cA3_1_7_2.val cA4_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_7_2 : CacheVal (buildTower7SM specL2 1 cA1_1_7_2.val) := mkTower7SMC cA1_1_7_2 cA2_1_7_2 cA3_1_7_2 cA4_1_7_2 cA5_1_7_2 cA6_1_7_2 cA7_1_7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_7_2 : CacheVal (quadAtSM 1 cTw_1_7_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_7_2 : CacheVal (computeOrbitQuads 1 7 16 h_1_7.word specL2 (indFn ind_7_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_7_2 cTw_1_7_2
    [cR0_1_7_2.val] (by
      change _ = [quadAtSM 1 cTw_1_7_2.val 0]
      rw [cR0_1_7_2.eq])
noncomputable def dirOrb_1_7_2 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_7 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_7_2) (by decide +kernel) cQ_1_7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_3_0 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_3) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_3_1 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_3) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_45_3 : CacheVal ([0, 1].map (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_3))) :=
  consLP cA1c_1_45_3_0 (consLP cA1c_1_45_3_1 (nilLP _))
noncomputable def cA1_1_45_3 : CacheVal (buildOrbitInputSM 1 45 8 h_1_45.word specL6 (indFn ind_45_3)) :=
  a1CacheW (by decide) cA1s_1_45_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_45_3 : CacheVal (towerA2SM specL6 1 cA1_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_45_3 : CacheVal (towerA3SM specL6 1 cA1_1_45_3.val cA2_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_45_3 : CacheVal (towerA4 specL6 1 cA2_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_45_3 : CacheVal (towerA5 specL6 1 cA2_1_45_3.val cA3_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_45_3 : CacheVal (towerA6 specL6 1 cA3_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_45_3 : CacheVal (towerA7 specL6 1 cA3_1_45_3.val cA4_1_45_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_45_3 : Tower7SM := ⟨cA1_1_45_3.val, cA2_1_45_3.val, cA3_1_45_3.val, cA4_1_45_3.val, cA5_1_45_3.val, cA6_1_45_3.val, cA7_1_45_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_45_3_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_45_3 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_45_3_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_45_3 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_45_3 : CacheVal ([0, 1].map (quadAtModWith 1 (mkModCtx 1) tw_1_45_3)) :=
  consLP cQm_1_45_3_0 (consLP cQm_1_45_3_1 (nilLP _))
def rc_1_45_3_0 : List (List ℤ) := [rowsL6.getD 0 [], rowsL6.getD 1 [], rowsL6.getD 2 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_45_3_0 : chkRowsP 1 specL6.d (wbsModValOf 1) cQms_1_45_3.val rc_1_45_3_0 [390415574, 494839388, 428573052, 429527917, 453109610, 295637423, 267030204, 240478144] = true := by decide +kernel
private def _sq_1_45_3_0 : PLift (chkRowsP 1 specL6.d (wbsModValOf 1) cQms_1_45_3.val rc_1_45_3_0 [390415574, 494839388, 428573052, 429527917, 453109610, 295637423, 267030204, 240478144] = true) := ⟨pq_1_45_3_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_45_3 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_45 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_45_3) (by decide +kernel)
    cA1_1_45_3 cA2_1_45_3 cA3_1_45_3 cA4_1_45_3 cA5_1_45_3 cA6_1_45_3 cA7_1_45_3
    rowsL6 [390415574, 494839388, 428573052, 429527917, 453109610, 295637423, 267030204, 240478144] tw_1_45_3 rfl (chkRowsP_sound (by decide) cQms_1_45_3 (by decide) (by decide +kernel)
      pq_1_45_3_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_4 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_5 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_6 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_0_7 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_0))) :=
  consLP cA1c_3_85_0_0 (consLP cA1c_3_85_0_1 (consLP cA1c_3_85_0_2 (consLP cA1c_3_85_0_3 (consLP cA1c_3_85_0_4 (consLP cA1c_3_85_0_5 (consLP cA1c_3_85_0_6 (consLP cA1c_3_85_0_7 (nilLP _))))))))
noncomputable def cA1_3_85_0 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_0)) :=
  a1CacheW (by decide) cA1s_3_85_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_0 : CacheVal (towerA2SM specL16 3 cA1_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_0 : CacheVal (towerA3SM specL16 3 cA1_3_85_0.val cA2_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_0 : CacheVal (towerA4 specL16 3 cA2_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_0 : CacheVal (towerA5 specL16 3 cA2_3_85_0.val cA3_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_0 : CacheVal (towerA6 specL16 3 cA3_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_0 : CacheVal (towerA7 specL16 3 cA3_3_85_0.val cA4_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_0 : Tower7SM := ⟨cA1_3_85_0.val, cA2_3_85_0.val, cA3_3_85_0.val, cA4_3_85_0.val, cA5_3_85_0.val, cA6_3_85_0.val, cA7_3_85_0.val⟩
def th_3_85_0 : List ℕ := [230770356, 239815819, 240698056, 236772412, 272788122, 315385816, 276955507, 231845859]
def blk_3_85_0_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_0_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_0_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_0_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_0 : List (List ℕ × List (List ℤ)) := [blk_3_85_0_0, blk_3_85_0_1, blk_3_85_0_2, blk_3_85_0_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_0.1 blk_3_85_0_0.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_0.1 blk_3_85_0_0.2 th_3_85_0 = true) := ⟨p_3_85_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_1.1 blk_3_85_0_1.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_1.1 blk_3_85_0_1.2 th_3_85_0 = true) := ⟨p_3_85_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_2.1 blk_3_85_0_2.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_2.1 blk_3_85_0_2.2 th_3_85_0 = true) := ⟨p_3_85_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_3.1 blk_3_85_0_3.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_3.1 blk_3_85_0_3.2 th_3_85_0 = true) := ⟨p_3_85_0_3⟩
noncomputable def envOrb_3_85_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_0) (by decide +kernel)
    cA1_3_85_0 cA2_3_85_0 cA3_3_85_0 cA4_3_85_0 cA5_3_85_0 cA6_3_85_0 cA7_3_85_0
    rowsL16 th_3_85_0 blks_3_85_0 rfl (by decide +kernel) tw_3_85_0 rfl (by
      intro blk hblk
      simp only [blks_3_85_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_0_0
      · exact p_3_85_0_1
      · exact p_3_85_0_2
      · exact p_3_85_0_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_4 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_5 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_6 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_2_7 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_2 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL16 (indFn ind_85_2))) :=
  consLP cA1c_3_85_2_0 (consLP cA1c_3_85_2_1 (consLP cA1c_3_85_2_2 (consLP cA1c_3_85_2_3 (consLP cA1c_3_85_2_4 (consLP cA1c_3_85_2_5 (consLP cA1c_3_85_2_6 (consLP cA1c_3_85_2_7 (nilLP _))))))))
noncomputable def cA1_3_85_2 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_2)) :=
  a1CacheW (by decide) cA1s_3_85_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_2 : CacheVal (towerA2SM specL16 3 cA1_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_2 : CacheVal (towerA3SM specL16 3 cA1_3_85_2.val cA2_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_2 : CacheVal (towerA4 specL16 3 cA2_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_2 : CacheVal (towerA5 specL16 3 cA2_3_85_2.val cA3_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_2 : CacheVal (towerA6 specL16 3 cA3_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_2 : CacheVal (towerA7 specL16 3 cA3_3_85_2.val cA4_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_2 : Tower7SM := ⟨cA1_3_85_2.val, cA2_3_85_2.val, cA3_3_85_2.val, cA4_3_85_2.val, cA5_3_85_2.val, cA6_3_85_2.val, cA7_3_85_2.val⟩
def th_3_85_2 : List ℕ := [320400551, 387666075, 315315279, 301815067, 357641547, 365694763, 293821234, 470823738]
def blk_3_85_2_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_2_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_2_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_2_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_2 : List (List ℕ × List (List ℤ)) := [blk_3_85_2_0, blk_3_85_2_1, blk_3_85_2_2, blk_3_85_2_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_0.1 blk_3_85_2_0.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_0.1 blk_3_85_2_0.2 th_3_85_2 = true) := ⟨p_3_85_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_1.1 blk_3_85_2_1.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_1.1 blk_3_85_2_1.2 th_3_85_2 = true) := ⟨p_3_85_2_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_2.1 blk_3_85_2_2.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_2.1 blk_3_85_2_2.2 th_3_85_2 = true) := ⟨p_3_85_2_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_3.1 blk_3_85_2_3.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_3.1 blk_3_85_2_3.2 th_3_85_2 = true) := ⟨p_3_85_2_3⟩
noncomputable def envOrb_3_85_2 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_2) (by decide +kernel)
    cA1_3_85_2 cA2_3_85_2 cA3_3_85_2 cA4_3_85_2 cA5_3_85_2 cA6_3_85_2 cA7_3_85_2
    rowsL16 th_3_85_2 blks_3_85_2 rfl (by decide +kernel) tw_3_85_2 rfl (by
      intro blk hblk
      simp only [blks_3_85_2, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_2_0
      · exact p_3_85_2_1
      · exact p_3_85_2_2
      · exact p_3_85_2_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_3) (by decide +kernel)
    rowsL4 [92976110, 114538794, 106394351, 176911699, 134414216, 105147817, 94562505, 176733349] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_4_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_4_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_4_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_4_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_4 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_4))) :=
  consLP cA1c_3_85_4_0 (consLP cA1c_3_85_4_1 (consLP cA1c_3_85_4_2 (consLP cA1c_3_85_4_3 (nilLP _))))
noncomputable def cA1_3_85_4 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL8 (indFn ind_85_4)) :=
  a1CacheW (by decide) cA1s_3_85_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_4 : CacheVal (towerA2SM specL8 3 cA1_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_4 : CacheVal (towerA3SM specL8 3 cA1_3_85_4.val cA2_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_4 : CacheVal (towerA4 specL8 3 cA2_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_4 : CacheVal (towerA5 specL8 3 cA2_3_85_4.val cA3_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_4 : CacheVal (towerA6 specL8 3 cA3_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_4 : CacheVal (towerA7 specL8 3 cA3_3_85_4.val cA4_3_85_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_4 : Tower7SM := ⟨cA1_3_85_4.val, cA2_3_85_4.val, cA3_3_85_4.val, cA4_3_85_4.val, cA5_3_85_4.val, cA6_3_85_4.val, cA7_3_85_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_4_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_4 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_4_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_4 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_4_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_4 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_4_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_4 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_85_4 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_85_4)) :=
  consLP cQm_3_85_4_0 (consLP cQm_3_85_4_1 (consLP cQm_3_85_4_2 (consLP cQm_3_85_4_3 (nilLP _))))
def rc_3_85_4_0 : List (List ℤ) := [rowsL8.getD 0 [], rowsL8.getD 1 [], rowsL8.getD 2 [], rowsL8.getD 3 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_85_4_0 : chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_4.val rc_3_85_4_0 [141833791, 162805300, 250405948, 227232638, 216866086, 214922591, 284149760, 348917726] = true := by decide +kernel
private def _sq_3_85_4_0 : PLift (chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_4.val rc_3_85_4_0 [141833791, 162805300, 250405948, 227232638, 216866086, 214922591, 284149760, 348917726] = true) := ⟨pq_3_85_4_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_4) (by decide +kernel)
    cA1_3_85_4 cA2_3_85_4 cA3_3_85_4 cA4_3_85_4 cA5_3_85_4 cA6_3_85_4 cA7_3_85_4
    rowsL8 [141833791, 162805300, 250405948, 227232638, 216866086, 214922591, 284149760, 348917726] tw_3_85_4 rfl (chkRowsP_sound (by decide) cQms_3_85_4 (by decide) (by decide +kernel)
      pq_3_85_4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_6) (by decide +kernel)
    rowsL4 [98623697, 124916675, 211348150, 219352778, 134298696, 128516353, 148124167, 151767186] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_10 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_85_10) (by decide +kernel)
    rowsL2 [53943565, 75173768, 77507299, 48640474, 55455655, 82722041, 120912330, 77720375] (by decide +kernel)
end Task4791Bundle
