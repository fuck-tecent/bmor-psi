import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root10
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
noncomputable def cA1c_1_25_2_0 : CacheVal (orbitCoordP 1 25 16 h_1_25.rows specL5 (indFn ind_25_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_25_2_1 : CacheVal (orbitCoordP 1 25 16 h_1_25.rows specL5 (indFn ind_25_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_25_2_2 : CacheVal (orbitCoordP 1 25 16 h_1_25.rows specL5 (indFn ind_25_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_25_2_3 : CacheVal (orbitCoordP 1 25 16 h_1_25.rows specL5 (indFn ind_25_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_25_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 1 25 16 h_1_25.rows specL5 (indFn ind_25_2))) :=
  consLP cA1c_1_25_2_0 (consLP cA1c_1_25_2_1 (consLP cA1c_1_25_2_2 (consLP cA1c_1_25_2_3 (nilLP _))))
noncomputable def cA1_1_25_2 : CacheVal (buildOrbitInputRowsSM 1 25 16 h_1_25.rows specL5 (indFn ind_25_2)) :=
  a1RowsCacheP (by decide) cA1s_1_25_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_25_2 : CacheVal (towerA2SM specL5 1 cA1_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_25_2 : CacheVal (towerA3SM specL5 1 cA1_1_25_2.val cA2_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_25_2 : CacheVal (towerA4 specL5 1 cA2_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_25_2 : CacheVal (towerA5 specL5 1 cA2_1_25_2.val cA3_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_25_2 : CacheVal (towerA6 specL5 1 cA3_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_25_2 : CacheVal (towerA7 specL5 1 cA3_1_25_2.val cA4_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_25_2 : Tower7SM := ⟨cA1_1_25_2.val, cA2_1_25_2.val, cA3_1_25_2.val, cA4_1_25_2.val, cA5_1_25_2.val, cA6_1_25_2.val, cA7_1_25_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_25_2_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_25_2 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_25_2_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_25_2 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_25_2_2 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_25_2 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_25_2_3 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_25_2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_25_2 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 1 (mkModCtx 1) tw_1_25_2)) :=
  consLP cQm_1_25_2_0 (consLP cQm_1_25_2_1 (consLP cQm_1_25_2_2 (consLP cQm_1_25_2_3 (nilLP _))))
def rc_1_25_2_0 : List (List ℤ) := [rowsL5.getD 0 [], rowsL5.getD 1 [], rowsL5.getD 2 [], rowsL5.getD 3 [], rowsL5.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_25_2_0 : chkRowsP 1 specL5.d (wbsModValOf 1) cQms_1_25_2.val rc_1_25_2_0 [558914687, 514853081, 411465167, 572061125, 412709347, 648617117, 568998562, 507842461] = true := by decide +kernel
private def _sq_1_25_2_0 : PLift (chkRowsP 1 specL5.d (wbsModValOf 1) cQms_1_25_2.val rc_1_25_2_0 [558914687, 514853081, 411465167, 572061125, 412709347, 648617117, 568998562, 507842461] = true) := ⟨pq_1_25_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_25_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_25 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_25_2) (by decide +kernel)
    cA1_1_25_2 cA2_1_25_2 cA3_1_25_2 cA4_1_25_2 cA5_1_25_2 cA6_1_25_2 cA7_1_25_2
    rowsL5 [558914687, 514853081, 411465167, 572061125, 412709347, 648617117, 568998562, 507842461] tw_1_25_2 rfl (chkRowsP_sound (by decide) cQms_1_25_2 (by decide) (by decide +kernel)
      pq_1_25_2_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_9_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [94564356, 134261953, 111091439, 131847123, 149205639, 140230493, 184123619, 156184331] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_57_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_57 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_57_3) (by decide +kernel)
    rowsL6 [253178122, 172046638, 246195528, 253744217, 221035448, 177067848, 199762159, 188073866] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_57_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_57 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_57_4) (by decide +kernel)
    rowsL2 [94328302, 113553491, 130703399, 82233376, 133996849, 171937543, 135368233, 89652131] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_3 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL3 (indFn ind_13_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_3 : CacheVal (towerA2SM specL3 3 cA1_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_3 : CacheVal (towerA3SM specL3 3 cA1_3_13_3.val cA2_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_3 : CacheVal (towerA4 specL3 3 cA2_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_3 : CacheVal (towerA5 specL3 3 cA2_3_13_3.val cA3_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_3 : CacheVal (towerA6 specL3 3 cA3_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_3 : CacheVal (towerA7 specL3 3 cA3_3_13_3.val cA4_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_3 : CacheVal (buildTower7SM specL3 3 cA1_3_13_3.val) := mkTower7SMC cA1_3_13_3 cA2_3_13_3 cA3_3_13_3 cA4_3_13_3 cA5_3_13_3 cA6_3_13_3 cA7_3_13_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_3 : CacheVal (quadPairSM 3 cTw_3_13_3.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_3 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL3 (indFn ind_13_3)) :=
  mkQuadsSMFrom (by decide) valid_L3 cA1_3_13_3 cTw_3_13_3
    [cP0_3_13_3.val.1, cP0_3_13_3.val.2] (by
      have h0 : cP0_3_13_3.val = (quadAtSM 3 cTw_3_13_3.val 0, quadAtSM 3 cTw_3_13_3.val 1) := cP0_3_13_3.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_3.val 0, quadAtSM 3 cTw_3_13_3.val 1]
      rw [h0])
noncomputable def dirOrb_3_13_3 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_13_3) (by decide +kernel) cQ_3_13_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_3 rowsL3 [71202292, 103578879, 102969657, 74467542, 91295999, 80210202, 77885927, 83631061] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_0 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_1 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_2 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_3 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_4 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_19_1_5 : CacheVal (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_19_1 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 3 19 16 (orbitRowsP 3 19 16 h_3_19.word) specL9 (indFn ind_19_1))) :=
  consLP cA1c_3_19_1_0 (consLP cA1c_3_19_1_1 (consLP cA1c_3_19_1_2 (consLP cA1c_3_19_1_3 (consLP cA1c_3_19_1_4 (consLP cA1c_3_19_1_5 (nilLP _))))))
noncomputable def cA1_3_19_1 : CacheVal (buildOrbitInputSM 3 19 16 h_3_19.word specL9 (indFn ind_19_1)) :=
  a1CacheW (by decide) cA1s_3_19_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_19_1 : CacheVal (towerA2SM specL9 3 cA1_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_19_1 : CacheVal (towerA3SM specL9 3 cA1_3_19_1.val cA2_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_19_1 : CacheVal (towerA4 specL9 3 cA2_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_19_1 : CacheVal (towerA5 specL9 3 cA2_3_19_1.val cA3_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_19_1 : CacheVal (towerA6 specL9 3 cA3_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_19_1 : CacheVal (towerA7 specL9 3 cA3_3_19_1.val cA4_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_19_1 : Tower7SM := ⟨cA1_3_19_1.val, cA2_3_19_1.val, cA3_3_19_1.val, cA4_3_19_1.val, cA5_3_19_1.val, cA6_3_19_1.val, cA7_3_19_1.val⟩
def th_3_19_1 : List ℕ := [187391467, 185124673, 178711965, 177525867, 195520738, 200433832, 181371735, 168963120]
def blk_3_19_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_3_19_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_3_19_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_3_19_1 : List (List ℕ × List (List ℤ)) := [blk_3_19_1_0, blk_3_19_1_1, blk_3_19_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_0.1 blk_3_19_1_0.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_0.1 blk_3_19_1_0.2 th_3_19_1 = true) := ⟨p_3_19_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_1.1 blk_3_19_1_1.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_1.1 blk_3_19_1_1.2 th_3_19_1 = true) := ⟨p_3_19_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_2.1 blk_3_19_1_2.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_2.1 blk_3_19_1_2.2 th_3_19_1 = true) := ⟨p_3_19_1_2⟩
noncomputable def envOrb_3_19_1 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_19 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_19_1) (by decide +kernel)
    cA1_3_19_1 cA2_3_19_1 cA3_3_19_1 cA4_3_19_1 cA5_3_19_1 cA6_3_19_1 cA7_3_19_1
    rowsL9 th_3_19_1 blks_3_19_1 rfl (by decide +kernel) tw_3_19_1 rfl (by
      intro blk hblk
      simp only [blks_3_19_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_19_1_0
      · exact p_3_19_1_1
      · exact p_3_19_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_2_0 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL10 (indFn ind_31_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_2_1 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL10 (indFn ind_31_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_2_2 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL10 (indFn ind_31_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_2_3 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL10 (indFn ind_31_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_31_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL10 (indFn ind_31_2))) :=
  consLP cA1c_3_31_2_0 (consLP cA1c_3_31_2_1 (consLP cA1c_3_31_2_2 (consLP cA1c_3_31_2_3 (nilLP _))))
noncomputable def cA1_3_31_2 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL10 (indFn ind_31_2)) :=
  a1CacheW (by decide) cA1s_3_31_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_2 : CacheVal (towerA2SM specL10 3 cA1_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_2 : CacheVal (towerA3SM specL10 3 cA1_3_31_2.val cA2_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_2 : CacheVal (towerA4 specL10 3 cA2_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_2 : CacheVal (towerA5 specL10 3 cA2_3_31_2.val cA3_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_2 : CacheVal (towerA6 specL10 3 cA3_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_2 : CacheVal (towerA7 specL10 3 cA3_3_31_2.val cA4_3_31_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_2 : Tower7SM := ⟨cA1_3_31_2.val, cA2_3_31_2.val, cA3_3_31_2.val, cA4_3_31_2.val, cA5_3_31_2.val, cA6_3_31_2.val, cA7_3_31_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_2_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_2 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_2_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_2 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_2_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_2 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_2_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_31_2 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_31_2)) :=
  consLP cQm_3_31_2_0 (consLP cQm_3_31_2_1 (consLP cQm_3_31_2_2 (consLP cQm_3_31_2_3 (nilLP _))))
def rc_3_31_2_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_31_2_0 : chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_31_2.val rc_3_31_2_0 [219641086, 179996103, 166035833, 143525567, 165623652, 186276585, 120122131, 168693162] = true := by decide +kernel
private def _sq_3_31_2_0 : PLift (chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_31_2.val rc_3_31_2_0 [219641086, 179996103, 166035833, 143525567, 165623652, 186276585, 120122131, 168693162] = true) := ⟨pq_3_31_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_31_2) (by decide +kernel)
    cA1_3_31_2 cA2_3_31_2 cA3_3_31_2 cA4_3_31_2 cA5_3_31_2 cA6_3_31_2 cA7_3_31_2
    rowsL10 [219641086, 179996103, 166035833, 143525567, 165623652, 186276585, 120122131, 168693162] tw_3_31_2 rfl (chkRowsP_sound (by decide) cQms_3_31_2 (by decide) (by decide +kernel)
      pq_3_31_2_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_19 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_19) (by decide +kernel)
    rowsL6 [153021241, 195070114, 242468885, 223642723, 176483048, 171891745, 135994817, 164994984] (by decide +kernel)
end Task4791Bundle
