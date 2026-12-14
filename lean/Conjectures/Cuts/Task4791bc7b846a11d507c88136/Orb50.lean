import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
-- orbit part split from Orb38 (layout only)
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
noncomputable def cA1c_0_9_0_0 : CacheVal (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL6 (indFn ind_9_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_0_9_0_1 : CacheVal (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL6 (indFn ind_9_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_0_9_0 : CacheVal ([0, 1].map (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL6 (indFn ind_9_0))) :=
  consLP cA1c_0_9_0_0 (consLP cA1c_0_9_0_1 (nilLP _))
noncomputable def cA1_0_9_0 : CacheVal (buildOrbitInputSM 0 9 8 hist524_9.word specL6 (indFn ind_9_0)) :=
  a1CacheW (by decide) cA1s_0_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_9_0 : CacheVal (towerA2SM specL6 0 cA1_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_9_0 : CacheVal (towerA3SM specL6 0 cA1_0_9_0.val cA2_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_9_0 : CacheVal (towerA4 specL6 0 cA2_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_9_0 : CacheVal (towerA5 specL6 0 cA2_0_9_0.val cA3_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_9_0 : CacheVal (towerA6 specL6 0 cA3_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_9_0 : CacheVal (towerA7 specL6 0 cA3_0_9_0.val cA4_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_0_9_0 : CacheVal (buildTower7SM specL6 0 cA1_0_9_0.val) := mkTower7SMC cA1_0_9_0 cA2_0_9_0 cA3_0_9_0 cA4_0_9_0 cA5_0_9_0 cA6_0_9_0 cA7_0_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_0_9_0 : CacheVal (quadAtSM 0 cTw_0_9_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_0_9_0 : CacheVal (quadAtSM 0 cTw_0_9_0.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_0_9_0 : CacheVal (computeOrbitQuads 0 9 8 hist524_9.word specL6 (indFn ind_9_0)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_0_9_0 cTw_0_9_0
    [cR0_0_9_0.val, cR1_0_9_0.val] (by
      change _ = [quadAtSM 0 cTw_0_9_0.val 0, quadAtSM 0 cTw_0_9_0.val 1]
      rw [cR0_0_9_0.eq, cR1_0_9_0.eq])
noncomputable def dirOrb_0_9_0 : DirectOrbit 0 :=
  mkDirectOrbitC hist524_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel) cQ_0_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_8_0 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_8) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_8_1 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_8) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_8_2 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_8) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_8_3 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_8) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_91_8 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_8))) :=
  consLP cA1c_3_91_8_0 (consLP cA1c_3_91_8_1 (consLP cA1c_3_91_8_2 (consLP cA1c_3_91_8_3 (nilLP _))))
noncomputable def cA1_3_91_8 : CacheVal (buildOrbitInputSM 3 91 8 h_3_91.word specL12 (indFn ind_91_8)) :=
  a1CacheW (by decide) cA1s_3_91_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_91_8 : CacheVal (towerA2SM specL12 3 cA1_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_91_8 : CacheVal (towerA3SM specL12 3 cA1_3_91_8.val cA2_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_91_8 : CacheVal (towerA4 specL12 3 cA2_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_91_8 : CacheVal (towerA5 specL12 3 cA2_3_91_8.val cA3_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_91_8 : CacheVal (towerA6 specL12 3 cA3_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_91_8 : CacheVal (towerA7 specL12 3 cA3_3_91_8.val cA4_3_91_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_91_8 : Tower7SM := ⟨cA1_3_91_8.val, cA2_3_91_8.val, cA3_3_91_8.val, cA4_3_91_8.val, cA5_3_91_8.val, cA6_3_91_8.val, cA7_3_91_8.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_8_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_8 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_8_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_8 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_8_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_8 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_8_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_8 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_91_8 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_91_8)) :=
  consLP cQm_3_91_8_0 (consLP cQm_3_91_8_1 (consLP cQm_3_91_8_2 (consLP cQm_3_91_8_3 (nilLP _))))
def rc_3_91_8_0 : List (List ℤ) := [rowsL12.getD 0 [], rowsL12.getD 1 [], rowsL12.getD 2 [], rowsL12.getD 3 [], rowsL12.getD 4 [], rowsL12.getD 5 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_91_8_0 : chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_8.val rc_3_91_8_0 [247768592, 280093027, 309008299, 316881976, 329527026, 353492029, 326971354, 274403467] = true := by decide +kernel
private def _sq_3_91_8_0 : PLift (chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_8.val rc_3_91_8_0 [247768592, 280093027, 309008299, 316881976, 329527026, 353492029, 326971354, 274403467] = true) := ⟨pq_3_91_8_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_8) (by decide +kernel)
    cA1_3_91_8 cA2_3_91_8 cA3_3_91_8 cA4_3_91_8 cA5_3_91_8 cA6_3_91_8 cA7_3_91_8
    rowsL12 [247768592, 280093027, 309008299, 316881976, 329527026, 353492029, 326971354, 274403467] tw_3_91_8 rfl (chkRowsP_sound (by decide) cQms_3_91_8 (by decide) (by decide +kernel)
      pq_3_91_8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_20 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_91_20) (by decide +kernel)
    rowsL2 [98178924, 90309657, 131149674, 107400855, 57904672, 80343568, 65160545, 64521354] (by decide +kernel)
end Task4791Bundle
