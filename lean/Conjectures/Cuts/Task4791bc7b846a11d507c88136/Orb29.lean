import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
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
noncomputable def cA1c_1_75_1_0 : CacheVal (orbitCoordP 1 75 8 h_1_75.rows specL10 (indFn ind_75_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_75_1_1 : CacheVal (orbitCoordP 1 75 8 h_1_75.rows specL10 (indFn ind_75_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_75_1_2 : CacheVal (orbitCoordP 1 75 8 h_1_75.rows specL10 (indFn ind_75_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_75_1_3 : CacheVal (orbitCoordP 1 75 8 h_1_75.rows specL10 (indFn ind_75_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_75_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 1 75 8 h_1_75.rows specL10 (indFn ind_75_1))) :=
  consLP cA1c_1_75_1_0 (consLP cA1c_1_75_1_1 (consLP cA1c_1_75_1_2 (consLP cA1c_1_75_1_3 (nilLP _))))
noncomputable def cA1_1_75_1 : CacheVal (buildOrbitInputRowsSM 1 75 8 h_1_75.rows specL10 (indFn ind_75_1)) :=
  a1RowsCacheP (by decide) cA1s_1_75_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_75_1 : CacheVal (towerA2SM specL10 1 cA1_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_75_1 : CacheVal (towerA3SM specL10 1 cA1_1_75_1.val cA2_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_75_1 : CacheVal (towerA4 specL10 1 cA2_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_75_1 : CacheVal (towerA5 specL10 1 cA2_1_75_1.val cA3_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_75_1 : CacheVal (towerA6 specL10 1 cA3_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_75_1 : CacheVal (towerA7 specL10 1 cA3_1_75_1.val cA4_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_75_1 : Tower7SM := ⟨cA1_1_75_1.val, cA2_1_75_1.val, cA3_1_75_1.val, cA4_1_75_1.val, cA5_1_75_1.val, cA6_1_75_1.val, cA7_1_75_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_75_1_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_75_1 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_75_1_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_75_1 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_75_1_2 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_75_1 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_75_1_3 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_75_1 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_75_1 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 1 (mkModCtx 1) tw_1_75_1)) :=
  consLP cQm_1_75_1_0 (consLP cQm_1_75_1_1 (consLP cQm_1_75_1_2 (consLP cQm_1_75_1_3 (nilLP _))))
def rc_1_75_1_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_75_1_0 : chkRowsP 1 specL10.d (wbsModValOf 1) cQms_1_75_1.val rc_1_75_1_0 [759339785, 928020072, 950019580, 1300290530, 1149172690, 877154739, 856037315, 835645358] = true := by decide +kernel
private def _sq_1_75_1_0 : PLift (chkRowsP 1 specL10.d (wbsModValOf 1) cQms_1_75_1.val rc_1_75_1_0 [759339785, 928020072, 950019580, 1300290530, 1149172690, 877154739, 856037315, 835645358] = true) := ⟨pq_1_75_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_75_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_75 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_75_1) (by decide +kernel)
    cA1_1_75_1 cA2_1_75_1 cA3_1_75_1 cA4_1_75_1 cA5_1_75_1 cA6_1_75_1 cA7_1_75_1
    rowsL10 [759339785, 928020072, 950019580, 1300290530, 1149172690, 877154739, 856037315, 835645358] tw_1_75_1 rfl (chkRowsP_sound (by decide) cQms_1_75_1 (by decide) (by decide +kernel)
      pq_1_75_1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_15_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_15 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_15_0) (by decide +kernel)
    rowsL4 [173656580, 139000431, 127179314, 158031834, 123852300, 197238232, 157717913, 142937985] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_15_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [104638302, 136090333, 104243306, 92221357, 84602069, 108520329, 103234816, 73684398] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_4) (by decide +kernel)
    rowsL6 [148742988, 246327276, 201614444, 212762634, 196371827, 213036183, 222635564, 203495273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_1_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_1_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_1_2 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_1_3 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_1))) :=
  consLP cA1c_3_65_1_0 (consLP cA1c_3_65_1_1 (consLP cA1c_3_65_1_2 (consLP cA1c_3_65_1_3 (nilLP _))))
noncomputable def cA1_3_65_1 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_1)) :=
  a1CacheW (by decide) cA1s_3_65_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_1 : CacheVal (towerA2SM specL12 3 cA1_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_1 : CacheVal (towerA3SM specL12 3 cA1_3_65_1.val cA2_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_1 : CacheVal (towerA4 specL12 3 cA2_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_1 : CacheVal (towerA5 specL12 3 cA2_3_65_1.val cA3_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_1 : CacheVal (towerA6 specL12 3 cA3_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_1 : CacheVal (towerA7 specL12 3 cA3_3_65_1.val cA4_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_1 : CacheVal (buildTower7SM specL12 3 cA1_3_65_1.val) := mkTower7SMC cA1_3_65_1 cA2_3_65_1 cA3_3_65_1 cA4_3_65_1 cA5_3_65_1 cA6_3_65_1 cA7_3_65_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_1 : CacheVal (quadPairSM 3 cTw_3_65_1.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_1 : CacheVal (quadPairSM 3 cTw_3_65_1.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_1 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_1)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_1 cTw_3_65_1
    [cP0_3_65_1.val.1, cP0_3_65_1.val.2, cP1_3_65_1.val.1, cP1_3_65_1.val.2] (by
      have h0 : cP0_3_65_1.val = (quadAtSM 3 cTw_3_65_1.val 0, quadAtSM 3 cTw_3_65_1.val 1) := cP0_3_65_1.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_1.val = (quadAtSM 3 cTw_3_65_1.val 2, quadAtSM 3 cTw_3_65_1.val 3) := cP1_3_65_1.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_1.val 0, quadAtSM 3 cTw_3_65_1.val 1, quadAtSM 3 cTw_3_65_1.val 2, quadAtSM 3 cTw_3_65_1.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_1) (by decide +kernel) cQ_3_65_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_2_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_2_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_2 : CacheVal ([0, 1].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL4 (indFn ind_65_2))) :=
  consLP cA1c_3_65_2_0 (consLP cA1c_3_65_2_1 (nilLP _))
noncomputable def cA1_3_65_2 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_2)) :=
  a1CacheW (by decide) cA1s_3_65_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_2 : CacheVal (towerA2SM specL4 3 cA1_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_2 : CacheVal (towerA3SM specL4 3 cA1_3_65_2.val cA2_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_2 : CacheVal (towerA4 specL4 3 cA2_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_2 : CacheVal (towerA5 specL4 3 cA2_3_65_2.val cA3_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_2 : CacheVal (towerA6 specL4 3 cA3_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_2 : CacheVal (towerA7 specL4 3 cA3_3_65_2.val cA4_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_2 : CacheVal (buildTower7SM specL4 3 cA1_3_65_2.val) := mkTower7SMC cA1_3_65_2 cA2_3_65_2 cA3_3_65_2 cA4_3_65_2 cA5_3_65_2 cA6_3_65_2 cA7_3_65_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_2 : CacheVal (quadPairSM 3 cTw_3_65_2.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_2 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_2)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_2 cTw_3_65_2
    [cP0_3_65_2.val.1, cP0_3_65_2.val.2] (by
      have h0 : cP0_3_65_2.val = (quadAtSM 3 cTw_3_65_2.val 0, quadAtSM 3 cTw_3_65_2.val 1) := cP0_3_65_2.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_2.val 0, quadAtSM 3 cTw_3_65_2.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_2) (by decide +kernel) cQ_3_65_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_10_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_10) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_10_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_10) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_10 : CacheVal ([0, 1].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_10))) :=
  consLP cA1c_3_65_10_0 (consLP cA1c_3_65_10_1 (nilLP _))
noncomputable def cA1_3_65_10 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL6 (indFn ind_65_10)) :=
  a1CacheW (by decide) cA1s_3_65_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_10 : CacheVal (towerA2SM specL6 3 cA1_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_10 : CacheVal (towerA3SM specL6 3 cA1_3_65_10.val cA2_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_10 : CacheVal (towerA4 specL6 3 cA2_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_10 : CacheVal (towerA5 specL6 3 cA2_3_65_10.val cA3_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_10 : CacheVal (towerA6 specL6 3 cA3_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_10 : CacheVal (towerA7 specL6 3 cA3_3_65_10.val cA4_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_10 : CacheVal (buildTower7SM specL6 3 cA1_3_65_10.val) := mkTower7SMC cA1_3_65_10 cA2_3_65_10 cA3_3_65_10 cA4_3_65_10 cA5_3_65_10 cA6_3_65_10 cA7_3_65_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_10 : CacheVal (quadPairSM 3 cTw_3_65_10.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_10 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL6 (indFn ind_65_10)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_65_10 cTw_3_65_10
    [cP0_3_65_10.val.1, cP0_3_65_10.val.2] (by
      have h0 : cP0_3_65_10.val = (quadAtSM 3 cTw_3_65_10.val 0, quadAtSM 3 cTw_3_65_10.val 1) := cP0_3_65_10.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_10.val 0, quadAtSM 3 cTw_3_65_10.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_10 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_65_10) (by decide +kernel) cQ_3_65_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_0 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_1 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_2 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_3 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_4 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_87_1_5 : CacheVal (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_87_1 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 3 87 8 (orbitRowsP 3 87 8 h_3_87.word) specL14 (indFn ind_87_1))) :=
  consLP cA1c_3_87_1_0 (consLP cA1c_3_87_1_1 (consLP cA1c_3_87_1_2 (consLP cA1c_3_87_1_3 (consLP cA1c_3_87_1_4 (consLP cA1c_3_87_1_5 (nilLP _))))))
noncomputable def cA1_3_87_1 : CacheVal (buildOrbitInputSM 3 87 8 h_3_87.word specL14 (indFn ind_87_1)) :=
  a1CacheW (by decide) cA1s_3_87_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_87_1 : CacheVal (towerA2SM specL14 3 cA1_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_87_1 : CacheVal (towerA3SM specL14 3 cA1_3_87_1.val cA2_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_87_1 : CacheVal (towerA4 specL14 3 cA2_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_87_1 : CacheVal (towerA5 specL14 3 cA2_3_87_1.val cA3_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_87_1 : CacheVal (towerA6 specL14 3 cA3_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_87_1 : CacheVal (towerA7 specL14 3 cA3_3_87_1.val cA4_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_87_1 : Tower7SM := ⟨cA1_3_87_1.val, cA2_3_87_1.val, cA3_3_87_1.val, cA4_3_87_1.val, cA5_3_87_1.val, cA6_3_87_1.val, cA7_3_87_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_87_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_87 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_87_1) (by decide +kernel)
    cA1_3_87_1 cA2_3_87_1 cA3_3_87_1 cA4_3_87_1 cA5_3_87_1 cA6_3_87_1 cA7_3_87_1
    rowsL14 [301690514, 363468202, 355708046, 270710670, 256767729, 271685744, 313324964, 291661893] tw_3_87_1 rfl (by decide +kernel)
end Task4791Bundle
