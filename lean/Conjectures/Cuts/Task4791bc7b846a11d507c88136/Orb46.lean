import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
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
noncomputable def cA1c_1_21_1_0 : CacheVal (orbitCoordP 1 21 8 (orbitRowsP 1 21 8 h_1_21.word) specL6 (indFn ind_21_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_21_1_1 : CacheVal (orbitCoordP 1 21 8 (orbitRowsP 1 21 8 h_1_21.word) specL6 (indFn ind_21_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_21_1 : CacheVal ([0, 1].map (orbitCoordP 1 21 8 (orbitRowsP 1 21 8 h_1_21.word) specL6 (indFn ind_21_1))) :=
  consLP cA1c_1_21_1_0 (consLP cA1c_1_21_1_1 (nilLP _))
noncomputable def cA1_1_21_1 : CacheVal (buildOrbitInputSM 1 21 8 h_1_21.word specL6 (indFn ind_21_1)) :=
  a1CacheW (by decide) cA1s_1_21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_21_1 : CacheVal (towerA2SM specL6 1 cA1_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_21_1 : CacheVal (towerA3SM specL6 1 cA1_1_21_1.val cA2_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_21_1 : CacheVal (towerA4 specL6 1 cA2_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_21_1 : CacheVal (towerA5 specL6 1 cA2_1_21_1.val cA3_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_21_1 : CacheVal (towerA6 specL6 1 cA3_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_21_1 : CacheVal (towerA7 specL6 1 cA3_1_21_1.val cA4_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_21_1 : CacheVal (buildTower7SM specL6 1 cA1_1_21_1.val) := mkTower7SMC cA1_1_21_1 cA2_1_21_1 cA3_1_21_1 cA4_1_21_1 cA5_1_21_1 cA6_1_21_1 cA7_1_21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_21_1 : CacheVal (quadAtSM 1 cTw_1_21_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_21_1 : CacheVal (quadAtSM 1 cTw_1_21_1.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_21_1 : CacheVal (computeOrbitQuads 1 21 8 h_1_21.word specL6 (indFn ind_21_1)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_1_21_1 cTw_1_21_1
    [cR0_1_21_1.val, cR1_1_21_1.val] (by
      change _ = [quadAtSM 1 cTw_1_21_1.val 0, quadAtSM 1 cTw_1_21_1.val 1]
      rw [cR0_1_21_1.eq, cR1_1_21_1.eq])
noncomputable def dirOrb_1_21_1 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_1) (by decide +kernel) cQ_1_21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_21_2 : CacheVal (buildOrbitInputSM 1 21 8 h_1_21.word specL2 (indFn ind_21_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_21_2 : CacheVal (towerA2SM specL2 1 cA1_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_21_2 : CacheVal (towerA3SM specL2 1 cA1_1_21_2.val cA2_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_21_2 : CacheVal (towerA4 specL2 1 cA2_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_21_2 : CacheVal (towerA5 specL2 1 cA2_1_21_2.val cA3_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_21_2 : CacheVal (towerA6 specL2 1 cA3_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_21_2 : CacheVal (towerA7 specL2 1 cA3_1_21_2.val cA4_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_21_2 : CacheVal (buildTower7SM specL2 1 cA1_1_21_2.val) := mkTower7SMC cA1_1_21_2 cA2_1_21_2 cA3_1_21_2 cA4_1_21_2 cA5_1_21_2 cA6_1_21_2 cA7_1_21_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_21_2 : CacheVal (quadAtSM 1 cTw_1_21_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_21_2 : CacheVal (computeOrbitQuads 1 21 8 h_1_21.word specL2 (indFn ind_21_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_21_2 cTw_1_21_2
    [cR0_1_21_2.val] (by
      change _ = [quadAtSM 1 cTw_1_21_2.val 0]
      rw [cR0_1_21_2.eq])
noncomputable def dirOrb_1_21_2 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_21 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_21_2) (by decide +kernel) cQ_1_21_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_5_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel)
    rowsL4 [96905336, 121461644, 133681255, 105656463, 153008796, 101027729, 151453298, 124126320] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_4_0 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL6 (indFn ind_35_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_35_4_1 : CacheVal (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL6 (indFn ind_35_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_35_4 : CacheVal ([0, 1].map (orbitCoordP 2 35 16 (orbitRowsP 2 35 16 h_2_35.word) specL6 (indFn ind_35_4))) :=
  consLP cA1c_2_35_4_0 (consLP cA1c_2_35_4_1 (nilLP _))
noncomputable def cA1_2_35_4 : CacheVal (buildOrbitInputSM 2 35 16 h_2_35.word specL6 (indFn ind_35_4)) :=
  a1CacheW (by decide) cA1s_2_35_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_35_4 : CacheVal (towerA2SM specL6 2 cA1_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_35_4 : CacheVal (towerA3SM specL6 2 cA1_2_35_4.val cA2_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_35_4 : CacheVal (towerA4 specL6 2 cA2_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_35_4 : CacheVal (towerA5 specL6 2 cA2_2_35_4.val cA3_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_35_4 : CacheVal (towerA6 specL6 2 cA3_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_35_4 : CacheVal (towerA7 specL6 2 cA3_2_35_4.val cA4_2_35_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_35_4 : Tower7SM := ⟨cA1_2_35_4.val, cA2_2_35_4.val, cA3_2_35_4.val, cA4_2_35_4.val, cA5_2_35_4.val, cA6_2_35_4.val, cA7_2_35_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_35_4_0 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_35_4 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_35_4_1 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_35_4 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_2_35_4 : CacheVal ([0, 1].map (quadAtModWith 2 (mkModCtx 2) tw_2_35_4)) :=
  consLP cQm_2_35_4_0 (consLP cQm_2_35_4_1 (nilLP _))
def rc_2_35_4_0 : List (List ℤ) := [rowsL6.getD 0 [], rowsL6.getD 1 [], rowsL6.getD 2 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_35_4_0 : chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_35_4.val rc_2_35_4_0 [129245412, 146522546, 151828879, 197937050, 149588314, 267203220, 228842236, 177499408] = true := by decide +kernel
private def _sq_2_35_4_0 : PLift (chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_35_4.val rc_2_35_4_0 [129245412, 146522546, 151828879, 197937050, 149588314, 267203220, 228842236, 177499408] = true) := ⟨pq_2_35_4_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_35_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_35 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_35_4) (by decide +kernel)
    cA1_2_35_4 cA2_2_35_4 cA3_2_35_4 cA4_2_35_4 cA5_2_35_4 cA6_2_35_4 cA7_2_35_4
    rowsL6 [129245412, 146522546, 151828879, 197937050, 149588314, 267203220, 228842236, 177499408] tw_2_35_4 rfl (chkRowsP_sound (by decide) cQms_2_35_4 (by decide) (by decide +kernel)
      pq_2_35_4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_0 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_1 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_2 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_3 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_4 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_5 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_6 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_3_7 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_77_3 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_3))) :=
  consLP cA1c_3_77_3_0 (consLP cA1c_3_77_3_1 (consLP cA1c_3_77_3_2 (consLP cA1c_3_77_3_3 (consLP cA1c_3_77_3_4 (consLP cA1c_3_77_3_5 (consLP cA1c_3_77_3_6 (consLP cA1c_3_77_3_7 (nilLP _))))))))
noncomputable def cA1_3_77_3 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL30 (indFn ind_77_3)) :=
  a1CacheW (by decide) cA1s_3_77_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_3 : CacheVal (towerA2SM specL30 3 cA1_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_3 : CacheVal (towerA3SM specL30 3 cA1_3_77_3.val cA2_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_3 : CacheVal (towerA4 specL30 3 cA2_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_3 : CacheVal (towerA5 specL30 3 cA2_3_77_3.val cA3_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_3 : CacheVal (towerA6 specL30 3 cA3_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_3 : CacheVal (towerA7 specL30 3 cA3_3_77_3.val cA4_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_3 : Tower7SM := ⟨cA1_3_77_3.val, cA2_3_77_3.val, cA3_3_77_3.val, cA4_3_77_3.val, cA5_3_77_3.val, cA6_3_77_3.val, cA7_3_77_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_77_3) (by decide +kernel)
    cA1_3_77_3 cA2_3_77_3 cA3_3_77_3 cA4_3_77_3 cA5_3_77_3 cA6_3_77_3 cA7_3_77_3
    rowsL30 [267087812, 325809617, 363971591, 375706641, 389040859, 352098044, 436577552, 478391818] tw_3_77_3 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_77_8) (by decide +kernel)
    rowsL2 [77619536, 104786849, 77951960, 53712263, 66003364, 64033078, 69253732, 99465321] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_99 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_99_2) (by decide +kernel)
    rowsL6 [151431559, 133486985, 143603184, 84330965, 88052029, 101667234, 121502310, 106284729] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_0 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_1 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_2 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_3 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_4 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_5 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_6 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_3_7 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_99_3 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_3))) :=
  consLP cA1c_3_99_3_0 (consLP cA1c_3_99_3_1 (consLP cA1c_3_99_3_2 (consLP cA1c_3_99_3_3 (consLP cA1c_3_99_3_4 (consLP cA1c_3_99_3_5 (consLP cA1c_3_99_3_6 (consLP cA1c_3_99_3_7 (nilLP _))))))))
noncomputable def cA1_3_99_3 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL30 (indFn ind_99_3)) :=
  a1CacheW (by decide) cA1s_3_99_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_3 : CacheVal (towerA2SM specL30 3 cA1_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_3 : CacheVal (towerA3SM specL30 3 cA1_3_99_3.val cA2_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_3 : CacheVal (towerA4 specL30 3 cA2_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_3 : CacheVal (towerA5 specL30 3 cA2_3_99_3.val cA3_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_3 : CacheVal (towerA6 specL30 3 cA3_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_3 : CacheVal (towerA7 specL30 3 cA3_3_99_3.val cA4_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_3 : Tower7SM := ⟨cA1_3_99_3.val, cA2_3_99_3.val, cA3_3_99_3.val, cA4_3_99_3.val, cA5_3_99_3.val, cA6_3_99_3.val, cA7_3_99_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_99_3) (by decide +kernel)
    cA1_3_99_3 cA2_3_99_3 cA3_3_99_3 cA4_3_99_3 cA5_3_99_3 cA6_3_99_3 cA7_3_99_3
    rowsL30 [404593385, 332476106, 344059444, 409356672, 422349774, 380634267, 338639977, 433656445] tw_3_99_3 rfl (by decide +kernel)
end Task4791Bundle
