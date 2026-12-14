import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root04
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
noncomputable def envOrb_2_13_3 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_13 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_13_3) (by decide +kernel)
    rowsL3 [[133025751, 205720173, 198518714, 93726870, 118112285, 135441842, 148505700, 156151170], [103254646, 140380329, 126290124, 127793222, 141904686, 101325599, 122164606, 150507318], [75358828, 130957481, 135176271, 134527365, 166469800, 143064735, 112636565, 108927082]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_3) (by decide +kernel)
    rowsL6 [162030650, 168899491, 173525771, 270139941, 261889876, 358246726, 346284448, 213542890] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_23_2 : CacheVal (buildOrbitInputSM 3 23 16 h_3_23.word specL2 (indFn ind_23_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_23_2 : CacheVal (towerA2SM specL2 3 cA1_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_23_2 : CacheVal (towerA3SM specL2 3 cA1_3_23_2.val cA2_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_23_2 : CacheVal (towerA4 specL2 3 cA2_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_23_2 : CacheVal (towerA5 specL2 3 cA2_3_23_2.val cA3_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_23_2 : CacheVal (towerA6 specL2 3 cA3_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_23_2 : CacheVal (towerA7 specL2 3 cA3_3_23_2.val cA4_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_23_2 : CacheVal (buildTower7SM specL2 3 cA1_3_23_2.val) := mkTower7SMC cA1_3_23_2 cA2_3_23_2 cA3_3_23_2 cA4_3_23_2 cA5_3_23_2 cA6_3_23_2 cA7_3_23_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_23_2 : CacheVal (quadAtSM 3 cTw_3_23_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_23_2 : CacheVal (computeOrbitQuads 3 23 16 h_3_23.word specL2 (indFn ind_23_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_23_2 cTw_3_23_2
    [cR0_3_23_2.val] (by
      change _ = [quadAtSM 3 cTw_3_23_2.val 0]
      rw [cR0_3_23_2.eq])
noncomputable def dirOrb_3_23_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_23 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_23_2) (by decide +kernel) cQ_3_23_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_0 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_1 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_2 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_3 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_4 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_29_2_5 : CacheVal (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_29_2 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 3 29 16 (orbitRowsP 3 29 16 h_3_29.word) specL7 (indFn ind_29_2))) :=
  consLP cA1c_3_29_2_0 (consLP cA1c_3_29_2_1 (consLP cA1c_3_29_2_2 (consLP cA1c_3_29_2_3 (consLP cA1c_3_29_2_4 (consLP cA1c_3_29_2_5 (nilLP _))))))
noncomputable def cA1_3_29_2 : CacheVal (buildOrbitInputSM 3 29 16 h_3_29.word specL7 (indFn ind_29_2)) :=
  a1CacheW (by decide) cA1s_3_29_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_29_2 : CacheVal (towerA2SM specL7 3 cA1_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_29_2 : CacheVal (towerA3SM specL7 3 cA1_3_29_2.val cA2_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_29_2 : CacheVal (towerA4 specL7 3 cA2_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_29_2 : CacheVal (towerA5 specL7 3 cA2_3_29_2.val cA3_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_29_2 : CacheVal (towerA6 specL7 3 cA3_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_29_2 : CacheVal (towerA7 specL7 3 cA3_3_29_2.val cA4_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_29_2 : Tower7SM := ⟨cA1_3_29_2.val, cA2_3_29_2.val, cA3_3_29_2.val, cA4_3_29_2.val, cA5_3_29_2.val, cA6_3_29_2.val, cA7_3_29_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_29 (by decide) (by decide) specL7 valid_L7 7 (indFn ind_29_2) (by decide +kernel)
    cA1_3_29_2 cA2_3_29_2 cA3_3_29_2 cA4_3_29_2 cA5_3_29_2 cA6_3_29_2 cA7_3_29_2
    rowsL7 [214403778, 185803767, 201216935, 214408895, 223028408, 238069145, 217527010, 212348401] tw_3_29_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_29 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_29_4) (by decide +kernel)
    rowsL2 [43827160, 49147725, 68394089, 68660003, 78968172, 52272925, 50084593, 46528273] (by decide +kernel)
end Task4791Bundle
