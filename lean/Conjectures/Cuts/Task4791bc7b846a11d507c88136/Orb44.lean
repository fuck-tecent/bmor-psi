import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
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
noncomputable def cA1_1_3_0 : CacheVal (buildOrbitInputSM 1 3 16 h_1_3.word specL2 (indFn ind_3_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_3_0 : CacheVal (towerA2SM specL2 1 cA1_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_3_0 : CacheVal (towerA3SM specL2 1 cA1_1_3_0.val cA2_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_3_0 : CacheVal (towerA4 specL2 1 cA2_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_3_0 : CacheVal (towerA5 specL2 1 cA2_1_3_0.val cA3_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_3_0 : CacheVal (towerA6 specL2 1 cA3_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_3_0 : CacheVal (towerA7 specL2 1 cA3_1_3_0.val cA4_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_3_0 : CacheVal (buildTower7SM specL2 1 cA1_1_3_0.val) := mkTower7SMC cA1_1_3_0 cA2_1_3_0 cA3_1_3_0 cA4_1_3_0 cA5_1_3_0 cA6_1_3_0 cA7_1_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_3_0 : CacheVal (quadAtSM 1 cTw_1_3_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_3_0 : CacheVal (computeOrbitQuads 1 3 16 h_1_3.word specL2 (indFn ind_3_0)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_3_0 cTw_1_3_0
    [cR0_1_3_0.val] (by
      change _ = [quadAtSM 1 cTw_1_3_0.val 0]
      rw [cR0_1_3_0.eq])
noncomputable def dirOrb_1_3_0 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_3 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_3_0) (by decide +kernel) cQ_1_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_3_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_1_3_0 rowsL2 [121883306, 102296490, 89669711, 125462895, 106844985, 161852950, 125856883, 135823044] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_15_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_15 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_15_0) (by decide +kernel)
    rowsL4 [338628361, 270855105, 225821897, 310219602, 236840657, 375074351, 292589081, 250419464] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_15_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [203848956, 257302285, 202561629, 169010626, 156108539, 202506898, 204187050, 151332498] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_0 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_1 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_2 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_3 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_4 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_5 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_6 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_0_7 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_77_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL30 (indFn ind_77_0))) :=
  consLP cA1c_3_77_0_0 (consLP cA1c_3_77_0_1 (consLP cA1c_3_77_0_2 (consLP cA1c_3_77_0_3 (consLP cA1c_3_77_0_4 (consLP cA1c_3_77_0_5 (consLP cA1c_3_77_0_6 (consLP cA1c_3_77_0_7 (nilLP _))))))))
noncomputable def cA1_3_77_0 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL30 (indFn ind_77_0)) :=
  a1CacheW (by decide) cA1s_3_77_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_0 : CacheVal (towerA2SM specL30 3 cA1_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_0 : CacheVal (towerA3SM specL30 3 cA1_3_77_0.val cA2_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_0 : CacheVal (towerA4 specL30 3 cA2_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_0 : CacheVal (towerA5 specL30 3 cA2_3_77_0.val cA3_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_0 : CacheVal (towerA6 specL30 3 cA3_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_0 : CacheVal (towerA7 specL30 3 cA3_3_77_0.val cA4_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_0 : Tower7SM := ⟨cA1_3_77_0.val, cA2_3_77_0.val, cA3_3_77_0.val, cA4_3_77_0.val, cA5_3_77_0.val, cA6_3_77_0.val, cA7_3_77_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_77_0) (by decide +kernel)
    cA1_3_77_0 cA2_3_77_0 cA3_3_77_0 cA4_3_77_0 cA5_3_77_0 cA6_3_77_0 cA7_3_77_0
    rowsL30 [314708996, 271425644, 270108267, 293859990, 295520502, 313022093, 315307562, 299642978] tw_3_77_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_2_0 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL12 (indFn ind_95_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_2_1 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL12 (indFn ind_95_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_2_2 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL12 (indFn ind_95_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_2_3 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL12 (indFn ind_95_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_95_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL12 (indFn ind_95_2))) :=
  consLP cA1c_3_95_2_0 (consLP cA1c_3_95_2_1 (consLP cA1c_3_95_2_2 (consLP cA1c_3_95_2_3 (nilLP _))))
noncomputable def cA1_3_95_2 : CacheVal (buildOrbitInputSM 3 95 8 h_3_95.word specL12 (indFn ind_95_2)) :=
  a1CacheW (by decide) cA1s_3_95_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_95_2 : CacheVal (towerA2SM specL12 3 cA1_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_95_2 : CacheVal (towerA3SM specL12 3 cA1_3_95_2.val cA2_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_95_2 : CacheVal (towerA4 specL12 3 cA2_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_95_2 : CacheVal (towerA5 specL12 3 cA2_3_95_2.val cA3_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_95_2 : CacheVal (towerA6 specL12 3 cA3_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_95_2 : CacheVal (towerA7 specL12 3 cA3_3_95_2.val cA4_3_95_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_95_2 : Tower7SM := ⟨cA1_3_95_2.val, cA2_3_95_2.val, cA3_3_95_2.val, cA4_3_95_2.val, cA5_3_95_2.val, cA6_3_95_2.val, cA7_3_95_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_95_2_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_95_2 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_95_2_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_95_2 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_95_2_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_95_2 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_95_2_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_95_2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_95_2 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_95_2)) :=
  consLP cQm_3_95_2_0 (consLP cQm_3_95_2_1 (consLP cQm_3_95_2_2 (consLP cQm_3_95_2_3 (nilLP _))))
def rc_3_95_2_0 : List (List ℤ) := [rowsL12.getD 0 [], rowsL12.getD 1 [], rowsL12.getD 2 [], rowsL12.getD 3 [], rowsL12.getD 4 [], rowsL12.getD 5 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_95_2_0 : chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_95_2.val rc_3_95_2_0 [188678509, 175649653, 161482969, 181275115, 166436911, 215939960, 186267655, 185985590] = true := by decide +kernel
private def _sq_3_95_2_0 : PLift (chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_95_2.val rc_3_95_2_0 [188678509, 175649653, 161482969, 181275115, 166436911, 215939960, 186267655, 185985590] = true) := ⟨pq_3_95_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_95 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_95_2) (by decide +kernel)
    cA1_3_95_2 cA2_3_95_2 cA3_3_95_2 cA4_3_95_2 cA5_3_95_2 cA6_3_95_2 cA7_3_95_2
    rowsL12 [188678509, 175649653, 161482969, 181275115, 166436911, 215939960, 186267655, 185985590] tw_3_95_2 rfl (chkRowsP_sound (by decide) cQms_3_95_2 (by decide) (by decide +kernel)
      pq_3_95_2_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_7 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_95_7) (by decide +kernel)
    rowsL6 [153801495, 213281163, 198639829, 154758587, 174636837, 182847649, 166738841, 120416874] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_0 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_1 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_2 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_3 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_4 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_5 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_6 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_0_7 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_99_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL30 (indFn ind_99_0))) :=
  consLP cA1c_3_99_0_0 (consLP cA1c_3_99_0_1 (consLP cA1c_3_99_0_2 (consLP cA1c_3_99_0_3 (consLP cA1c_3_99_0_4 (consLP cA1c_3_99_0_5 (consLP cA1c_3_99_0_6 (consLP cA1c_3_99_0_7 (nilLP _))))))))
noncomputable def cA1_3_99_0 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL30 (indFn ind_99_0)) :=
  a1CacheW (by decide) cA1s_3_99_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_0 : CacheVal (towerA2SM specL30 3 cA1_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_0 : CacheVal (towerA3SM specL30 3 cA1_3_99_0.val cA2_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_0 : CacheVal (towerA4 specL30 3 cA2_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_0 : CacheVal (towerA5 specL30 3 cA2_3_99_0.val cA3_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_0 : CacheVal (towerA6 specL30 3 cA3_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_0 : CacheVal (towerA7 specL30 3 cA3_3_99_0.val cA4_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_0 : Tower7SM := ⟨cA1_3_99_0.val, cA2_3_99_0.val, cA3_3_99_0.val, cA4_3_99_0.val, cA5_3_99_0.val, cA6_3_99_0.val, cA7_3_99_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_99_0) (by decide +kernel)
    cA1_3_99_0 cA2_3_99_0 cA3_3_99_0 cA4_3_99_0 cA5_3_99_0 cA6_3_99_0 cA7_3_99_0
    rowsL30 [380496084, 357434977, 263286500, 266459590, 297857481, 342971560, 337386152, 304777913] tw_3_99_0 rfl (by decide +kernel)
end Task4791Bundle
