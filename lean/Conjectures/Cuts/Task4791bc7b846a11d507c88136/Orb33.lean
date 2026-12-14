import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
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
noncomputable def envOrb_0_15_1 : EnvOrbit 0 :=
  mkEnvOrbitUniformMod h_0_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [386086655, 515468060, 397407850, 323081762, 283493062, 378055846, 392398063, 383753938] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_39_0_0 : CacheVal (orbitCoordP 2 39 8 (orbitRowsP 2 39 8 h_2_39.word) specL12 (indFn ind_39_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_39_0_1 : CacheVal (orbitCoordP 2 39 8 (orbitRowsP 2 39 8 h_2_39.word) specL12 (indFn ind_39_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_39_0_2 : CacheVal (orbitCoordP 2 39 8 (orbitRowsP 2 39 8 h_2_39.word) specL12 (indFn ind_39_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_39_0_3 : CacheVal (orbitCoordP 2 39 8 (orbitRowsP 2 39 8 h_2_39.word) specL12 (indFn ind_39_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_39_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 39 8 (orbitRowsP 2 39 8 h_2_39.word) specL12 (indFn ind_39_0))) :=
  consLP cA1c_2_39_0_0 (consLP cA1c_2_39_0_1 (consLP cA1c_2_39_0_2 (consLP cA1c_2_39_0_3 (nilLP _))))
noncomputable def cA1_2_39_0 : CacheVal (buildOrbitInputSM 2 39 8 h_2_39.word specL12 (indFn ind_39_0)) :=
  a1CacheW (by decide) cA1s_2_39_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_39_0 : CacheVal (towerA2SM specL12 2 cA1_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_39_0 : CacheVal (towerA3SM specL12 2 cA1_2_39_0.val cA2_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_39_0 : CacheVal (towerA4 specL12 2 cA2_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_39_0 : CacheVal (towerA5 specL12 2 cA2_2_39_0.val cA3_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_39_0 : CacheVal (towerA6 specL12 2 cA3_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_39_0 : CacheVal (towerA7 specL12 2 cA3_2_39_0.val cA4_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_39_0 : Tower7SM := ⟨cA1_2_39_0.val, cA2_2_39_0.val, cA3_2_39_0.val, cA4_2_39_0.val, cA5_2_39_0.val, cA6_2_39_0.val, cA7_2_39_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_0 : EnvOrbit 2 :=
  mkEnvOrbitFromTwMod h_2_39 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_39_0) (by decide +kernel)
    cA1_2_39_0 cA2_2_39_0 cA3_2_39_0 cA4_2_39_0 cA5_2_39_0 cA6_2_39_0 cA7_2_39_0
    rowsL12 [[272245140, 272297559, 169927521, 285948042, 236213801, 308205616, 322201970, 281610848], [150484906, 272661660, 232200137, 266607405, 176840780, 172699115, 268529829, 268948316], [233756028, 292491115, 211526347, 208204584, 182273300, 162902507, 166265529, 282059338], [137313659, 177026041, 272406436, 289899069, 170544013, 206750163, 186677152, 211771728], [299213109, 358088344, 233876752, 191869761, 181510383, 347220297, 355707557, 194521753], [121814958, 273885828, 170785363, 177433319, 195406848, 137220514, 369996119, 324383414]] tw_2_39_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_1 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_39_1) (by decide +kernel)
    rowsL6 [[231700916, 149790848, 112933247, 173449331, 181439659, 123635187, 140956063, 160319071], [170969701, 172014487, 146322880, 120261706, 128951717, 215388651, 232631414, 246946452], [231850083, 251731140, 138058817, 184105989, 143981326, 163037223, 211064135, 219724404]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_0 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_1 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_2 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_3 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_4 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_2_5 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_49_2 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL14 (indFn ind_49_2))) :=
  consLP cA1c_2_49_2_0 (consLP cA1c_2_49_2_1 (consLP cA1c_2_49_2_2 (consLP cA1c_2_49_2_3 (consLP cA1c_2_49_2_4 (consLP cA1c_2_49_2_5 (nilLP _))))))
noncomputable def cA1_2_49_2 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL14 (indFn ind_49_2)) :=
  a1CacheW (by decide) cA1s_2_49_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_2 : CacheVal (towerA2SM specL14 2 cA1_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_2 : CacheVal (towerA3SM specL14 2 cA1_2_49_2.val cA2_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_2 : CacheVal (towerA4 specL14 2 cA2_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_2 : CacheVal (towerA5 specL14 2 cA2_2_49_2.val cA3_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_2 : CacheVal (towerA6 specL14 2 cA3_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_2 : CacheVal (towerA7 specL14 2 cA3_2_49_2.val cA4_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_2 : Tower7SM := ⟨cA1_2_49_2.val, cA2_2_49_2.val, cA3_2_49_2.val, cA4_2_49_2.val, cA5_2_49_2.val, cA6_2_49_2.val, cA7_2_49_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_49_2) (by decide +kernel)
    cA1_2_49_2 cA2_2_49_2 cA3_2_49_2 cA4_2_49_2 cA5_2_49_2 cA6_2_49_2 cA7_2_49_2
    rowsL14 [612273138, 717141206, 661423884, 695539684, 532127193, 437983581, 594762114, 580641070] tw_2_49_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_6) (by decide +kernel)
    rowsL6 [125848538, 144932461, 81416690, 99132615, 94686615, 149119617, 140769595, 107994897] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_16_0 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_16) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_16_1 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_16) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_16_2 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_16) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_16_3 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_16) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_91_16 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_16))) :=
  consLP cA1c_3_91_16_0 (consLP cA1c_3_91_16_1 (consLP cA1c_3_91_16_2 (consLP cA1c_3_91_16_3 (nilLP _))))
noncomputable def cA1_3_91_16 : CacheVal (buildOrbitInputSM 3 91 8 h_3_91.word specL12 (indFn ind_91_16)) :=
  a1CacheW (by decide) cA1s_3_91_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_91_16 : CacheVal (towerA2SM specL12 3 cA1_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_91_16 : CacheVal (towerA3SM specL12 3 cA1_3_91_16.val cA2_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_91_16 : CacheVal (towerA4 specL12 3 cA2_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_91_16 : CacheVal (towerA5 specL12 3 cA2_3_91_16.val cA3_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_91_16 : CacheVal (towerA6 specL12 3 cA3_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_91_16 : CacheVal (towerA7 specL12 3 cA3_3_91_16.val cA4_3_91_16.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_91_16 : Tower7SM := ⟨cA1_3_91_16.val, cA2_3_91_16.val, cA3_3_91_16.val, cA4_3_91_16.val, cA5_3_91_16.val, cA6_3_91_16.val, cA7_3_91_16.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_16_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_16 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_16_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_16 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_16_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_16 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_16_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_16 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_91_16 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_91_16)) :=
  consLP cQm_3_91_16_0 (consLP cQm_3_91_16_1 (consLP cQm_3_91_16_2 (consLP cQm_3_91_16_3 (nilLP _))))
def rc_3_91_16_0 : List (List ℤ) := [rowsL12.getD 0 [], rowsL12.getD 1 [], rowsL12.getD 2 [], rowsL12.getD 3 [], rowsL12.getD 4 [], rowsL12.getD 5 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_91_16_0 : chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_16.val rc_3_91_16_0 [169943991, 213039155, 212018999, 232262410, 179740989, 158699070, 235963122, 143376948] = true := by decide +kernel
private def _sq_3_91_16_0 : PLift (chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_16.val rc_3_91_16_0 [169943991, 213039155, 212018999, 232262410, 179740989, 158699070, 235963122, 143376948] = true) := ⟨pq_3_91_16_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_16 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_16) (by decide +kernel)
    cA1_3_91_16 cA2_3_91_16 cA3_3_91_16 cA4_3_91_16 cA5_3_91_16 cA6_3_91_16 cA7_3_91_16
    rowsL12 [169943991, 213039155, 212018999, 232262410, 179740989, 158699070, 235963122, 143376948] tw_3_91_16 rfl (chkRowsP_sound (by decide) cQms_3_91_16 (by decide) (by decide +kernel)
      pq_3_91_16_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_17 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_17) (by decide +kernel)
    rowsL6 [101389908, 126078267, 136758459, 129249242, 111464253, 130093280, 125311214, 132844295] (by decide +kernel)
end Task4791Bundle
