import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim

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
noncomputable def envOrb_1_5_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel)
    rowsL4 [187601233, 232903838, 260110242, 191725213, 303645519, 191828504, 292917423, 224553579] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_11_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [144147439, 230603831, 156234148, 206377457, 220563887, 225472157, 226246807, 170889183] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_13_0_0 : CacheVal (orbitCoordP 2 13 16 (orbitRowsP 2 13 16 h_2_13.word) specL12 (indFn ind_13_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_13_0_1 : CacheVal (orbitCoordP 2 13 16 (orbitRowsP 2 13 16 h_2_13.word) specL12 (indFn ind_13_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_13_0_2 : CacheVal (orbitCoordP 2 13 16 (orbitRowsP 2 13 16 h_2_13.word) specL12 (indFn ind_13_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_13_0_3 : CacheVal (orbitCoordP 2 13 16 (orbitRowsP 2 13 16 h_2_13.word) specL12 (indFn ind_13_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_13_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 13 16 (orbitRowsP 2 13 16 h_2_13.word) specL12 (indFn ind_13_0))) :=
  consLP cA1c_2_13_0_0 (consLP cA1c_2_13_0_1 (consLP cA1c_2_13_0_2 (consLP cA1c_2_13_0_3 (nilLP _))))
noncomputable def cA1_2_13_0 : CacheVal (buildOrbitInputSM 2 13 16 h_2_13.word specL12 (indFn ind_13_0)) :=
  a1CacheW (by decide) cA1s_2_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_13_0 : CacheVal (towerA2SM specL12 2 cA1_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_13_0 : CacheVal (towerA3SM specL12 2 cA1_2_13_0.val cA2_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_13_0 : CacheVal (towerA4 specL12 2 cA2_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_13_0 : CacheVal (towerA5 specL12 2 cA2_2_13_0.val cA3_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_13_0 : CacheVal (towerA6 specL12 2 cA3_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_13_0 : CacheVal (towerA7 specL12 2 cA3_2_13_0.val cA4_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_13_0 : Tower7SM := ⟨cA1_2_13_0.val, cA2_2_13_0.val, cA3_2_13_0.val, cA4_2_13_0.val, cA5_2_13_0.val, cA6_2_13_0.val, cA7_2_13_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_0 : EnvOrbit 2 :=
  mkEnvOrbitFromTwMod h_2_13 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_13_0) (by decide +kernel)
    cA1_2_13_0 cA2_2_13_0 cA3_2_13_0 cA4_2_13_0 cA5_2_13_0 cA6_2_13_0 cA7_2_13_0
    rowsL12 [[261759876, 147469690, 233945945, 200675446, 159547781, 228148702, 258452517, 286310741], [210883916, 201383584, 176628770, 301744823, 300374280, 285676090, 139086614, 179994198], [159928363, 156294034, 195130455, 256723750, 271117910, 320322313, 160221234, 226657640], [248415279, 353294653, 227947700, 166791126, 214860290, 240648787, 238366380, 211892004], [262157962, 201459584, 190840125, 217900950, 268168508, 214063846, 233313104, 162949443], [231105693, 252502684, 156399901, 276189021, 258795947, 282771071, 187853402, 137934374]] tw_2_13_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_21_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_0) (by decide +kernel)
    rowsL6 [133375894, 154323301, 132094463, 135289101, 186987381, 164367030, 200190722, 174117555] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_6_0 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_6) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_6_1 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_6) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_6_2 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_6) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_6_3 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_6) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_77_6 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL10 (indFn ind_77_6))) :=
  consLP cA1c_3_77_6_0 (consLP cA1c_3_77_6_1 (consLP cA1c_3_77_6_2 (consLP cA1c_3_77_6_3 (nilLP _))))
noncomputable def cA1_3_77_6 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL10 (indFn ind_77_6)) :=
  a1CacheW (by decide) cA1s_3_77_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_6 : CacheVal (towerA2SM specL10 3 cA1_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_6 : CacheVal (towerA3SM specL10 3 cA1_3_77_6.val cA2_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_6 : CacheVal (towerA4 specL10 3 cA2_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_6 : CacheVal (towerA5 specL10 3 cA2_3_77_6.val cA3_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_6 : CacheVal (towerA6 specL10 3 cA3_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_6 : CacheVal (towerA7 specL10 3 cA3_3_77_6.val cA4_3_77_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_6 : Tower7SM := ⟨cA1_3_77_6.val, cA2_3_77_6.val, cA3_3_77_6.val, cA4_3_77_6.val, cA5_3_77_6.val, cA6_3_77_6.val, cA7_3_77_6.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_6_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_6 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_6_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_6 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_6_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_6 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_77_6_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_77_6 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_77_6 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_77_6)) :=
  consLP cQm_3_77_6_0 (consLP cQm_3_77_6_1 (consLP cQm_3_77_6_2 (consLP cQm_3_77_6_3 (nilLP _))))
def rc_3_77_6_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_77_6_0 : chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_77_6.val rc_3_77_6_0 [200994818, 151443070, 213228989, 211298864, 144413754, 163410517, 157118046, 171418396] = true := by decide +kernel
private def _sq_3_77_6_0 : PLift (chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_77_6.val rc_3_77_6_0 [200994818, 151443070, 213228989, 211298864, 144413754, 163410517, 157118046, 171418396] = true) := ⟨pq_3_77_6_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_77_6) (by decide +kernel)
    cA1_3_77_6 cA2_3_77_6 cA3_3_77_6 cA4_3_77_6 cA5_3_77_6 cA6_3_77_6 cA7_3_77_6
    rowsL10 [200994818, 151443070, 213228989, 211298864, 144413754, 163410517, 157118046, 171418396] tw_3_77_6 rfl (chkRowsP_sound (by decide) cQms_3_77_6 (by decide) (by decide +kernel)
      pq_3_77_6_0)
end Task4791Bundle
