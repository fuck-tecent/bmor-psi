import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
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
noncomputable def envOrb_1_9_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel)
    rowsL3 [345537212, 264662489, 233758448, 215235226, 222340418, 318422321, 273111604, 260980738] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_4_0 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_4_1 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_105_4 : CacheVal ([0, 1].map (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_4))) :=
  consLP cA1c_2_105_4_0 (consLP cA1c_2_105_4_1 (nilLP _))
noncomputable def cA1_2_105_4 : CacheVal (buildOrbitInputSM 2 105 8 h_2_105.word specL6 (indFn ind_105_4)) :=
  a1CacheW (by decide) cA1s_2_105_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_105_4 : CacheVal (towerA2SM specL6 2 cA1_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_105_4 : CacheVal (towerA3SM specL6 2 cA1_2_105_4.val cA2_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_105_4 : CacheVal (towerA4 specL6 2 cA2_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_105_4 : CacheVal (towerA5 specL6 2 cA2_2_105_4.val cA3_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_105_4 : CacheVal (towerA6 specL6 2 cA3_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_105_4 : CacheVal (towerA7 specL6 2 cA3_2_105_4.val cA4_2_105_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_105_4 : Tower7SM := ⟨cA1_2_105_4.val, cA2_2_105_4.val, cA3_2_105_4.val, cA4_2_105_4.val, cA5_2_105_4.val, cA6_2_105_4.val, cA7_2_105_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_105_4_0 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_105_4 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_105_4_1 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_105_4 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_2_105_4 : CacheVal ([0, 1].map (quadAtModWith 2 (mkModCtx 2) tw_2_105_4)) :=
  consLP cQm_2_105_4_0 (consLP cQm_2_105_4_1 (nilLP _))
def rc_2_105_4_0 : List (List ℤ) := [rowsL6.getD 0 [], rowsL6.getD 1 [], rowsL6.getD 2 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_105_4_0 : chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_105_4.val rc_2_105_4_0 [335230389, 391789414, 345563859, 365219179, 458331167, 393565545, 319025704, 154316389] = true := by decide +kernel
private def _sq_2_105_4_0 : PLift (chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_105_4.val rc_2_105_4_0 [335230389, 391789414, 345563859, 365219179, 458331167, 393565545, 319025704, 154316389] = true) := ⟨pq_2_105_4_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_105 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_105_4) (by decide +kernel)
    cA1_2_105_4 cA2_2_105_4 cA3_2_105_4 cA4_2_105_4 cA5_2_105_4 cA6_2_105_4 cA7_2_105_4
    rowsL6 [335230389, 391789414, 345563859, 365219179, 458331167, 393565545, 319025704, 154316389] tw_2_105_4 rfl (chkRowsP_sound (by decide) cQms_2_105_4 (by decide) (by decide +kernel)
      pq_2_105_4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_0 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_1 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_2 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_3 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_4 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_5 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_6 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_1_7 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_31_1 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL15 (indFn ind_31_1))) :=
  consLP cA1c_3_31_1_0 (consLP cA1c_3_31_1_1 (consLP cA1c_3_31_1_2 (consLP cA1c_3_31_1_3 (consLP cA1c_3_31_1_4 (consLP cA1c_3_31_1_5 (consLP cA1c_3_31_1_6 (consLP cA1c_3_31_1_7 (nilLP _))))))))
noncomputable def cA1_3_31_1 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL15 (indFn ind_31_1)) :=
  a1CacheW (by decide) cA1s_3_31_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_1 : CacheVal (towerA2SM specL15 3 cA1_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_1 : CacheVal (towerA3SM specL15 3 cA1_3_31_1.val cA2_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_1 : CacheVal (towerA4 specL15 3 cA2_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_1 : CacheVal (towerA5 specL15 3 cA2_3_31_1.val cA3_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_1 : CacheVal (towerA6 specL15 3 cA3_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_1 : CacheVal (towerA7 specL15 3 cA3_3_31_1.val cA4_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_1 : Tower7SM := ⟨cA1_3_31_1.val, cA2_3_31_1.val, cA3_3_31_1.val, cA4_3_31_1.val, cA5_3_31_1.val, cA6_3_31_1.val, cA7_3_31_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_31_1) (by decide +kernel)
    cA1_3_31_1 cA2_3_31_1 cA3_3_31_1 cA4_3_31_1 cA5_3_31_1 cA6_3_31_1 cA7_3_31_1
    rowsL15 [254392621, 243650834, 196215781, 245576458, 297824501, 320792016, 311145330, 266635782] tw_3_31_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_31_5) (by decide +kernel)
    rowsL3 [94918592, 125950191, 91837495, 87728196, 72484170, 72179358, 107428345, 97027647] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_0 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_1 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_2 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_3 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_4 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_5 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_6 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_1_7 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_93_1 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_1))) :=
  consLP cA1c_3_93_1_0 (consLP cA1c_3_93_1_1 (consLP cA1c_3_93_1_2 (consLP cA1c_3_93_1_3 (consLP cA1c_3_93_1_4 (consLP cA1c_3_93_1_5 (consLP cA1c_3_93_1_6 (consLP cA1c_3_93_1_7 (nilLP _))))))))
noncomputable def cA1_3_93_1 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL30 (indFn ind_93_1)) :=
  a1CacheW (by decide) cA1s_3_93_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_1 : CacheVal (towerA2SM specL30 3 cA1_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_1 : CacheVal (towerA3SM specL30 3 cA1_3_93_1.val cA2_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_1 : CacheVal (towerA4 specL30 3 cA2_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_1 : CacheVal (towerA5 specL30 3 cA2_3_93_1.val cA3_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_1 : CacheVal (towerA6 specL30 3 cA3_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_1 : CacheVal (towerA7 specL30 3 cA3_3_93_1.val cA4_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_1 : Tower7SM := ⟨cA1_3_93_1.val, cA2_3_93_1.val, cA3_3_93_1.val, cA4_3_93_1.val, cA5_3_93_1.val, cA6_3_93_1.val, cA7_3_93_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_93_1) (by decide +kernel)
    cA1_3_93_1 cA2_3_93_1 cA3_3_93_1 cA4_3_93_1 cA5_3_93_1 cA6_3_93_1 cA7_3_93_1
    rowsL30 [387450968, 331165184, 286291731, 330161275, 406316000, 417051152, 370790620, 318648928] tw_3_93_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_4_0 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_4_1 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_4_2 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_4_3 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_93_4 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_4))) :=
  consLP cA1c_3_93_4_0 (consLP cA1c_3_93_4_1 (consLP cA1c_3_93_4_2 (consLP cA1c_3_93_4_3 (nilLP _))))
noncomputable def cA1_3_93_4 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL10 (indFn ind_93_4)) :=
  a1CacheW (by decide) cA1s_3_93_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_4 : CacheVal (towerA2SM specL10 3 cA1_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_4 : CacheVal (towerA3SM specL10 3 cA1_3_93_4.val cA2_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_4 : CacheVal (towerA4 specL10 3 cA2_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_4 : CacheVal (towerA5 specL10 3 cA2_3_93_4.val cA3_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_4 : CacheVal (towerA6 specL10 3 cA3_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_4 : CacheVal (towerA7 specL10 3 cA3_3_93_4.val cA4_3_93_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_4 : Tower7SM := ⟨cA1_3_93_4.val, cA2_3_93_4.val, cA3_3_93_4.val, cA4_3_93_4.val, cA5_3_93_4.val, cA6_3_93_4.val, cA7_3_93_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_4_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_4 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_4_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_4 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_4_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_4 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_4_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_4 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_93_4 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_93_4)) :=
  consLP cQm_3_93_4_0 (consLP cQm_3_93_4_1 (consLP cQm_3_93_4_2 (consLP cQm_3_93_4_3 (nilLP _))))
def rc_3_93_4_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_93_4_0 : chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_93_4.val rc_3_93_4_0 [246396211, 211121157, 227405676, 209242268, 189853656, 201393699, 217369370, 290064175] = true := by decide +kernel
private def _sq_3_93_4_0 : PLift (chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_93_4.val rc_3_93_4_0 [246396211, 211121157, 227405676, 209242268, 189853656, 201393699, 217369370, 290064175] = true) := ⟨pq_3_93_4_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_93_4) (by decide +kernel)
    cA1_3_93_4 cA2_3_93_4 cA3_3_93_4 cA4_3_93_4 cA5_3_93_4 cA6_3_93_4 cA7_3_93_4
    rowsL10 [246396211, 211121157, 227405676, 209242268, 189853656, 201393699, 217369370, 290064175] tw_3_93_4 rfl (chkRowsP_sound (by decide) cQms_3_93_4 (by decide) (by decide +kernel)
      pq_3_93_4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_93_5) (by decide +kernel)
    rowsL6 [131640324, 104031988, 82275796, 121231168, 135878305, 160611932, 164196304, 152377619] (by decide +kernel)
end Task4791Bundle
