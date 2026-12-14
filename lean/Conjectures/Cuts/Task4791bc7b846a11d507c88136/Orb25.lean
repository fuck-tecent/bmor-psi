import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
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
noncomputable def cA1c_1_33_0_0 : CacheVal (orbitCoordP 1 33 8 (orbitRowsP 1 33 8 h_1_33.word) specL10 (indFn ind_33_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_33_0_1 : CacheVal (orbitCoordP 1 33 8 (orbitRowsP 1 33 8 h_1_33.word) specL10 (indFn ind_33_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_33_0_2 : CacheVal (orbitCoordP 1 33 8 (orbitRowsP 1 33 8 h_1_33.word) specL10 (indFn ind_33_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_33_0_3 : CacheVal (orbitCoordP 1 33 8 (orbitRowsP 1 33 8 h_1_33.word) specL10 (indFn ind_33_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_33_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 1 33 8 (orbitRowsP 1 33 8 h_1_33.word) specL10 (indFn ind_33_0))) :=
  consLP cA1c_1_33_0_0 (consLP cA1c_1_33_0_1 (consLP cA1c_1_33_0_2 (consLP cA1c_1_33_0_3 (nilLP _))))
noncomputable def cA1_1_33_0 : CacheVal (buildOrbitInputSM 1 33 8 h_1_33.word specL10 (indFn ind_33_0)) :=
  a1CacheW (by decide) cA1s_1_33_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_33_0 : CacheVal (towerA2SM specL10 1 cA1_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_33_0 : CacheVal (towerA3SM specL10 1 cA1_1_33_0.val cA2_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_33_0 : CacheVal (towerA4 specL10 1 cA2_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_33_0 : CacheVal (towerA5 specL10 1 cA2_1_33_0.val cA3_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_33_0 : CacheVal (towerA6 specL10 1 cA3_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_33_0 : CacheVal (towerA7 specL10 1 cA3_1_33_0.val cA4_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_33_0 : Tower7SM := ⟨cA1_1_33_0.val, cA2_1_33_0.val, cA3_1_33_0.val, cA4_1_33_0.val, cA5_1_33_0.val, cA6_1_33_0.val, cA7_1_33_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_33_0_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_33_0 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_33_0_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_33_0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_33_0_2 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_33_0 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_33_0_3 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_33_0 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_33_0 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 1 (mkModCtx 1) tw_1_33_0)) :=
  consLP cQm_1_33_0_0 (consLP cQm_1_33_0_1 (consLP cQm_1_33_0_2 (consLP cQm_1_33_0_3 (nilLP _))))
def rc_1_33_0_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_33_0_0 : chkRowsP 1 specL10.d (wbsModValOf 1) cQms_1_33_0.val rc_1_33_0_0 [556144554, 578312388, 433180808, 505729565, 594096388, 628302393, 545546730, 674925972] = true := by decide +kernel
private def _sq_1_33_0_0 : PLift (chkRowsP 1 specL10.d (wbsModValOf 1) cQms_1_33_0.val rc_1_33_0_0 [556144554, 578312388, 433180808, 505729565, 594096388, 628302393, 545546730, 674925972] = true) := ⟨pq_1_33_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_33_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_33 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_33_0) (by decide +kernel)
    cA1_1_33_0 cA2_1_33_0 cA3_1_33_0 cA4_1_33_0 cA5_1_33_0 cA6_1_33_0 cA7_1_33_0
    rowsL10 [556144554, 578312388, 433180808, 505729565, 594096388, 628302393, 545546730, 674925972] tw_1_33_0 rfl (chkRowsP_sound (by decide) cQms_1_33_0 (by decide) (by decide +kernel)
      pq_1_33_0_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_33_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_33 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_33_2) (by decide +kernel)
    rowsL2 [144358779, 151141255, 159416104, 196959330, 197875905, 200307553, 300387307, 300569622] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_9_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel)
    rowsL3 [179135184, 135285309, 121547403, 116295628, 116702977, 171395556, 143412835, 139506475] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_0) (by decide +kernel)
    rowsL6 [275603538, 287013087, 159181266, 162678857, 279871540, 209344504, 231992780, 216411277] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_7_2) (by decide +kernel)
    rowsL2 [25005702, 39296182, 48121249, 39936516, 58953469, 46182906, 49823254, 43604413] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_0 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_1 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_2 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_3 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_4 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_27_0_5 : CacheVal (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_27_0 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 3 27 16 (orbitRowsP 3 27 16 h_3_27.word) specL18 (indFn ind_27_0))) :=
  consLP cA1c_3_27_0_0 (consLP cA1c_3_27_0_1 (consLP cA1c_3_27_0_2 (consLP cA1c_3_27_0_3 (consLP cA1c_3_27_0_4 (consLP cA1c_3_27_0_5 (nilLP _))))))
noncomputable def cA1_3_27_0 : CacheVal (buildOrbitInputSM 3 27 16 h_3_27.word specL18 (indFn ind_27_0)) :=
  a1CacheW (by decide) cA1s_3_27_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_27_0 : CacheVal (towerA2SM specL18 3 cA1_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_27_0 : CacheVal (towerA3SM specL18 3 cA1_3_27_0.val cA2_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_27_0 : CacheVal (towerA4 specL18 3 cA2_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_27_0 : CacheVal (towerA5 specL18 3 cA2_3_27_0.val cA3_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_27_0 : CacheVal (towerA6 specL18 3 cA3_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_27_0 : CacheVal (towerA7 specL18 3 cA3_3_27_0.val cA4_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_27_0 : Tower7SM := ⟨cA1_3_27_0.val, cA2_3_27_0.val, cA3_3_27_0.val, cA4_3_27_0.val, cA5_3_27_0.val, cA6_3_27_0.val, cA7_3_27_0.val⟩
def th_3_27_0 : List ℕ := [224897332, 330728472, 325103912, 259629196, 215690482, 193171981, 227668320, 269804661]
def blk_3_27_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_27_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_27_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_27_0 : List (List ℕ × List (List ℤ)) := [blk_3_27_0_0, blk_3_27_0_1, blk_3_27_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_0.1 blk_3_27_0_0.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_0.1 blk_3_27_0_0.2 th_3_27_0 = true) := ⟨p_3_27_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_1.1 blk_3_27_0_1.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_1.1 blk_3_27_0_1.2 th_3_27_0 = true) := ⟨p_3_27_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_2.1 blk_3_27_0_2.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_2.1 blk_3_27_0_2.2 th_3_27_0 = true) := ⟨p_3_27_0_2⟩
noncomputable def envOrb_3_27_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_27 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_27_0) (by decide +kernel)
    cA1_3_27_0 cA2_3_27_0 cA3_3_27_0 cA4_3_27_0 cA5_3_27_0 cA6_3_27_0 cA7_3_27_0
    rowsL18 th_3_27_0 blks_3_27_0 rfl (by decide +kernel) tw_3_27_0 rfl (by
      intro blk hblk
      simp only [blks_3_27_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_27_0_0
      · exact p_3_27_0_1
      · exact p_3_27_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_4_0 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL5 (indFn ind_31_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_4_1 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL5 (indFn ind_31_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_4_2 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL5 (indFn ind_31_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_4_3 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL5 (indFn ind_31_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_31_4 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL5 (indFn ind_31_4))) :=
  consLP cA1c_3_31_4_0 (consLP cA1c_3_31_4_1 (consLP cA1c_3_31_4_2 (consLP cA1c_3_31_4_3 (nilLP _))))
noncomputable def cA1_3_31_4 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL5 (indFn ind_31_4)) :=
  a1CacheW (by decide) cA1s_3_31_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_4 : CacheVal (towerA2SM specL5 3 cA1_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_4 : CacheVal (towerA3SM specL5 3 cA1_3_31_4.val cA2_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_4 : CacheVal (towerA4 specL5 3 cA2_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_4 : CacheVal (towerA5 specL5 3 cA2_3_31_4.val cA3_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_4 : CacheVal (towerA6 specL5 3 cA3_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_4 : CacheVal (towerA7 specL5 3 cA3_3_31_4.val cA4_3_31_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_4 : Tower7SM := ⟨cA1_3_31_4.val, cA2_3_31_4.val, cA3_3_31_4.val, cA4_3_31_4.val, cA5_3_31_4.val, cA6_3_31_4.val, cA7_3_31_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_4_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_4 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_4_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_4 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_4_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_4 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_31_4_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_31_4 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_31_4 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_31_4)) :=
  consLP cQm_3_31_4_0 (consLP cQm_3_31_4_1 (consLP cQm_3_31_4_2 (consLP cQm_3_31_4_3 (nilLP _))))
def rc_3_31_4_0 : List (List ℤ) := [rowsL5.getD 0 [], rowsL5.getD 1 [], rowsL5.getD 2 [], rowsL5.getD 3 [], rowsL5.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_31_4_0 : chkRowsP 3 specL5.d (wbsModValOf 3) cQms_3_31_4.val rc_3_31_4_0 [116850069, 152178933, 150183205, 150169003, 154413017, 165115862, 158805535, 151706818] = true := by decide +kernel
private def _sq_3_31_4_0 : PLift (chkRowsP 3 specL5.d (wbsModValOf 3) cQms_3_31_4.val rc_3_31_4_0 [116850069, 152178933, 150183205, 150169003, 154413017, 165115862, 158805535, 151706818] = true) := ⟨pq_3_31_4_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_31_4) (by decide +kernel)
    cA1_3_31_4 cA2_3_31_4 cA3_3_31_4 cA4_3_31_4 cA5_3_31_4 cA6_3_31_4 cA7_3_31_4
    rowsL5 [116850069, 152178933, 150183205, 150169003, 154413017, 165115862, 158805535, 151706818] tw_3_31_4 rfl (chkRowsP_sound (by decide) cQms_3_31_4 (by decide) (by decide +kernel)
      pq_3_31_4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_31_6) (by decide +kernel)
    rowsL2 [69198675, 63421886, 52189514, 55287055, 72941553, 66721480, 82037795, 76220727] (by decide +kernel)
end Task4791Bundle
