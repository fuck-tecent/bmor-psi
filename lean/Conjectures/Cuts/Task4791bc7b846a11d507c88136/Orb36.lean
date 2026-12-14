import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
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
noncomputable def envOrb_2_55_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_55 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_55_2) (by decide +kernel)
    rowsL4 [150466542, 175790923, 267086836, 248208204, 183257772, 276845525, 254832260, 164771410] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_55_4_0 : CacheVal (orbitCoordP 2 55 8 (orbitRowsP 2 55 8 h_2_55.word) specL10 (indFn ind_55_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_55_4_1 : CacheVal (orbitCoordP 2 55 8 (orbitRowsP 2 55 8 h_2_55.word) specL10 (indFn ind_55_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_55_4_2 : CacheVal (orbitCoordP 2 55 8 (orbitRowsP 2 55 8 h_2_55.word) specL10 (indFn ind_55_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_55_4_3 : CacheVal (orbitCoordP 2 55 8 (orbitRowsP 2 55 8 h_2_55.word) specL10 (indFn ind_55_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_55_4 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 55 8 (orbitRowsP 2 55 8 h_2_55.word) specL10 (indFn ind_55_4))) :=
  consLP cA1c_2_55_4_0 (consLP cA1c_2_55_4_1 (consLP cA1c_2_55_4_2 (consLP cA1c_2_55_4_3 (nilLP _))))
noncomputable def cA1_2_55_4 : CacheVal (buildOrbitInputSM 2 55 8 h_2_55.word specL10 (indFn ind_55_4)) :=
  a1CacheW (by decide) cA1s_2_55_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_55_4 : CacheVal (towerA2SM specL10 2 cA1_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_55_4 : CacheVal (towerA3SM specL10 2 cA1_2_55_4.val cA2_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_55_4 : CacheVal (towerA4 specL10 2 cA2_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_55_4 : CacheVal (towerA5 specL10 2 cA2_2_55_4.val cA3_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_55_4 : CacheVal (towerA6 specL10 2 cA3_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_55_4 : CacheVal (towerA7 specL10 2 cA3_2_55_4.val cA4_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_55_4 : Tower7SM := ⟨cA1_2_55_4.val, cA2_2_55_4.val, cA3_2_55_4.val, cA4_2_55_4.val, cA5_2_55_4.val, cA6_2_55_4.val, cA7_2_55_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_55 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_55_4) (by decide +kernel)
    cA1_2_55_4 cA2_2_55_4 cA3_2_55_4 cA4_2_55_4 cA5_2_55_4 cA6_2_55_4 cA7_2_55_4
    rowsL10 [323672366, 317906298, 206174511, 367096467, 306291280, 254979325, 244217737, 322258804] tw_2_55_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_55 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_55_5) (by decide +kernel)
    rowsL2 [138273885, 118974273, 110698233, 178103652, 186303185, 117994181, 148827551, 136908443] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_0 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_1 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_2 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_3 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_4 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_57_1_5 : CacheVal (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_57_1 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 2 57 8 (orbitRowsP 2 57 8 h_2_57.word) specL18 (indFn ind_57_1))) :=
  consLP cA1c_2_57_1_0 (consLP cA1c_2_57_1_1 (consLP cA1c_2_57_1_2 (consLP cA1c_2_57_1_3 (consLP cA1c_2_57_1_4 (consLP cA1c_2_57_1_5 (nilLP _))))))
noncomputable def cA1_2_57_1 : CacheVal (buildOrbitInputSM 2 57 8 h_2_57.word specL18 (indFn ind_57_1)) :=
  a1CacheW (by decide) cA1s_2_57_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_57_1 : CacheVal (towerA2SM specL18 2 cA1_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_57_1 : CacheVal (towerA3SM specL18 2 cA1_2_57_1.val cA2_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_57_1 : CacheVal (towerA4 specL18 2 cA2_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_57_1 : CacheVal (towerA5 specL18 2 cA2_2_57_1.val cA3_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_57_1 : CacheVal (towerA6 specL18 2 cA3_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_57_1 : CacheVal (towerA7 specL18 2 cA3_2_57_1.val cA4_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_57_1 : Tower7SM := ⟨cA1_2_57_1.val, cA2_2_57_1.val, cA3_2_57_1.val, cA4_2_57_1.val, cA5_2_57_1.val, cA6_2_57_1.val, cA7_2_57_1.val⟩
def th_2_57_1 : List ℕ := [502856241, 542829199, 554749553, 450666317, 613874978, 604166629, 619106966, 591214927]
def blk_2_57_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_2_57_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_2_57_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_2_57_1 : List (List ℕ × List (List ℤ)) := [blk_2_57_1_0, blk_2_57_1_1, blk_2_57_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_0.1 blk_2_57_1_0.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_0.1 blk_2_57_1_0.2 th_2_57_1 = true) := ⟨p_2_57_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_1.1 blk_2_57_1_1.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_1.1 blk_2_57_1_1.2 th_2_57_1 = true) := ⟨p_2_57_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_2.1 blk_2_57_1_2.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_2.1 blk_2_57_1_2.2 th_2_57_1 = true) := ⟨p_2_57_1_2⟩
noncomputable def envOrb_2_57_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_57 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_57_1) (by decide +kernel)
    cA1_2_57_1 cA2_2_57_1 cA3_2_57_1 cA4_2_57_1 cA5_2_57_1 cA6_2_57_1 cA7_2_57_1
    rowsL18 th_2_57_1 blks_2_57_1 rfl (by decide +kernel) tw_2_57_1 rfl (by
      intro blk hblk
      simp only [blks_2_57_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_57_1_0
      · exact p_2_57_1_1
      · exact p_2_57_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_13_0_0 : CacheVal (orbitCoordP 3 13 16 (orbitRowsP 3 13 16 h_3_13.word) specL12 (indFn ind_13_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_13_0_1 : CacheVal (orbitCoordP 3 13 16 (orbitRowsP 3 13 16 h_3_13.word) specL12 (indFn ind_13_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_13_0_2 : CacheVal (orbitCoordP 3 13 16 (orbitRowsP 3 13 16 h_3_13.word) specL12 (indFn ind_13_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_13_0_3 : CacheVal (orbitCoordP 3 13 16 (orbitRowsP 3 13 16 h_3_13.word) specL12 (indFn ind_13_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_13_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 13 16 (orbitRowsP 3 13 16 h_3_13.word) specL12 (indFn ind_13_0))) :=
  consLP cA1c_3_13_0_0 (consLP cA1c_3_13_0_1 (consLP cA1c_3_13_0_2 (consLP cA1c_3_13_0_3 (nilLP _))))
noncomputable def cA1_3_13_0 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL12 (indFn ind_13_0)) :=
  a1CacheW (by decide) cA1s_3_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_0 : CacheVal (towerA2SM specL12 3 cA1_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_0 : CacheVal (towerA3SM specL12 3 cA1_3_13_0.val cA2_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_0 : CacheVal (towerA4 specL12 3 cA2_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_0 : CacheVal (towerA5 specL12 3 cA2_3_13_0.val cA3_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_0 : CacheVal (towerA6 specL12 3 cA3_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_0 : CacheVal (towerA7 specL12 3 cA3_3_13_0.val cA4_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_0 : CacheVal (buildTower7SM specL12 3 cA1_3_13_0.val) := mkTower7SMC cA1_3_13_0 cA2_3_13_0 cA3_3_13_0 cA4_3_13_0 cA5_3_13_0 cA6_3_13_0 cA7_3_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_0 : CacheVal (quadPairSM 3 cTw_3_13_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_13_0 : CacheVal (quadPairSM 3 cTw_3_13_0.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_0 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL12 (indFn ind_13_0)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_13_0 cTw_3_13_0
    [cP0_3_13_0.val.1, cP0_3_13_0.val.2, cP1_3_13_0.val.1, cP1_3_13_0.val.2] (by
      have h0 : cP0_3_13_0.val = (quadAtSM 3 cTw_3_13_0.val 0, quadAtSM 3 cTw_3_13_0.val 1) := cP0_3_13_0.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_13_0.val = (quadAtSM 3 cTw_3_13_0.val 2, quadAtSM 3 cTw_3_13_0.val 3) := cP1_3_13_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_0.val 0, quadAtSM 3 cTw_3_13_0.val 1, quadAtSM 3 cTw_3_13_0.val 2, quadAtSM 3 cTw_3_13_0.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_13_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_13_0) (by decide +kernel) cQ_3_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_0 rowsL12 [132804320, 182647280, 135504534, 160283453, 160337102, 169742116, 138337296, 149538331] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_1 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL6 (indFn ind_13_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_1 : CacheVal (towerA2SM specL6 3 cA1_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_1 : CacheVal (towerA3SM specL6 3 cA1_3_13_1.val cA2_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_1 : CacheVal (towerA4 specL6 3 cA2_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_1 : CacheVal (towerA5 specL6 3 cA2_3_13_1.val cA3_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_1 : CacheVal (towerA6 specL6 3 cA3_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_1 : CacheVal (towerA7 specL6 3 cA3_3_13_1.val cA4_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_1 : CacheVal (buildTower7SM specL6 3 cA1_3_13_1.val) := mkTower7SMC cA1_3_13_1 cA2_3_13_1 cA3_3_13_1 cA4_3_13_1 cA5_3_13_1 cA6_3_13_1 cA7_3_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_1 : CacheVal (quadPairSM 3 cTw_3_13_1.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_1 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL6 (indFn ind_13_1)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_13_1 cTw_3_13_1
    [cP0_3_13_1.val.1, cP0_3_13_1.val.2] (by
      have h0 : cP0_3_13_1.val = (quadAtSM 3 cTw_3_13_1.val 0, quadAtSM 3 cTw_3_13_1.val 1) := cP0_3_13_1.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_1.val 0, quadAtSM 3 cTw_3_13_1.val 1]
      rw [h0])
noncomputable def dirOrb_3_13_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_13_1) (by decide +kernel) cQ_3_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_1 rowsL6 [79643203, 83421156, 87763915, 79053900, 82782115, 88528814, 107186556, 82293325] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_4 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL2 (indFn ind_13_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_4 : CacheVal (towerA2SM specL2 3 cA1_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_4 : CacheVal (towerA3SM specL2 3 cA1_3_13_4.val cA2_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_4 : CacheVal (towerA4 specL2 3 cA2_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_4 : CacheVal (towerA5 specL2 3 cA2_3_13_4.val cA3_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_4 : CacheVal (towerA6 specL2 3 cA3_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_4 : CacheVal (towerA7 specL2 3 cA3_3_13_4.val cA4_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_4 : CacheVal (buildTower7SM specL2 3 cA1_3_13_4.val) := mkTower7SMC cA1_3_13_4 cA2_3_13_4 cA3_3_13_4 cA4_3_13_4 cA5_3_13_4 cA6_3_13_4 cA7_3_13_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_13_4 : CacheVal (quadAtSM 3 cTw_3_13_4.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_4 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL2 (indFn ind_13_4)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_13_4 cTw_3_13_4
    [cR0_3_13_4.val] (by
      change _ = [quadAtSM 3 cTw_3_13_4.val 0]
      rw [cR0_3_13_4.eq])
noncomputable def dirOrb_3_13_4 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_13_4) (by decide +kernel) cQ_3_13_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_4 rowsL2 [58548674, 40036877, 43339955, 59643613, 42970492, 47758851, 63885210, 41713458] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_2_0 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_2_1 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_2_2 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_91_2_3 : CacheVal (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_91_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 91 8 (orbitRowsP 3 91 8 h_3_91.word) specL12 (indFn ind_91_2))) :=
  consLP cA1c_3_91_2_0 (consLP cA1c_3_91_2_1 (consLP cA1c_3_91_2_2 (consLP cA1c_3_91_2_3 (nilLP _))))
noncomputable def cA1_3_91_2 : CacheVal (buildOrbitInputSM 3 91 8 h_3_91.word specL12 (indFn ind_91_2)) :=
  a1CacheW (by decide) cA1s_3_91_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_91_2 : CacheVal (towerA2SM specL12 3 cA1_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_91_2 : CacheVal (towerA3SM specL12 3 cA1_3_91_2.val cA2_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_91_2 : CacheVal (towerA4 specL12 3 cA2_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_91_2 : CacheVal (towerA5 specL12 3 cA2_3_91_2.val cA3_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_91_2 : CacheVal (towerA6 specL12 3 cA3_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_91_2 : CacheVal (towerA7 specL12 3 cA3_3_91_2.val cA4_3_91_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_91_2 : Tower7SM := ⟨cA1_3_91_2.val, cA2_3_91_2.val, cA3_3_91_2.val, cA4_3_91_2.val, cA5_3_91_2.val, cA6_3_91_2.val, cA7_3_91_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_2_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_2 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_2_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_2 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_2_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_2 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_91_2_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_91_2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_91_2 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_91_2)) :=
  consLP cQm_3_91_2_0 (consLP cQm_3_91_2_1 (consLP cQm_3_91_2_2 (consLP cQm_3_91_2_3 (nilLP _))))
def rc_3_91_2_0 : List (List ℤ) := [rowsL12.getD 0 [], rowsL12.getD 1 [], rowsL12.getD 2 [], rowsL12.getD 3 [], rowsL12.getD 4 [], rowsL12.getD 5 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_91_2_0 : chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_2.val rc_3_91_2_0 [167980370, 160175210, 185834935, 216551533, 181587089, 183482065, 229491344, 185907465] = true := by decide +kernel
private def _sq_3_91_2_0 : PLift (chkRowsP 3 specL12.d (wbsModValOf 3) cQms_3_91_2.val rc_3_91_2_0 [167980370, 160175210, 185834935, 216551533, 181587089, 183482065, 229491344, 185907465] = true) := ⟨pq_3_91_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_2) (by decide +kernel)
    cA1_3_91_2 cA2_3_91_2 cA3_3_91_2 cA4_3_91_2 cA5_3_91_2 cA6_3_91_2 cA7_3_91_2
    rowsL12 [167980370, 160175210, 185834935, 216551533, 181587089, 183482065, 229491344, 185907465] tw_3_91_2 rfl (chkRowsP_sound (by decide) cQms_3_91_2 (by decide) (by decide +kernel)
      pq_3_91_2_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_9 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_9) (by decide +kernel)
    rowsL6 [98159853, 88564873, 110397751, 111686921, 119815774, 136527652, 107967049, 106054077] (by decide +kernel)
end Task4791Bundle
