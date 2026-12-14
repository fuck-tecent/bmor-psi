import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01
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
noncomputable def envOrb_2_39_3 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_39_3) (by decide +kernel)
    rowsL6 [[140695858, 169356821, 103806447, 260956809, 259353526, 229018138, 232149887, 249424824], [240968273, 255479339, 175091008, 181951820, 185324008, 117478998, 122628663, 105003412], [197299880, 198960591, 168097175, 298474338, 310727977, 231688051, 211040724, 244287726]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_4 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_39_4) (by decide +kernel)
    rowsL2 [[122532388, 128631242, 146333439, 116442862, 72446961, 103830119, 90360248, 106349753]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_0 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_1 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_2 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_3 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_4 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_3_5 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_49_3 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL7 (indFn ind_49_3))) :=
  consLP cA1c_2_49_3_0 (consLP cA1c_2_49_3_1 (consLP cA1c_2_49_3_2 (consLP cA1c_2_49_3_3 (consLP cA1c_2_49_3_4 (consLP cA1c_2_49_3_5 (nilLP _))))))
noncomputable def cA1_2_49_3 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL7 (indFn ind_49_3)) :=
  a1CacheW (by decide) cA1s_2_49_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_3 : CacheVal (towerA2SM specL7 2 cA1_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_3 : CacheVal (towerA3SM specL7 2 cA1_2_49_3.val cA2_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_3 : CacheVal (towerA4 specL7 2 cA2_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_3 : CacheVal (towerA5 specL7 2 cA2_2_49_3.val cA3_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_3 : CacheVal (towerA6 specL7 2 cA3_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_3 : CacheVal (towerA7 specL7 2 cA3_2_49_3.val cA4_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_3 : Tower7SM := ⟨cA1_2_49_3.val, cA2_2_49_3.val, cA3_2_49_3.val, cA4_2_49_3.val, cA5_2_49_3.val, cA6_2_49_3.val, cA7_2_49_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL7 valid_L7 7 (indFn ind_49_3) (by decide +kernel)
    cA1_2_49_3 cA2_2_49_3 cA3_2_49_3 cA4_2_49_3 cA5_2_49_3 cA6_2_49_3 cA7_2_49_3
    rowsL7 [505673803, 376943485, 394860008, 358947649, 394612946, 446053159, 466302573, 419853631] tw_2_49_3 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_51_1_0 : CacheVal (orbitCoordP 2 51 8 (orbitRowsP 2 51 8 h_2_51.word) specL8 (indFn ind_51_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_51_1_1 : CacheVal (orbitCoordP 2 51 8 (orbitRowsP 2 51 8 h_2_51.word) specL8 (indFn ind_51_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_51_1_2 : CacheVal (orbitCoordP 2 51 8 (orbitRowsP 2 51 8 h_2_51.word) specL8 (indFn ind_51_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_51_1_3 : CacheVal (orbitCoordP 2 51 8 (orbitRowsP 2 51 8 h_2_51.word) specL8 (indFn ind_51_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_51_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 51 8 (orbitRowsP 2 51 8 h_2_51.word) specL8 (indFn ind_51_1))) :=
  consLP cA1c_2_51_1_0 (consLP cA1c_2_51_1_1 (consLP cA1c_2_51_1_2 (consLP cA1c_2_51_1_3 (nilLP _))))
noncomputable def cA1_2_51_1 : CacheVal (buildOrbitInputSM 2 51 8 h_2_51.word specL8 (indFn ind_51_1)) :=
  a1CacheW (by decide) cA1s_2_51_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_51_1 : CacheVal (towerA2SM specL8 2 cA1_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_51_1 : CacheVal (towerA3SM specL8 2 cA1_2_51_1.val cA2_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_51_1 : CacheVal (towerA4 specL8 2 cA2_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_51_1 : CacheVal (towerA5 specL8 2 cA2_2_51_1.val cA3_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_51_1 : CacheVal (towerA6 specL8 2 cA3_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_51_1 : CacheVal (towerA7 specL8 2 cA3_2_51_1.val cA4_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_51_1 : Tower7SM := ⟨cA1_2_51_1.val, cA2_2_51_1.val, cA3_2_51_1.val, cA4_2_51_1.val, cA5_2_51_1.val, cA6_2_51_1.val, cA7_2_51_1.val⟩
def th_2_51_1 : List ℕ := [512804705, 295167689, 342556790, 383822933, 367886314, 437135680, 434410255, 480400572]
def blk_2_51_1_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL8.getD 0 [], rowsL8.getD 1 []])
def blk_2_51_1_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL8.getD 2 [], rowsL8.getD 3 []])
def blks_2_51_1 : List (List ℕ × List (List ℤ)) := [blk_2_51_1_0, blk_2_51_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_51_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_0.1 blk_2_51_1_0.2 th_2_51_1 = true := by decide +kernel
private def _sync_2_51_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_0.1 blk_2_51_1_0.2 th_2_51_1 = true) := ⟨p_2_51_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_51_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_1.1 blk_2_51_1_1.2 th_2_51_1 = true := by decide +kernel
private def _sync_2_51_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_1.1 blk_2_51_1_1.2 th_2_51_1 = true) := ⟨p_2_51_1_1⟩
noncomputable def envOrb_2_51_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_51 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_51_1) (by decide +kernel)
    cA1_2_51_1 cA2_2_51_1 cA3_2_51_1 cA4_2_51_1 cA5_2_51_1 cA6_2_51_1 cA7_2_51_1
    rowsL8 th_2_51_1 blks_2_51_1 rfl (by decide +kernel) tw_2_51_1 rfl (by
      intro blk hblk
      simp only [blks_2_51_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_51_1_0
      · exact p_2_51_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_9_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [54140365, 69957348, 66172959, 71621464, 81331685, 76549046, 97225871, 83700440] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_11_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_11 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_11_0) (by decide +kernel)
    rowsL10 [91426060, 107199454, 144811138, 146387140, 126703542, 140238469, 108058915, 139907482] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_11_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [39739987, 62324159, 41908763, 60511762, 60760808, 60916245, 61459494, 51701273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_5) (by decide +kernel)
    rowsL4 [162495032, 143536226, 142353082, 158182850, 202244545, 184754361, 158353687, 147588163] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_8_0 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_8) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_8_1 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_8) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_8_2 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_8) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_85_8_3 : CacheVal (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_8) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_85_8 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 85 8 (orbitRowsP 3 85 8 h_3_85.word) specL8 (indFn ind_85_8))) :=
  consLP cA1c_3_85_8_0 (consLP cA1c_3_85_8_1 (consLP cA1c_3_85_8_2 (consLP cA1c_3_85_8_3 (nilLP _))))
noncomputable def cA1_3_85_8 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL8 (indFn ind_85_8)) :=
  a1CacheW (by decide) cA1s_3_85_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_8 : CacheVal (towerA2SM specL8 3 cA1_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_8 : CacheVal (towerA3SM specL8 3 cA1_3_85_8.val cA2_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_8 : CacheVal (towerA4 specL8 3 cA2_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_8 : CacheVal (towerA5 specL8 3 cA2_3_85_8.val cA3_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_8 : CacheVal (towerA6 specL8 3 cA3_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_8 : CacheVal (towerA7 specL8 3 cA3_3_85_8.val cA4_3_85_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_8 : Tower7SM := ⟨cA1_3_85_8.val, cA2_3_85_8.val, cA3_3_85_8.val, cA4_3_85_8.val, cA5_3_85_8.val, cA6_3_85_8.val, cA7_3_85_8.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_8_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_8 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_8_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_8 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_8_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_8 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_85_8_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_85_8 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_85_8 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_85_8)) :=
  consLP cQm_3_85_8_0 (consLP cQm_3_85_8_1 (consLP cQm_3_85_8_2 (consLP cQm_3_85_8_3 (nilLP _))))
def rc_3_85_8_0 : List (List ℤ) := [rowsL8.getD 0 [], rowsL8.getD 1 [], rowsL8.getD 2 [], rowsL8.getD 3 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_85_8_0 : chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_8.val rc_3_85_8_0 [200590614, 189231074, 138636290, 177028248, 215097680, 195586234, 192521532, 249061286] = true := by decide +kernel
private def _sq_3_85_8_0 : PLift (chkRowsP 3 specL8.d (wbsModValOf 3) cQms_3_85_8.val rc_3_85_8_0 [200590614, 189231074, 138636290, 177028248, 215097680, 195586234, 192521532, 249061286] = true) := ⟨pq_3_85_8_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_8) (by decide +kernel)
    cA1_3_85_8 cA2_3_85_8 cA3_3_85_8 cA4_3_85_8 cA5_3_85_8 cA6_3_85_8 cA7_3_85_8
    rowsL8 [200590614, 189231074, 138636290, 177028248, 215097680, 195586234, 192521532, 249061286] tw_3_85_8 rfl (chkRowsP_sound (by decide) cQms_3_85_8 (by decide) (by decide +kernel)
      pq_3_85_8_0)
end Task4791Bundle
