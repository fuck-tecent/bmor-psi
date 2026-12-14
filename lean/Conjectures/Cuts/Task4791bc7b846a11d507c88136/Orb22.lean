import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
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
noncomputable def cA1c_1_11_1_0 : CacheVal (orbitCoordP 1 11 16 (orbitRowsP 1 11 16 h_1_11.word) specL5 (indFn ind_11_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_11_1_1 : CacheVal (orbitCoordP 1 11 16 (orbitRowsP 1 11 16 h_1_11.word) specL5 (indFn ind_11_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_11_1_2 : CacheVal (orbitCoordP 1 11 16 (orbitRowsP 1 11 16 h_1_11.word) specL5 (indFn ind_11_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_11_1_3 : CacheVal (orbitCoordP 1 11 16 (orbitRowsP 1 11 16 h_1_11.word) specL5 (indFn ind_11_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_11_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 1 11 16 (orbitRowsP 1 11 16 h_1_11.word) specL5 (indFn ind_11_1))) :=
  consLP cA1c_1_11_1_0 (consLP cA1c_1_11_1_1 (consLP cA1c_1_11_1_2 (consLP cA1c_1_11_1_3 (nilLP _))))
noncomputable def cA1_1_11_1 : CacheVal (buildOrbitInputSM 1 11 16 h_1_11.word specL5 (indFn ind_11_1)) :=
  a1CacheW (by decide) cA1s_1_11_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_11_1 : CacheVal (towerA2SM specL5 1 cA1_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_11_1 : CacheVal (towerA3SM specL5 1 cA1_1_11_1.val cA2_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_11_1 : CacheVal (towerA4 specL5 1 cA2_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_11_1 : CacheVal (towerA5 specL5 1 cA2_1_11_1.val cA3_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_11_1 : CacheVal (towerA6 specL5 1 cA3_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_11_1 : CacheVal (towerA7 specL5 1 cA3_1_11_1.val cA4_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_11_1 : Tower7SM := ⟨cA1_1_11_1.val, cA2_1_11_1.val, cA3_1_11_1.val, cA4_1_11_1.val, cA5_1_11_1.val, cA6_1_11_1.val, cA7_1_11_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_11_1_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_11_1 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_11_1_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_11_1 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_11_1_2 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_11_1 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_11_1_3 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_11_1 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_11_1 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 1 (mkModCtx 1) tw_1_11_1)) :=
  consLP cQm_1_11_1_0 (consLP cQm_1_11_1_1 (consLP cQm_1_11_1_2 (consLP cQm_1_11_1_3 (nilLP _))))
def rc_1_11_1_0 : List (List ℤ) := [rowsL5.getD 0 [], rowsL5.getD 1 [], rowsL5.getD 2 [], rowsL5.getD 3 [], rowsL5.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_11_1_0 : chkRowsP 1 specL5.d (wbsModValOf 1) cQms_1_11_1.val rc_1_11_1_0 [411408885, 366921039, 456651750, 400375525, 456985981, 474184317, 424036163, 331015133] = true := by decide +kernel
private def _sq_1_11_1_0 : PLift (chkRowsP 1 specL5.d (wbsModValOf 1) cQms_1_11_1.val rc_1_11_1_0 [411408885, 366921039, 456651750, 400375525, 456985981, 474184317, 424036163, 331015133] = true) := ⟨pq_1_11_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_11_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_11 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_11_1) (by decide +kernel)
    cA1_1_11_1 cA2_1_11_1 cA3_1_11_1 cA4_1_11_1 cA5_1_11_1 cA6_1_11_1 cA7_1_11_1
    rowsL5 [411408885, 366921039, 456651750, 400375525, 456985981, 474184317, 424036163, 331015133] tw_1_11_1 rfl (chkRowsP_sound (by decide) cQms_1_11_1 (by decide) (by decide +kernel)
      pq_1_11_1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_19_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_19 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_19_3) (by decide +kernel)
    rowsL3 [147539400, 155075560, 139029395, 209110499, 213831247, 173201578, 195244364, 231948022] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_1_0 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL12 (indFn ind_105_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_1_1 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL12 (indFn ind_105_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_1_2 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL12 (indFn ind_105_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_1_3 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL12 (indFn ind_105_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_105_1 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL12 (indFn ind_105_1))) :=
  consLP cA1c_2_105_1_0 (consLP cA1c_2_105_1_1 (consLP cA1c_2_105_1_2 (consLP cA1c_2_105_1_3 (nilLP _))))
noncomputable def cA1_2_105_1 : CacheVal (buildOrbitInputSM 2 105 8 h_2_105.word specL12 (indFn ind_105_1)) :=
  a1CacheW (by decide) cA1s_2_105_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_105_1 : CacheVal (towerA2SM specL12 2 cA1_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_105_1 : CacheVal (towerA3SM specL12 2 cA1_2_105_1.val cA2_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_105_1 : CacheVal (towerA4 specL12 2 cA2_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_105_1 : CacheVal (towerA5 specL12 2 cA2_2_105_1.val cA3_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_105_1 : CacheVal (towerA6 specL12 2 cA3_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_105_1 : CacheVal (towerA7 specL12 2 cA3_2_105_1.val cA4_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_105_1 : Tower7SM := ⟨cA1_2_105_1.val, cA2_2_105_1.val, cA3_2_105_1.val, cA4_2_105_1.val, cA5_2_105_1.val, cA6_2_105_1.val, cA7_2_105_1.val⟩
def th_2_105_1 : List ℕ := [427021411, 299663737, 315781399, 409557516, 399435805, 463615253, 338164224, 220900322]
def blk_2_105_1_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_105_1_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_105_1 : List (List ℕ × List (List ℤ)) := [blk_2_105_1_0, blk_2_105_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_0.1 blk_2_105_1_0.2 th_2_105_1 = true := by decide +kernel
private def _sync_2_105_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_0.1 blk_2_105_1_0.2 th_2_105_1 = true) := ⟨p_2_105_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_1.1 blk_2_105_1_1.2 th_2_105_1 = true := by decide +kernel
private def _sync_2_105_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_1.1 blk_2_105_1_1.2 th_2_105_1 = true) := ⟨p_2_105_1_1⟩
noncomputable def envOrb_2_105_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_105 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_105_1) (by decide +kernel)
    cA1_2_105_1 cA2_2_105_1 cA3_2_105_1 cA4_2_105_1 cA5_2_105_1 cA6_2_105_1 cA7_2_105_1
    rowsL12 th_2_105_1 blks_2_105_1 rfl (by decide +kernel) tw_2_105_1 rfl (by
      intro blk hblk
      simp only [blks_2_105_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_105_1_0
      · exact p_2_105_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_3_0 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_3) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_105_3_1 : CacheVal (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_3) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_105_3 : CacheVal ([0, 1].map (orbitCoordP 2 105 8 (orbitRowsP 2 105 8 h_2_105.word) specL6 (indFn ind_105_3))) :=
  consLP cA1c_2_105_3_0 (consLP cA1c_2_105_3_1 (nilLP _))
noncomputable def cA1_2_105_3 : CacheVal (buildOrbitInputSM 2 105 8 h_2_105.word specL6 (indFn ind_105_3)) :=
  a1CacheW (by decide) cA1s_2_105_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_105_3 : CacheVal (towerA2SM specL6 2 cA1_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_105_3 : CacheVal (towerA3SM specL6 2 cA1_2_105_3.val cA2_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_105_3 : CacheVal (towerA4 specL6 2 cA2_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_105_3 : CacheVal (towerA5 specL6 2 cA2_2_105_3.val cA3_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_105_3 : CacheVal (towerA6 specL6 2 cA3_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_105_3 : CacheVal (towerA7 specL6 2 cA3_2_105_3.val cA4_2_105_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_105_3 : Tower7SM := ⟨cA1_2_105_3.val, cA2_2_105_3.val, cA3_2_105_3.val, cA4_2_105_3.val, cA5_2_105_3.val, cA6_2_105_3.val, cA7_2_105_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_105_3_0 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_105_3 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_105_3_1 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_105_3 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_2_105_3 : CacheVal ([0, 1].map (quadAtModWith 2 (mkModCtx 2) tw_2_105_3)) :=
  consLP cQm_2_105_3_0 (consLP cQm_2_105_3_1 (nilLP _))
def rc_2_105_3_0 : List (List ℤ) := [rowsL6.getD 0 [], rowsL6.getD 1 [], rowsL6.getD 2 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_105_3_0 : chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_105_3.val rc_2_105_3_0 [227510846, 258604740, 269952112, 250946729, 271033703, 162006107, 204849325, 292540411] = true := by decide +kernel
private def _sq_2_105_3_0 : PLift (chkRowsP 2 specL6.d (wbsModValOf 2) cQms_2_105_3.val rc_2_105_3_0 [227510846, 258604740, 269952112, 250946729, 271033703, 162006107, 204849325, 292540411] = true) := ⟨pq_2_105_3_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_105 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_105_3) (by decide +kernel)
    cA1_2_105_3 cA2_2_105_3 cA3_2_105_3 cA4_2_105_3 cA5_2_105_3 cA6_2_105_3 cA7_2_105_3
    rowsL6 [227510846, 258604740, 269952112, 250946729, 271033703, 162006107, 204849325, 292540411] tw_2_105_3 rfl (chkRowsP_sound (by decide) cQms_2_105_3 (by decide) (by decide +kernel)
      pq_2_105_3_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_105 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_105_5) (by decide +kernel)
    rowsL2 [96625453, 82172510, 106545217, 115066344, 127197353, 111719164, 164980177, 193666184] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_7_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_7) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_7_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_7) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_7_2 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_7) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_7_3 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_7) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_7 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL12 (indFn ind_65_7))) :=
  consLP cA1c_3_65_7_0 (consLP cA1c_3_65_7_1 (consLP cA1c_3_65_7_2 (consLP cA1c_3_65_7_3 (nilLP _))))
noncomputable def cA1_3_65_7 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_7)) :=
  a1CacheW (by decide) cA1s_3_65_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_7 : CacheVal (towerA2SM specL12 3 cA1_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_7 : CacheVal (towerA3SM specL12 3 cA1_3_65_7.val cA2_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_7 : CacheVal (towerA4 specL12 3 cA2_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_7 : CacheVal (towerA5 specL12 3 cA2_3_65_7.val cA3_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_7 : CacheVal (towerA6 specL12 3 cA3_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_7 : CacheVal (towerA7 specL12 3 cA3_3_65_7.val cA4_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_7 : CacheVal (buildTower7SM specL12 3 cA1_3_65_7.val) := mkTower7SMC cA1_3_65_7 cA2_3_65_7 cA3_3_65_7 cA4_3_65_7 cA5_3_65_7 cA6_3_65_7 cA7_3_65_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_7 : CacheVal (quadPairSM 3 cTw_3_65_7.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_7 : CacheVal (quadPairSM 3 cTw_3_65_7.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_7 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_7)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_7 cTw_3_65_7
    [cP0_3_65_7.val.1, cP0_3_65_7.val.2, cP1_3_65_7.val.1, cP1_3_65_7.val.2] (by
      have h0 : cP0_3_65_7.val = (quadAtSM 3 cTw_3_65_7.val 0, quadAtSM 3 cTw_3_65_7.val 1) := cP0_3_65_7.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_7.val = (quadAtSM 3 cTw_3_65_7.val 2, quadAtSM 3 cTw_3_65_7.val 3) := cP1_3_65_7.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_7.val 0, quadAtSM 3 cTw_3_65_7.val 1, quadAtSM 3 cTw_3_65_7.val 2, quadAtSM 3 cTw_3_65_7.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_7 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_7) (by decide +kernel) cQ_3_65_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_8_0 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_8) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_65_8_1 : CacheVal (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_8) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_65_8 : CacheVal ([0, 1].map (orbitCoordP 3 65 8 (orbitRowsP 3 65 8 h_3_65.word) specL6 (indFn ind_65_8))) :=
  consLP cA1c_3_65_8_0 (consLP cA1c_3_65_8_1 (nilLP _))
noncomputable def cA1_3_65_8 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL6 (indFn ind_65_8)) :=
  a1CacheW (by decide) cA1s_3_65_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_8 : CacheVal (towerA2SM specL6 3 cA1_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_8 : CacheVal (towerA3SM specL6 3 cA1_3_65_8.val cA2_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_8 : CacheVal (towerA4 specL6 3 cA2_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_8 : CacheVal (towerA5 specL6 3 cA2_3_65_8.val cA3_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_8 : CacheVal (towerA6 specL6 3 cA3_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_8 : CacheVal (towerA7 specL6 3 cA3_3_65_8.val cA4_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_8 : CacheVal (buildTower7SM specL6 3 cA1_3_65_8.val) := mkTower7SMC cA1_3_65_8 cA2_3_65_8 cA3_3_65_8 cA4_3_65_8 cA5_3_65_8 cA6_3_65_8 cA7_3_65_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_8 : CacheVal (quadPairSM 3 cTw_3_65_8.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_8 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL6 (indFn ind_65_8)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_65_8 cTw_3_65_8
    [cP0_3_65_8.val.1, cP0_3_65_8.val.2] (by
      have h0 : cP0_3_65_8.val = (quadAtSM 3 cTw_3_65_8.val 0, quadAtSM 3 cTw_3_65_8.val 1) := cP0_3_65_8.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_8.val 0, quadAtSM 3 cTw_3_65_8.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_8 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_65_8) (by decide +kernel) cQ_3_65_8
end Task4791Bundle
