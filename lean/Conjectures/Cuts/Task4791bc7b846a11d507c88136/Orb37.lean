import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17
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
noncomputable def cA1c_2_11_0_0 : CacheVal (orbitCoordP 2 11 16 (orbitRowsP 2 11 16 h_2_11.word) specL10 (indFn ind_11_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_11_0_1 : CacheVal (orbitCoordP 2 11 16 (orbitRowsP 2 11 16 h_2_11.word) specL10 (indFn ind_11_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_11_0_2 : CacheVal (orbitCoordP 2 11 16 (orbitRowsP 2 11 16 h_2_11.word) specL10 (indFn ind_11_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_11_0_3 : CacheVal (orbitCoordP 2 11 16 (orbitRowsP 2 11 16 h_2_11.word) specL10 (indFn ind_11_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_11_0 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 2 11 16 (orbitRowsP 2 11 16 h_2_11.word) specL10 (indFn ind_11_0))) :=
  consLP cA1c_2_11_0_0 (consLP cA1c_2_11_0_1 (consLP cA1c_2_11_0_2 (consLP cA1c_2_11_0_3 (nilLP _))))
noncomputable def cA1_2_11_0 : CacheVal (buildOrbitInputSM 2 11 16 h_2_11.word specL10 (indFn ind_11_0)) :=
  a1CacheW (by decide) cA1s_2_11_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_11_0 : CacheVal (towerA2SM specL10 2 cA1_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_11_0 : CacheVal (towerA3SM specL10 2 cA1_2_11_0.val cA2_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_11_0 : CacheVal (towerA4 specL10 2 cA2_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_11_0 : CacheVal (towerA5 specL10 2 cA2_2_11_0.val cA3_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_11_0 : CacheVal (towerA6 specL10 2 cA3_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_11_0 : CacheVal (towerA7 specL10 2 cA3_2_11_0.val cA4_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_11_0 : Tower7SM := ⟨cA1_2_11_0.val, cA2_2_11_0.val, cA3_2_11_0.val, cA4_2_11_0.val, cA5_2_11_0.val, cA6_2_11_0.val, cA7_2_11_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_11_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_11 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_11_0) (by decide +kernel)
    cA1_2_11_0 cA2_2_11_0 cA3_2_11_0 cA4_2_11_0 cA5_2_11_0 cA6_2_11_0 cA7_2_11_0
    rowsL10 [167173252, 200931838, 275478640, 250193063, 236220901, 283562168, 213311875, 253355315] tw_2_11_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_11_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [73300096, 119142936, 81871594, 109716007, 122332302, 116281901, 118015799, 90141641] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_6 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_63_6) (by decide +kernel)
    rowsL3 [123643325, 187788854, 270681186, 192929950, 181869797, 148837973, 245017847, 234841801] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_9 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_9) (by decide +kernel)
    rowsL4 [103991221, 78042204, 70987585, 137219552, 84123950, 82134144, 90467327, 97036588] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_0 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_1 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_2 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_3 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_4 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_95_5_5 : CacheVal (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_95_5 : CacheVal ([0, 1, 2, 3, 4, 5].map (orbitCoordP 3 95 8 (orbitRowsP 3 95 8 h_3_95.word) specL18 (indFn ind_95_5))) :=
  consLP cA1c_3_95_5_0 (consLP cA1c_3_95_5_1 (consLP cA1c_3_95_5_2 (consLP cA1c_3_95_5_3 (consLP cA1c_3_95_5_4 (consLP cA1c_3_95_5_5 (nilLP _))))))
noncomputable def cA1_3_95_5 : CacheVal (buildOrbitInputSM 3 95 8 h_3_95.word specL18 (indFn ind_95_5)) :=
  a1CacheW (by decide) cA1s_3_95_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_95_5 : CacheVal (towerA2SM specL18 3 cA1_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_95_5 : CacheVal (towerA3SM specL18 3 cA1_3_95_5.val cA2_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_95_5 : CacheVal (towerA4 specL18 3 cA2_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_95_5 : CacheVal (towerA5 specL18 3 cA2_3_95_5.val cA3_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_95_5 : CacheVal (towerA6 specL18 3 cA3_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_95_5 : CacheVal (towerA7 specL18 3 cA3_3_95_5.val cA4_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_95_5 : Tower7SM := ⟨cA1_3_95_5.val, cA2_3_95_5.val, cA3_3_95_5.val, cA4_3_95_5.val, cA5_3_95_5.val, cA6_3_95_5.val, cA7_3_95_5.val⟩
def th_3_95_5 : List ℕ := [428209977, 457870902, 394765004, 269225205, 313224343, 239206780, 259149076, 280929352]
def blk_3_95_5_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_95_5_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_95_5_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_95_5 : List (List ℕ × List (List ℤ)) := [blk_3_95_5_0, blk_3_95_5_1, blk_3_95_5_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_0.1 blk_3_95_5_0.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_0.1 blk_3_95_5_0.2 th_3_95_5 = true) := ⟨p_3_95_5_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_1.1 blk_3_95_5_1.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_1.1 blk_3_95_5_1.2 th_3_95_5 = true) := ⟨p_3_95_5_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_2.1 blk_3_95_5_2.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_2.1 blk_3_95_5_2.2 th_3_95_5 = true) := ⟨p_3_95_5_2⟩
noncomputable def envOrb_3_95_5 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_95 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_95_5) (by decide +kernel)
    cA1_3_95_5 cA2_3_95_5 cA3_3_95_5 cA4_3_95_5 cA5_3_95_5 cA6_3_95_5 cA7_3_95_5
    rowsL18 th_3_95_5 blks_3_95_5 rfl (by decide +kernel) tw_3_95_5 rfl (by
      intro blk hblk
      simp only [blks_3_95_5, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_95_5_0
      · exact p_3_95_5_1
      · exact p_3_95_5_2)
end Task4791Bundle
