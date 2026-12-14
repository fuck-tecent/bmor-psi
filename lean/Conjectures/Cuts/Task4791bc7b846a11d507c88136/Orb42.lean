import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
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
noncomputable def envOrb_1_9_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [175903078, 269489364, 218075274, 259974287, 281174205, 266503553, 339762629, 296599226] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_9 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_9) (by decide +kernel)
    rowsL6 [238363318, 188996589, 155741636, 176862096, 232488566, 228362399, 283424248, 223960040] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_0 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_1 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_2 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_3 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_4 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_5 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_6 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_31_0_7 : CacheVal (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_31_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 31 16 (orbitRowsP 3 31 16 h_3_31.word) specL30 (indFn ind_31_0))) :=
  consLP cA1c_3_31_0_0 (consLP cA1c_3_31_0_1 (consLP cA1c_3_31_0_2 (consLP cA1c_3_31_0_3 (consLP cA1c_3_31_0_4 (consLP cA1c_3_31_0_5 (consLP cA1c_3_31_0_6 (consLP cA1c_3_31_0_7 (nilLP _))))))))
noncomputable def cA1_3_31_0 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL30 (indFn ind_31_0)) :=
  a1CacheW (by decide) cA1s_3_31_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_0 : CacheVal (towerA2SM specL30 3 cA1_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_0 : CacheVal (towerA3SM specL30 3 cA1_3_31_0.val cA2_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_0 : CacheVal (towerA4 specL30 3 cA2_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_0 : CacheVal (towerA5 specL30 3 cA2_3_31_0.val cA3_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_0 : CacheVal (towerA6 specL30 3 cA3_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_0 : CacheVal (towerA7 specL30 3 cA3_3_31_0.val cA4_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_0 : Tower7SM := ⟨cA1_3_31_0.val, cA2_3_31_0.val, cA3_3_31_0.val, cA4_3_31_0.val, cA5_3_31_0.val, cA6_3_31_0.val, cA7_3_31_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_31_0) (by decide +kernel)
    cA1_3_31_0 cA2_3_31_0 cA3_3_31_0 cA4_3_31_0 cA5_3_31_0 cA6_3_31_0 cA7_3_31_0
    rowsL30 [338436032, 333908200, 341037842, 315509054, 418550960, 419906531, 379536133, 313074821] tw_3_31_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_31_3) (by decide +kernel)
    rowsL6 [90108311, 102932871, 99637355, 156623049, 142362000, 87932176, 89724923, 111877685] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_0 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_1 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_2 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_3 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_4 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_5 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_6 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_0_7 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_93_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL30 (indFn ind_93_0))) :=
  consLP cA1c_3_93_0_0 (consLP cA1c_3_93_0_1 (consLP cA1c_3_93_0_2 (consLP cA1c_3_93_0_3 (consLP cA1c_3_93_0_4 (consLP cA1c_3_93_0_5 (consLP cA1c_3_93_0_6 (consLP cA1c_3_93_0_7 (nilLP _))))))))
noncomputable def cA1_3_93_0 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL30 (indFn ind_93_0)) :=
  a1CacheW (by decide) cA1s_3_93_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_0 : CacheVal (towerA2SM specL30 3 cA1_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_0 : CacheVal (towerA3SM specL30 3 cA1_3_93_0.val cA2_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_0 : CacheVal (towerA4 specL30 3 cA2_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_0 : CacheVal (towerA5 specL30 3 cA2_3_93_0.val cA3_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_0 : CacheVal (towerA6 specL30 3 cA3_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_0 : CacheVal (towerA7 specL30 3 cA3_3_93_0.val cA4_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_0 : Tower7SM := ⟨cA1_3_93_0.val, cA2_3_93_0.val, cA3_3_93_0.val, cA4_3_93_0.val, cA5_3_93_0.val, cA6_3_93_0.val, cA7_3_93_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_93_0) (by decide +kernel)
    cA1_3_93_0 cA2_3_93_0 cA3_3_93_0 cA4_3_93_0 cA5_3_93_0 cA6_3_93_0 cA7_3_93_0
    rowsL30 [268591165, 254472913, 320156573, 283778441, 271617019, 238424044, 325158677, 326607368] tw_3_93_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_2_0 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_2) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_2_1 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_2) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_2_2 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_2) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_93_2_3 : CacheVal (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_2) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_93_2 : CacheVal ([0, 1, 2, 3].map (orbitCoordP 3 93 8 (orbitRowsP 3 93 8 h_3_93.word) specL10 (indFn ind_93_2))) :=
  consLP cA1c_3_93_2_0 (consLP cA1c_3_93_2_1 (consLP cA1c_3_93_2_2 (consLP cA1c_3_93_2_3 (nilLP _))))
noncomputable def cA1_3_93_2 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL10 (indFn ind_93_2)) :=
  a1CacheW (by decide) cA1s_3_93_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_2 : CacheVal (towerA2SM specL10 3 cA1_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_2 : CacheVal (towerA3SM specL10 3 cA1_3_93_2.val cA2_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_2 : CacheVal (towerA4 specL10 3 cA2_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_2 : CacheVal (towerA5 specL10 3 cA2_3_93_2.val cA3_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_2 : CacheVal (towerA6 specL10 3 cA3_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_2 : CacheVal (towerA7 specL10 3 cA3_3_93_2.val cA4_3_93_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_2 : Tower7SM := ⟨cA1_3_93_2.val, cA2_3_93_2.val, cA3_3_93_2.val, cA4_3_93_2.val, cA5_3_93_2.val, cA6_3_93_2.val, cA7_3_93_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_2_0 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_2 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_2_1 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_2 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_2_2 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_2 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_3_93_2_3 : CacheVal (quadAtModWith 3 (mkModCtx 3) tw_3_93_2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_3_93_2 : CacheVal ([0, 1, 2, 3].map (quadAtModWith 3 (mkModCtx 3) tw_3_93_2)) :=
  consLP cQm_3_93_2_0 (consLP cQm_3_93_2_1 (consLP cQm_3_93_2_2 (consLP cQm_3_93_2_3 (nilLP _))))
def rc_3_93_2_0 : List (List ℤ) := [rowsL10.getD 0 [], rowsL10.getD 1 [], rowsL10.getD 2 [], rowsL10.getD 3 [], rowsL10.getD 4 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_3_93_2_0 : chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_93_2.val rc_3_93_2_0 [258160155, 232582222, 232165460, 228959604, 200032006, 251690290, 237306957, 190373947] = true := by decide +kernel
private def _sq_3_93_2_0 : PLift (chkRowsP 3 specL10.d (wbsModValOf 3) cQms_3_93_2.val rc_3_93_2_0 [258160155, 232582222, 232165460, 228959604, 200032006, 251690290, 237306957, 190373947] = true) := ⟨pq_3_93_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_93_2) (by decide +kernel)
    cA1_3_93_2 cA2_3_93_2 cA3_3_93_2 cA4_3_93_2 cA5_3_93_2 cA6_3_93_2 cA7_3_93_2
    rowsL10 [258160155, 232582222, 232165460, 228959604, 200032006, 251690290, 237306957, 190373947] tw_3_93_2 rfl (chkRowsP_sound (by decide) cQms_3_93_2 (by decide) (by decide +kernel)
      pq_3_93_2_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_93_3) (by decide +kernel)
    rowsL6 [127630234, 130332292, 135481890, 159366031, 121148839, 131453236, 100853799, 81036220] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_93_6) (by decide +kernel)
    rowsL2 [77508706, 69611002, 80446580, 85870240, 72071670, 99098372, 104966790, 94709693] (by decide +kernel)
end Task4791Bundle
