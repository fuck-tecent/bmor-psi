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
-- orbit part split from Orb39 (layout only)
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
noncomputable def cA1c_0_9_1_0 : CacheVal (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL3 (indFn ind_9_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_0_9_1_1 : CacheVal (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL3 (indFn ind_9_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_0_9_1 : CacheVal ([0, 1].map (orbitCoordP 0 9 8 (orbitRowsP 0 9 8 hist524_9.word) specL3 (indFn ind_9_1))) :=
  consLP cA1c_0_9_1_0 (consLP cA1c_0_9_1_1 (nilLP _))
noncomputable def cA1_0_9_1 : CacheVal (buildOrbitInputSM 0 9 8 hist524_9.word specL3 (indFn ind_9_1)) :=
  a1CacheW (by decide) cA1s_0_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_9_1 : CacheVal (towerA2SM specL3 0 cA1_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_9_1 : CacheVal (towerA3SM specL3 0 cA1_0_9_1.val cA2_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_9_1 : CacheVal (towerA4 specL3 0 cA2_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_9_1 : CacheVal (towerA5 specL3 0 cA2_0_9_1.val cA3_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_9_1 : CacheVal (towerA6 specL3 0 cA3_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_9_1 : CacheVal (towerA7 specL3 0 cA3_0_9_1.val cA4_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_0_9_1 : CacheVal (buildTower7SM specL3 0 cA1_0_9_1.val) := mkTower7SMC cA1_0_9_1 cA2_0_9_1 cA3_0_9_1 cA4_0_9_1 cA5_0_9_1 cA6_0_9_1 cA7_0_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_0_9_1 : CacheVal (quadAtSM 0 cTw_0_9_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_0_9_1 : CacheVal (quadAtSM 0 cTw_0_9_1.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_0_9_1 : CacheVal (computeOrbitQuads 0 9 8 hist524_9.word specL3 (indFn ind_9_1)) :=
  mkQuadsSMFrom (by decide) valid_L3 cA1_0_9_1 cTw_0_9_1
    [cR0_0_9_1.val, cR1_0_9_1.val] (by
      change _ = [quadAtSM 0 cTw_0_9_1.val 0, quadAtSM 0 cTw_0_9_1.val 1]
      rw [cR0_0_9_1.eq, cR1_0_9_1.eq])
noncomputable def dirOrb_0_9_1 : DirectOrbit 0 :=
  mkDirectOrbitC hist524_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel) cQ_0_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_5_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel)
    rowsL2 [73840322, 70572424, 82746281, 63383311, 62060900, 103504353, 71691334, 91849050] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_21_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_21 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_21_2) (by decide +kernel)
    rowsL2 [98817863, 94914601, 53814480, 80981069, 137505608, 121225222, 81734612, 80131706] (by decide +kernel)
end Task4791Bundle
