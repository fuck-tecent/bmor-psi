import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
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
noncomputable def cA1c_1_45_1_0 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_1_45_1_1 : CacheVal (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_1_45_1 : CacheVal ([0, 1].map (orbitCoordP 1 45 8 (orbitRowsP 1 45 8 h_1_45.word) specL6 (indFn ind_45_1))) :=
  consLP cA1c_1_45_1_0 (consLP cA1c_1_45_1_1 (nilLP _))
noncomputable def cA1_1_45_1 : CacheVal (buildOrbitInputSM 1 45 8 h_1_45.word specL6 (indFn ind_45_1)) :=
  a1CacheW (by decide) cA1s_1_45_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_45_1 : CacheVal (towerA2SM specL6 1 cA1_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_45_1 : CacheVal (towerA3SM specL6 1 cA1_1_45_1.val cA2_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_45_1 : CacheVal (towerA4 specL6 1 cA2_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_45_1 : CacheVal (towerA5 specL6 1 cA2_1_45_1.val cA3_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_45_1 : CacheVal (towerA6 specL6 1 cA3_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_45_1 : CacheVal (towerA7 specL6 1 cA3_1_45_1.val cA4_1_45_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_45_1 : Tower7SM := ⟨cA1_1_45_1.val, cA2_1_45_1.val, cA3_1_45_1.val, cA4_1_45_1.val, cA5_1_45_1.val, cA6_1_45_1.val, cA7_1_45_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_45_1_0 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_45_1 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_1_45_1_1 : CacheVal (quadAtModWith 1 (mkModCtx 1) tw_1_45_1 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_1_45_1 : CacheVal ([0, 1].map (quadAtModWith 1 (mkModCtx 1) tw_1_45_1)) :=
  consLP cQm_1_45_1_0 (consLP cQm_1_45_1_1 (nilLP _))
def rc_1_45_1_0 : List (List ℤ) := [rowsL6.getD 0 [], rowsL6.getD 1 [], rowsL6.getD 2 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_1_45_1_0 : chkRowsP 1 specL6.d (wbsModValOf 1) cQms_1_45_1.val rc_1_45_1_0 [470171289, 420942923, 359255136, 320963150, 580048483, 610568142, 349391931, 365281520] = true := by decide +kernel
private def _sq_1_45_1_0 : PLift (chkRowsP 1 specL6.d (wbsModValOf 1) cQms_1_45_1.val rc_1_45_1_0 [470171289, 420942923, 359255136, 320963150, 580048483, 610568142, 349391931, 365281520] = true) := ⟨pq_1_45_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_45_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_45 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_45_1) (by decide +kernel)
    cA1_1_45_1 cA2_1_45_1 cA3_1_45_1 cA4_1_45_1 cA5_1_45_1 cA6_1_45_1 cA7_1_45_1
    rowsL6 [470171289, 420942923, 359255136, 320963150, 580048483, 610568142, 349391931, 365281520] tw_1_45_1 rfl (chkRowsP_sound (by decide) cQms_1_45_1 (by decide) (by decide +kernel)
      pq_1_45_1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_7_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel)
    rowsL6 [156969426, 136534620, 121638035, 112647089, 177044582, 122376032, 151359713, 160794208] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_2 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_39_2) (by decide +kernel)
    rowsL4 [[131278696, 101064469, 129880349, 172724665, 255189336, 277145919, 135034882, 117706931], [224382168, 129385198, 102571492, 179344300, 126726373, 190226822, 173846674, 217756035]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel)
    rowsL6 [80693053, 74974221, 60515565, 66812013, 97742179, 64736817, 83469526, 84860705] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_7_1) (by decide +kernel)
    rowsL3 [69262633, 52595421, 76920333, 85536911, 71286053, 80305191, 69163078, 71255367] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_0 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_1 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_2 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_3 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_4 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_5 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_6 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_77_4_7 : CacheVal (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_77_4 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 77 8 (orbitRowsP 3 77 8 h_3_77.word) specL15 (indFn ind_77_4))) :=
  consLP cA1c_3_77_4_0 (consLP cA1c_3_77_4_1 (consLP cA1c_3_77_4_2 (consLP cA1c_3_77_4_3 (consLP cA1c_3_77_4_4 (consLP cA1c_3_77_4_5 (consLP cA1c_3_77_4_6 (consLP cA1c_3_77_4_7 (nilLP _))))))))
noncomputable def cA1_3_77_4 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL15 (indFn ind_77_4)) :=
  a1CacheW (by decide) cA1s_3_77_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_4 : CacheVal (towerA2SM specL15 3 cA1_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_4 : CacheVal (towerA3SM specL15 3 cA1_3_77_4.val cA2_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_4 : CacheVal (towerA4 specL15 3 cA2_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_4 : CacheVal (towerA5 specL15 3 cA2_3_77_4.val cA3_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_4 : CacheVal (towerA6 specL15 3 cA3_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_4 : CacheVal (towerA7 specL15 3 cA3_3_77_4.val cA4_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_4 : Tower7SM := ⟨cA1_3_77_4.val, cA2_3_77_4.val, cA3_3_77_4.val, cA4_3_77_4.val, cA5_3_77_4.val, cA6_3_77_4.val, cA7_3_77_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_77_4) (by decide +kernel)
    cA1_3_77_4 cA2_3_77_4 cA3_3_77_4 cA4_3_77_4 cA5_3_77_4 cA6_3_77_4 cA7_3_77_4
    rowsL15 [267477856, 289563040, 263966348, 261932536, 247454921, 265278293, 306431335, 414098815] tw_3_77_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_0 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_1 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_2 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_3 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_4 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_5 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_6 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_99_4_7 : CacheVal (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_99_4 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7].map (orbitCoordP 3 99 8 (orbitRowsP 3 99 8 h_3_99.word) specL15 (indFn ind_99_4))) :=
  consLP cA1c_3_99_4_0 (consLP cA1c_3_99_4_1 (consLP cA1c_3_99_4_2 (consLP cA1c_3_99_4_3 (consLP cA1c_3_99_4_4 (consLP cA1c_3_99_4_5 (consLP cA1c_3_99_4_6 (consLP cA1c_3_99_4_7 (nilLP _))))))))
noncomputable def cA1_3_99_4 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL15 (indFn ind_99_4)) :=
  a1CacheW (by decide) cA1s_3_99_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_4 : CacheVal (towerA2SM specL15 3 cA1_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_4 : CacheVal (towerA3SM specL15 3 cA1_3_99_4.val cA2_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_4 : CacheVal (towerA4 specL15 3 cA2_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_4 : CacheVal (towerA5 specL15 3 cA2_3_99_4.val cA3_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_4 : CacheVal (towerA6 specL15 3 cA3_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_4 : CacheVal (towerA7 specL15 3 cA3_3_99_4.val cA4_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_4 : Tower7SM := ⟨cA1_3_99_4.val, cA2_3_99_4.val, cA3_3_99_4.val, cA4_3_99_4.val, cA5_3_99_4.val, cA6_3_99_4.val, cA7_3_99_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_99_4) (by decide +kernel)
    cA1_3_99_4 cA2_3_99_4 cA3_3_99_4 cA4_3_99_4 cA5_3_99_4 cA6_3_99_4 cA7_3_99_4
    rowsL15 [307604937, 301361338, 322780603, 273433447, 366513617, 377873313, 359164122, 284805314] tw_3_99_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_99 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_99_5) (by decide +kernel)
    rowsL6 [130148273, 139876447, 152977415, 142990959, 115232882, 180533518, 172906174, 165565540] (by decide +kernel)
end Task4791Bundle
