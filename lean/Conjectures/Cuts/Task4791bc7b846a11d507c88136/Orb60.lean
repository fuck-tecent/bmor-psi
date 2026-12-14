import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
-- tower part (cA1..cA4) split from Orb02 (layout only)
-- Split helpers (grass2333) for the open opt_v3 bundle by Minervaowl7 (MIT license): heavy caches
-- are assembled from per-row and per-coordinate caches, so each declaration needs less memory.
private def consLP {β : Type} {F : ℕ → β} {a : ℕ} {xs : List ℕ} (c : CacheVal (F a))
    (rest : CacheVal (xs.map F)) : CacheVal ((a :: xs).map F) :=
  ⟨c.val :: rest.val, by rw [c.eq, rest.eq, List.map_cons]⟩
private def nilLP {β : Type} (F : ℕ → β) : CacheVal (([] : List ℕ).map F) := ⟨[], rfl⟩
private def catSl {α β : Type} {F : α → β} {L : List α} {a b c : ℕ}
    (c0 : CacheVal (((L.drop a).take b).map F)) (c1 : CacheVal (((L.drop (a + b)).take c).map F)) :
    CacheVal (((L.drop a).take (b + c)).map F) :=
  ⟨c0.val ++ c1.val, by rw [c0.eq, c1.eq, ← List.map_append, List.take_add, List.drop_drop]⟩
private def fullSl {α β : Type} {F : α → β} {L : List α} {n : ℕ} (h : n = L.length)
    (c : CacheVal (((L.drop 0).take n).map F)) : CacheVal (L.map F) :=
  ⟨c.val, by rw [c.eq, h, List.drop_zero, List.take_length]⟩
private def catI {S : Cyclo43.CycloToom.CycloSpec} {M a b c : ℕ} {cs : List (Bool × ℕ)}
    (c0 : CacheVal (interpSliceF S M a b cs)) (c1 : CacheVal (interpSliceF S M (a + b) c cs)) :
    CacheVal (interpSliceF S M a (b + c) cs) :=
  ⟨c0.val ++ c1.val, by rw [c0.eq, c1.eq, interpSliceF_append]⟩
private def fullI {S : Cyclo43.CycloToom.CycloSpec} {M n : ℕ} {cs : List (Bool × ℕ)} (h : n = S.combMat.length)
    (c : CacheVal (interpSliceF S M 0 n cs)) : CacheVal (interpSliceF S M 0 S.combMat.length cs) :=
  ⟨c.val, by rw [c.eq, h]⟩
private def ptSqSM (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) (pt : ℤ × ℤ) : Bool × ℕ :=
  (false, Nat.pow (evalSignedSM (Cyclo43.CycloToom.evalRow S.d pt) A).2 2 &&& ((1 <<< (M + S.sh)) - 1))
private def ptSqF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List ℕ) (pt : ℤ × ℤ) : Bool × ℕ :=
  (false, Nat.pow (evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) A).2 2 &&& ((1 <<< (M + S.sh)) - 1))
private def ptMulSML (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) (B : List ℕ) (pt : ℤ × ℤ) :
    Bool × ℕ :=
  ((evalSignedSM (Cyclo43.CycloToom.evalRow S.d pt) A).1 != (evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) B).1,
    ((evalSignedSM (Cyclo43.CycloToom.evalRow S.d pt) A).2 * (evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) B).2)
      &&& ((1 <<< (M + S.sh)) - 1))
private def ptMulF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A B : List ℕ) (pt : ℤ × ℤ) : Bool × ℕ :=
  ((evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) A).1 != (evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) B).1,
    ((evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) A).2 * (evalSignedF (Cyclo43.CycloToom.evalRow S.d pt) B).2)
      &&& ((1 <<< (M + S.sh)) - 1))
private def evSqSM {S : Cyclo43.CycloToom.CycloSpec} {M : ℕ} {A : List (Bool × ℕ)}
    (c : CacheVal (S.pts.map (ptSqSM S M A))) : CacheVal (evalSqSM S M A) :=
  ⟨c.val, by rw [c.eq]; unfold evalSqSM; simp only [load_eq, loadBoolNatList_eq, List.map_map]; rfl⟩
private def evSqF {S : Cyclo43.CycloToom.CycloSpec} {M : ℕ} {A : List ℕ}
    (c : CacheVal (S.pts.map (ptSqF S M A))) : CacheVal (evalSqF S M A) :=
  ⟨c.val, by rw [c.eq]; unfold evalSqF; simp only [load_eq, loadBoolNatList_eq, List.map_map]; rfl⟩
private def evMulSML {S : Cyclo43.CycloToom.CycloSpec} {M : ℕ} {A : List (Bool × ℕ)} {B : List ℕ}
    (c : CacheVal (S.pts.map (ptMulSML S M A B))) : CacheVal (evalMulSML S M A B) :=
  ⟨c.val, by
    rw [c.eq]; unfold evalMulSML
    simp only [load_eq, loadBoolNatList_eq, List.map_map, List.zipWith_map, List.zipWith_self]; rfl⟩
private def evMulF {S : Cyclo43.CycloToom.CycloSpec} {M : ℕ} {A B : List ℕ}
    (c : CacheVal (S.pts.map (ptMulF S M A B))) : CacheVal (evalMulF S M A B) :=
  ⟨c.val, by
    rw [c.eq]; unfold evalMulF
    simp only [load_eq, loadBoolNatList_eq, List.map_map, List.zipWith_map, List.zipWith_self]; rfl⟩
private def mkTA5 {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a2 a3 : List ℕ}
    (cEv : CacheVal (evalMulF S (tierPrec tk 5) (trimVecL (tierPrec tk 5) a2) (trimVecL (tierPrec tk 5) a3)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 5) 0 S.combMat.length cEv.val)) : CacheVal (towerA5 S tk a2 a3) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_mulF]; unfold towerA5; simp only [loadList_eq]⟩
private def mkTA6 {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a3 : List ℕ}
    (cEv : CacheVal (evalSqF S (tierPrec tk 6) (trimVecL (tierPrec tk 6) a3)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 6) 0 S.combMat.length cEv.val)) : CacheVal (towerA6 S tk a3) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_sqF]; unfold towerA6; simp only [loadList_eq]⟩
private def mkTA7 {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a3 a4 : List ℕ}
    (cEv : CacheVal (evalMulF S (tierPrec tk 7) (trimVecL (tierPrec tk 7) a3) (trimVecL (tierPrec tk 7) a4)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 7) 0 S.combMat.length cEv.val)) : CacheVal (towerA7 S tk a3 a4) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_mulF]; unfold towerA7; simp only [loadList_eq]⟩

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
noncomputable def cA1c_3_81_1_0 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_1 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_2 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_3 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_4 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_5 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_6 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_7 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_8 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_9 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_10 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_11 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_12 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 12) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_13 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 13) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_14 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_15 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 15) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_16 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_3_81_1_17 : CacheVal (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1) 17) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_3_81_1 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map (orbitCoordP 3 81 8 (orbitRowsP 3 81 8 h_3_81.word) specL27 (indFn ind_81_1))) :=
  consLP cA1c_3_81_1_0 (consLP cA1c_3_81_1_1 (consLP cA1c_3_81_1_2 (consLP cA1c_3_81_1_3 (consLP cA1c_3_81_1_4 (consLP cA1c_3_81_1_5 (consLP cA1c_3_81_1_6 (consLP cA1c_3_81_1_7 (consLP cA1c_3_81_1_8 (consLP cA1c_3_81_1_9 (consLP cA1c_3_81_1_10 (consLP cA1c_3_81_1_11 (consLP cA1c_3_81_1_12 (consLP cA1c_3_81_1_13 (consLP cA1c_3_81_1_14 (consLP cA1c_3_81_1_15 (consLP cA1c_3_81_1_16 (consLP cA1c_3_81_1_17 (nilLP _))))))))))))))))))
noncomputable def cA1_3_81_1 : CacheVal (buildOrbitInputSM 3 81 8 h_3_81.word specL27 (indFn ind_81_1)) :=
  a1CacheW (by decide) cA1s_3_81_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_3_81_1s0 : CacheVal (((specL27.pts.drop 0).take 9).map (ptSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_3_81_1s1 : CacheVal (((specL27.pts.drop 9).take 9).map (ptSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_3_81_1s2 : CacheVal (((specL27.pts.drop 18).take 9).map (ptSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_3_81_1s3 : CacheVal (((specL27.pts.drop 27).take 8).map (ptSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cEv2_3_81_1 : CacheVal (evalSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val) :=
  evSqSM (fullSl (by rfl) (catSl (catSl (catSl cE2_3_81_1s0 cE2_3_81_1s1) cE2_3_81_1s2) cE2_3_81_1s3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 0 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 6 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 12 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA2_3_81_1 : CacheVal (towerA2SM specL27 3 cA1_3_81_1.val) := mkTowerA2FromEval cEv2_3_81_1 (mkInterp3 (by decide) cI2_0_3_81_1 cI2_1_3_81_1 cI2_2_3_81_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s0 : CacheVal (((specL27.pts.drop 0).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s1 : CacheVal (((specL27.pts.drop 3).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s2 : CacheVal (((specL27.pts.drop 6).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s3 : CacheVal (((specL27.pts.drop 9).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s4 : CacheVal (((specL27.pts.drop 12).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s5 : CacheVal (((specL27.pts.drop 15).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s6 : CacheVal (((specL27.pts.drop 18).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s7 : CacheVal (((specL27.pts.drop 21).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s8 : CacheVal (((specL27.pts.drop 24).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s9 : CacheVal (((specL27.pts.drop 27).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s10 : CacheVal (((specL27.pts.drop 30).take 3).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3_81_1s11 : CacheVal (((specL27.pts.drop 33).take 2).map (ptMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cEv3_3_81_1 : CacheVal (evalMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val)) :=
  evMulSML (fullSl (by rfl) (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl cE3_3_81_1s0 cE3_3_81_1s1) cE3_3_81_1s2) cE3_3_81_1s3) cE3_3_81_1s4) cE3_3_81_1s5) cE3_3_81_1s6) cE3_3_81_1s7) cE3_3_81_1s8) cE3_3_81_1s9) cE3_3_81_1s10) cE3_3_81_1s11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 0 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 6 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 12 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA3_3_81_1 : CacheVal (towerA3SM specL27 3 cA1_3_81_1.val cA2_3_81_1.val) := mkTowerA3FromEval cEv3_3_81_1 (mkInterp3 (by decide) cI3_0_3_81_1 cI3_1_3_81_1 cI3_2_3_81_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv4_3_81_1 : CacheVal (evalSqF specL27 (tierPrec 3 4) (trimVecL (tierPrec 3 4) cA2_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 0 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 6 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 12 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA4_3_81_1 : CacheVal (towerA4 specL27 3 cA2_3_81_1.val) := mkTowerA4FromEval cEv4_3_81_1 (mkInterp3 (by decide) cI4_0_3_81_1 cI4_1_3_81_1 cI4_2_3_81_1)
end Task4791Bundle
