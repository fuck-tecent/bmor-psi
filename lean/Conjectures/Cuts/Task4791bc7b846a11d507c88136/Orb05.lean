import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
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
noncomputable def cA1c_2_49_0_0 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_1 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_2 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_3 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_4 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_5 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_6 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_7 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_8 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_9 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_10 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1c_2_49_0_11 : CacheVal (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0) 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA1s_2_49_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (orbitCoordP 2 49 8 (orbitRowsP 2 49 8 h_2_49.word) specL42 (indFn ind_49_0))) :=
  consLP cA1c_2_49_0_0 (consLP cA1c_2_49_0_1 (consLP cA1c_2_49_0_2 (consLP cA1c_2_49_0_3 (consLP cA1c_2_49_0_4 (consLP cA1c_2_49_0_5 (consLP cA1c_2_49_0_6 (consLP cA1c_2_49_0_7 (consLP cA1c_2_49_0_8 (consLP cA1c_2_49_0_9 (consLP cA1c_2_49_0_10 (consLP cA1c_2_49_0_11 (nilLP _))))))))))))
noncomputable def cA1_2_49_0 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL42 (indFn ind_49_0)) :=
  a1CacheW (by decide) cA1s_2_49_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_0 : CacheVal (towerA2SM specL42 2 cA1_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s0 : CacheVal (((specL42.pts.drop 0).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s1 : CacheVal (((specL42.pts.drop 2).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s2 : CacheVal (((specL42.pts.drop 4).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s3 : CacheVal (((specL42.pts.drop 6).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s4 : CacheVal (((specL42.pts.drop 8).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s5 : CacheVal (((specL42.pts.drop 10).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s6 : CacheVal (((specL42.pts.drop 12).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s7 : CacheVal (((specL42.pts.drop 14).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s8 : CacheVal (((specL42.pts.drop 16).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s9 : CacheVal (((specL42.pts.drop 18).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s10 : CacheVal (((specL42.pts.drop 20).take 2).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2_49_0s11 : CacheVal (((specL42.pts.drop 22).take 1).map (ptMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cE3_2_49_0 : CacheVal (evalMulSML specL42 (tierPrec 2 3) cA1_2_49_0.val (trimVecL (tierPrec 2 3) cA2_2_49_0.val)) :=
  evMulSML (fullSl (by rfl) (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl (catSl cE3_2_49_0s0 cE3_2_49_0s1) cE3_2_49_0s2) cE3_2_49_0s3) cE3_2_49_0s4) cE3_2_49_0s5) cE3_2_49_0s6) cE3_2_49_0s7) cE3_2_49_0s8) cE3_2_49_0s9) cE3_2_49_0s10) cE3_2_49_0s11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_49_0s0 : CacheVal (interpSliceF specL42 (tierPrec 2 3) 0 3 cE3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_49_0s1 : CacheVal (interpSliceF specL42 (tierPrec 2 3) 3 3 cE3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_49_0s2 : CacheVal (interpSliceF specL42 (tierPrec 2 3) 6 3 cE3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_49_0s3 : CacheVal (interpSliceF specL42 (tierPrec 2 3) 9 3 cE3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA3_2_49_0 : CacheVal (towerA3SM specL42 2 cA1_2_49_0.val cA2_2_49_0.val) :=
  mkTowerA3FromEval cE3_2_49_0 (fullI (by rfl) (catI (catI (catI cI3_2_49_0s0 cI3_2_49_0s1) cI3_2_49_0s2) cI3_2_49_0s3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_0 : CacheVal (towerA4 specL42 2 cA2_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE5_2_49_0s0 : CacheVal (((specL42.pts.drop 0).take 5).map (ptMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE5_2_49_0s1 : CacheVal (((specL42.pts.drop 5).take 5).map (ptMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE5_2_49_0s2 : CacheVal (((specL42.pts.drop 10).take 5).map (ptMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE5_2_49_0s3 : CacheVal (((specL42.pts.drop 15).take 5).map (ptMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE5_2_49_0s4 : CacheVal (((specL42.pts.drop 20).take 3).map (ptMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cE5_2_49_0 : CacheVal (evalMulF specL42 (tierPrec 2 5) (trimVecL (tierPrec 2 5) cA2_2_49_0.val) (trimVecL (tierPrec 2 5) cA3_2_49_0.val)) :=
  evMulF (fullSl (by rfl) (catSl (catSl (catSl (catSl cE5_2_49_0s0 cE5_2_49_0s1) cE5_2_49_0s2) cE5_2_49_0s3) cE5_2_49_0s4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI5_2_49_0s0 : CacheVal (interpSliceF specL42 (tierPrec 2 5) 0 5 cE5_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI5_2_49_0s1 : CacheVal (interpSliceF specL42 (tierPrec 2 5) 5 5 cE5_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI5_2_49_0s2 : CacheVal (interpSliceF specL42 (tierPrec 2 5) 10 2 cE5_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA5_2_49_0 : CacheVal (towerA5 specL42 2 cA2_2_49_0.val cA3_2_49_0.val) :=
  mkTA5 cE5_2_49_0 (fullI (by rfl) (catI (catI cI5_2_49_0s0 cI5_2_49_0s1) cI5_2_49_0s2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_0 : CacheVal (towerA6 specL42 2 cA3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_0 : CacheVal (towerA7 specL42 2 cA3_2_49_0.val cA4_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_0 : Tower7SM := ⟨cA1_2_49_0.val, cA2_2_49_0.val, cA3_2_49_0.val, cA4_2_49_0.val, cA5_2_49_0.val, cA6_2_49_0.val, cA7_2_49_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_0 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_1 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_2 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_3 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_4 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_5 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_6 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_7 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_8 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_9 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_10 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 10) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cQm_2_49_0_11 : CacheVal (quadAtModWith 2 (mkModCtx 2) tw_2_49_0 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQms_2_49_0 : CacheVal ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (quadAtModWith 2 (mkModCtx 2) tw_2_49_0)) :=
  consLP cQm_2_49_0_0 (consLP cQm_2_49_0_1 (consLP cQm_2_49_0_2 (consLP cQm_2_49_0_3 (consLP cQm_2_49_0_4 (consLP cQm_2_49_0_5 (consLP cQm_2_49_0_6 (consLP cQm_2_49_0_7 (consLP cQm_2_49_0_8 (consLP cQm_2_49_0_9 (consLP cQm_2_49_0_10 (consLP cQm_2_49_0_11 (nilLP _))))))))))))
def rc_2_49_0_0 : List (List ℤ) := [rowsL42.getD 0 [], rowsL42.getD 1 [], rowsL42.getD 2 [], rowsL42.getD 3 [], rowsL42.getD 4 [], rowsL42.getD 5 [], rowsL42.getD 6 [], rowsL42.getD 7 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_49_0_0 : chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_0 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true := by decide +kernel
private def _sq_2_49_0_0 : PLift (chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_0 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true) := ⟨pq_2_49_0_0⟩
def rc_2_49_0_1 : List (List ℤ) := [rowsL42.getD 8 [], rowsL42.getD 9 [], rowsL42.getD 10 [], rowsL42.getD 11 [], rowsL42.getD 12 [], rowsL42.getD 13 [], rowsL42.getD 14 [], rowsL42.getD 15 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_49_0_1 : chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_1 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true := by decide +kernel
private def _sq_2_49_0_1 : PLift (chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_1 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true) := ⟨pq_2_49_0_1⟩
def rc_2_49_0_2 : List (List ℤ) := [rowsL42.getD 16 [], rowsL42.getD 17 [], rowsL42.getD 18 [], rowsL42.getD 19 [], rowsL42.getD 20 []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pq_2_49_0_2 : chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_2 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true := by decide +kernel
private def _sq_2_49_0_2 : PLift (chkRowsP 2 specL42.d (wbsModValOf 2) cQms_2_49_0.val rc_2_49_0_2 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] = true) := ⟨pq_2_49_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL42 valid_L42 42 (indFn ind_49_0) (by decide +kernel)
    cA1_2_49_0 cA2_2_49_0 cA3_2_49_0 cA4_2_49_0 cA5_2_49_0 cA6_2_49_0 cA7_2_49_0
    rowsL42 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] tw_2_49_0 rfl (chkRowsP_sound (by decide) cQms_2_49_0 (by decide) (by decide +kernel)
      (chkRowsP_app pq_2_49_0_0 (chkRowsP_app pq_2_49_0_1 pq_2_49_0_2)))
end Task4791Bundle
