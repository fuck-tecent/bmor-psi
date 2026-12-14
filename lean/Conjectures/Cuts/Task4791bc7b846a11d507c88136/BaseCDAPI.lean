import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDMom

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
def checkOrbitEnvRaw (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (ind : ℕ → ℕ)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ)) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (repeatBits 128 (tierNC tk) 1) fun o =>
  loadQuadList (computeOrbitQuads tk f bw Hword S ind) fun qs =>
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    decide (rows.length = thetaRows.length) &&
    (List.range rows.length).all fun r =>
      let row := rows.getD r []; let thetas := thetaRows.getD r []
      load (stitchBandsF 128 lens wbs thetas) fun thrW =>
        decide (thetas.length = lens.length ∧ row.length = S.d) &&
        orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row
def checkOrbitEnvUniformRaw (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (ind : ℕ → ℕ)
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (repeatBits 128 (tierNC tk) 1) fun o =>
  load (stitchBandsF 128 lens wbs thetas) fun thrW =>
  loadQuadList (computeOrbitQuads tk f bw Hword S ind) fun qs =>
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    decide (thetas.length = lens.length) &&
    rows.all fun row =>
      decide (row.length = S.d) &&
      orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row
structure EnvOrbit (tk : ℕ) where
  f : ℕ
  S : Cyclo43.CycloToom.CycloSpec
  ind : ℕ → ℕ
  rows : List (List ℤ)
  thetaRows : List (List ℕ)
  sound : HalfWBound tk → ∃ O : OrbitData (tierOf tk),
    O.f = f ∧ O.S = S ∧ O.ind = ind ∧ OrbitEnvSound (bwOf tk) 1 O rows thetaRows
def mkEnvOrbit {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ))
    (hok : checkOrbitEnvRaw tk f bw H.word S (wbsValOf tk) (biasValOf tk) ind rows thetaRows = true)
    (hbw8 : 8 ≤ bw := by decide) :
    EnvOrbit tk where
  f := f; S := S; ind := ind; rows := rows; thetaRows := thetaRows
  sound := fun hHW => by
    have htk := H.htk
    let O := mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
    refine ⟨O, rfl, rfl, rfl, orbitBand_sound (bwOf tk) 1 O rows thetaRows ?_⟩
    have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : (bwOf tk).lens = tierLens tk := by interval_cases tk <;> rfl
    have hwbs : (bwOf tk).wbs = wbsValOf tk := by interval_cases tk <;> rfl
    have hmaxW : (bwOf tk).maxW = 3350000 := by interval_cases tk <;> rfl
    unfold checkOrbitEnvRaw at hok
    simp only [load_eq, loadQuadList_eq, stitchBandsF_eq, orbitRowRawOKF_eq htk] at hok
    unfold orbitBandOK; rw [hnw, hnc, hlen, hwbs, hmaxW]; exact hok
def mkEnvOrbitUniform {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hok : checkOrbitEnvUniformRaw tk f bw H.word S (wbsValOf tk) (biasValOf tk) ind rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) :
    EnvOrbit tk where
  f := f; S := S; ind := ind; rows := rows; thetaRows := List.replicate rows.length thetas
  sound := fun hHW => by
    have htk := H.htk
    let O := mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
    refine ⟨O, rfl, rfl, rfl, orbitBandUniform_sound (bwOf tk) 1 O rows thetas ?_⟩
    have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : (bwOf tk).lens = tierLens tk := by interval_cases tk <;> rfl
    have hwbs : (bwOf tk).wbs = wbsValOf tk := by interval_cases tk <;> rfl
    have hmaxW : (bwOf tk).maxW = 3350000 := by interval_cases tk <;> rfl
    unfold checkOrbitEnvUniformRaw at hok
    simp only [load_eq, loadQuadList_eq, stitchBandsF_eq, orbitRowRawOKF_eq htk] at hok
    unfold orbitBandUniformOK; rw [hnw, hnc, hlen, hwbs, hmaxW]; exact hok
structure DirectOrbit (tk : ℕ) where
  f : ℕ
  S : Cyclo43.CycloToom.CycloSpec
  ind : ℕ → ℕ
  quads : List (ℕ × ℕ × ℕ × ℕ)
  data : HalfWBound tk → OrbitData (tierOf tk)
  hf_eq : ∀ h, (data h).f = f
  hS_eq : ∀ h, (data h).S = S
  hind_eq : ∀ h, (data h).ind = ind
  hpL : ∀ h, (data h).pL = quads.map (·.1)
  hnL : ∀ h, (data h).nL = quads.map (·.2.1)
  hpH : ∀ h, (data h).pH = quads.map (·.2.2.1)
  hnH : ∀ h, (data h).nH = quads.map (·.2.2.2)
  hbpL : ∀ h, (data h).bpL = (biasValOf tk).1
  hbnL : ∀ h, (data h).bnL = (biasValOf tk).2.1
  hbpH : ∀ h, (data h).bpH = (biasValOf tk).2.2.1
  hbnH : ∀ h, (data h).bnH = (biasValOf tk).2.2.2
  hcap : ∀ h, (data h).cap = orbitCap tk
def checkOrbitEnvUniformFromA14 (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (a1 a2 a3 a4 : List ℕ)
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (repeatBits 128 (tierNC tk) 1) fun o =>
  load (stitchBandsF 128 lens wbs thetas) fun thrW =>
  loadTower7 (buildTower7FromA14 S tk a1 a2 a3 a4) fun tw =>
  loadQuadList (computeQuadsFromTower tk S tw) fun qs =>
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    decide (thetas.length = lens.length) &&
    rows.all fun row =>
      decide (row.length = S.d) &&
      orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row
def mkEnvOrbitUniformSplit {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInput tk f bw H.word S ind))
    (c2 : CacheVal (towerA2 S tk c1.val))
    (c3 : CacheVal (towerA3 S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val))
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hok : checkOrbitEnvUniformFromA14 tk S (wbsValOf tk) (biasValOf tk) c1.val c2.val c3.val c4.val rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) :
    EnvOrbit tk :=
  mkEnvOrbitUniform H hbw25 hfw S hv L ind hhom rows thetas (by
    have htw : buildTower7FromA14 S tk c1.val c2.val c3.val c4.val =
        buildTower7SMF2 S tk (buildOrbitInput tk f bw H.word S ind) := by
      rw [c4.eq, c3.eq, c2.eq, c1.eq]; unfold buildTower7FromA14 buildTower7SMF2; simp only [loadList_eq]
    unfold checkOrbitEnvUniformFromA14 at hok
    unfold checkOrbitEnvUniformRaw computeOrbitQuads
    simp only [load_eq, loadTower7_eq, loadList_eq, loadQuadList_eq] at hok ⊢
    rw [← htw]; exact hok) hbw8
noncomputable def mkDirectOrbit {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (hbw8 : 8 ≤ bw := by decide) : DirectOrbit tk where
  f := f; S := S; ind := ind; quads := computeOrbitQuads tk f bw H.word S ind
  data := fun hHW => mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
  hf_eq := fun _ => rfl; hS_eq := fun _ => rfl; hind_eq := fun _ => rfl
  hpL := fun _ => rfl; hnL := fun _ => rfl; hpH := fun _ => rfl; hnH := fun _ => rfl
  hbpL := fun _ => rfl; hbnL := fun _ => rfl; hbpH := fun _ => rfl; hbnH := fun _ => rfl; hcap := fun _ => rfl
noncomputable def mkDirectOrbitC {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c : CacheVal (computeOrbitQuads tk f bw H.word S ind))
    (hbw8 : 8 ≤ bw := by decide) : DirectOrbit tk where
  f := f; S := S; ind := ind; quads := c.val
  data := fun hHW => mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW c.val c.eq
  hf_eq := fun _ => rfl; hS_eq := fun _ => rfl; hind_eq := fun _ => rfl
  hpL := fun _ => rfl; hnL := fun _ => rfl; hpH := fun _ => rfl; hnH := fun _ => rfl
  hbpL := fun _ => rfl; hbnL := fun _ => rfl; hbpH := fun _ => rfl; hbnH := fun _ => rfl; hcap := fun _ => rfl
def indFn (tbl : List ℕ) (c : ℕ) : ℕ := tbl.getD c 0
def pickEnvFn (f : ℕ) (indTbl : List ℕ) (ramMap : List (ℕ × Bool)) (a : ℕ) : ℕ × Bool :=
  ramMap.getD (indTbl.getD (a % f) 0) (0, false)
def pickDirectFn (f : ℕ) (indTbl : List ℕ) (rows : List (List ℤ)) (ramMap : List (ℕ × Bool)) (a : ℕ) : List ℤ × Bool :=
  let p := ramMap.getD (indTbl.getD (a % f) 0) (0, false)
  (rows.getD p.1 [], p.2)
def quadAt (tk : ℕ) (tw : Cyclo43.CycloToom.Tower7) (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let w := tierW tk; let b := 1 <<< (w - 1); let cc := tierCC tk; let nc := (cc + 16383) / 16384
  let sw := if tierStride tk = 1 then w else 2 * w
  load ((1 <<< tierPrec tk 1) - 1) fun m1 => load ((1 <<< tierPrec tk 2) - 1) fun m2 =>
  load ((1 <<< tierPrec tk 3) - 1) fun m3 => load ((1 <<< tierPrec tk 4) - 1) fun m4 =>
  load ((1 <<< tierPrec tk 5) - 1) fun m5 => load ((1 <<< tierPrec tk 6) - 1) fun m6 =>
  load ((1 <<< tierPrec tk 7) - 1) fun m7 =>
  load (Low43.CommonBands.repeatBits w (tierLenK tk 1) b) fun bs1 =>
  load (bs1 &&& m2) fun bs2 => load (bs1 &&& m3) fun bs3 =>
  load (bs1 &&& m4) fun bs4 => load (bs1 &&& m5) fun bs5 =>
  load (bs1 &&& m6) fun bs6 => load (bs1 &&& m7) fun bs7 =>
  load (Low43.CommonBands.repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (Low43.CommonBands.repeatBits (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (Low43.CommonBands.repeatBits 128 (cc + 1) 1) fun o128 =>
  load ((1 <<< (128 * cc)) - 1) fun mask128cc =>
  loadPairList (mkSpreadMasksL 14 sw 128) fun sm =>
  loadPairList (mkFastMasksL (tierD tk) 128) fun fm =>
  load ((tw.p1.getD r 0 + bs1) &&& m1) fun x1 =>
  load ((tw.p2.getD r 0 + bs2) &&& m2) fun x2 =>
  load ((tw.p3.getD r 0 + bs3) &&& m3) fun x3 =>
  load ((tw.p4.getD r 0 + bs4) &&& m4) fun x4 =>
  load ((tw.p5.getD r 0 + bs5) &&& m5) fun x5 =>
  load ((tw.p6.getD r 0 + bs6) &&& m6) fun x6 =>
  load ((tw.p7.getD r 0 + bs7) &&& m7) fun x7 =>
    momentPipeFastV2With tk w nc mLow meo o128 mask128cc sm fm x1 x2 x3 x4 x5 x6 x7

theorem computeQuadsFromTower_eq_map_quadAt (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (tw : Cyclo43.CycloToom.Tower7) :
    computeQuadsFromTower tk S tw = (List.range S.d).map (quadAt tk tw) := by
  unfold computeQuadsFromTower quadAt
  simp only [load_eq, loadTower7_eq, loadPairList_eq]

def mkTower7C {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (c1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (c2 : CacheVal (towerA2 S tk c1.val))
    (c3 : CacheVal (towerA3 S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val))
    (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val))
    (c7 : CacheVal (towerA7 S tk c3.val c4.val)) :
    CacheVal (buildTower7SMF2 S tk c1.val) :=
  ⟨⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩, by
    rw [c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq]
    unfold buildTower7SMF2
    simp only [loadList_eq]⟩

def mkQuadsFrom {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (cA1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SMF2 S tk cA1.val))
    (qs : List (ℕ × ℕ × ℕ × ℕ))
    (hqs : qs = (List.range S.d).map (quadAt tk cTw.val)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  ⟨qs, by
    unfold computeOrbitQuads
    simp only [loadList_eq, loadTower7_eq, ← cA1.eq, ← cTw.eq, computeQuadsFromTower_eq_map_quadAt]
    exact hqs⟩

def mkQuadsC1 {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (hd : S.d = 1)
    (cA1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SMF2 S tk cA1.val))
    (cR0 : CacheVal (quadAt tk cTw.val 0)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  mkQuadsFrom cA1 cTw [cR0.val] (by
    rw [hd]
    change [cR0.val] = [quadAt tk cTw.val 0]
    rw [cR0.eq])

def mkQuadsC2 {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (hd : S.d = 2)
    (cA1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SMF2 S tk cA1.val))
    (cR0 : CacheVal (quadAt tk cTw.val 0))
    (cR1 : CacheVal (quadAt tk cTw.val 1)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  mkQuadsFrom cA1 cTw [cR0.val, cR1.val] (by
    rw [hd]
    change [cR0.val, cR1.val] = [quadAt tk cTw.val 0, quadAt tk cTw.val 1]
    rw [cR0.eq, cR1.eq])

def mkQuadsC4 {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (hd : S.d = 4)
    (cA1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SMF2 S tk cA1.val))
    (cR0 : CacheVal (quadAt tk cTw.val 0))
    (cR1 : CacheVal (quadAt tk cTw.val 1))
    (cR2 : CacheVal (quadAt tk cTw.val 2))
    (cR3 : CacheVal (quadAt tk cTw.val 3)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  mkQuadsFrom cA1 cTw [cR0.val, cR1.val, cR2.val, cR3.val] (by
    rw [hd]
    change [cR0.val, cR1.val, cR2.val, cR3.val] =
      [quadAt tk cTw.val 0, quadAt tk cTw.val 1, quadAt tk cTw.val 2, quadAt tk cTw.val 3]
    rw [cR0.eq, cR1.eq, cR2.eq, cR3.eq])

def mkQuadsC10 {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (hd : S.d = 10)
    (cA1 : CacheVal (buildOrbitInput tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SMF2 S tk cA1.val))
    (cR0 : CacheVal (quadAt tk cTw.val 0)) (cR1 : CacheVal (quadAt tk cTw.val 1))
    (cR2 : CacheVal (quadAt tk cTw.val 2)) (cR3 : CacheVal (quadAt tk cTw.val 3))
    (cR4 : CacheVal (quadAt tk cTw.val 4)) (cR5 : CacheVal (quadAt tk cTw.val 5))
    (cR6 : CacheVal (quadAt tk cTw.val 6)) (cR7 : CacheVal (quadAt tk cTw.val 7))
    (cR8 : CacheVal (quadAt tk cTw.val 8)) (cR9 : CacheVal (quadAt tk cTw.val 9)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  mkQuadsFrom cA1 cTw
    [cR0.val, cR1.val, cR2.val, cR3.val, cR4.val, cR5.val, cR6.val, cR7.val, cR8.val, cR9.val] (by
    rw [hd]
    change [cR0.val, cR1.val, cR2.val, cR3.val, cR4.val, cR5.val, cR6.val, cR7.val, cR8.val, cR9.val] =
      [quadAt tk cTw.val 0, quadAt tk cTw.val 1, quadAt tk cTw.val 2, quadAt tk cTw.val 3, quadAt tk cTw.val 4,
       quadAt tk cTw.val 5, quadAt tk cTw.val 6, quadAt tk cTw.val 7, quadAt tk cTw.val 8, quadAt tk cTw.val 9]
    rw [cR0.eq, cR1.eq, cR2.eq, cR3.eq, cR4.eq, cR5.eq, cR6.eq, cR7.eq, cR8.eq, cR9.eq])

def checkOrbitEnvUniformFromQuads (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (qs : List (ℕ × ℕ × ℕ × ℕ))
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (Low43.CommonBands.repeatBits 128 (tierNC tk) 1) fun o =>
  load (stitchBandsF 128 lens wbs thetas) fun thrW =>
  loadQuadList qs fun qs =>
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    decide (thetas.length = lens.length) &&
    rows.all fun row =>
      decide (row.length = S.d) &&
      orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row

def mkEnvOrbitUniformOfDirect {tk : ℕ} (htk : tk < 4) (D : DirectOrbit tk)
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hok : checkOrbitEnvUniformFromQuads tk D.S (wbsValOf tk) (biasValOf tk) D.quads rows thetas = true) :
    EnvOrbit tk where
  f := D.f; S := D.S; ind := D.ind; rows := rows; thetaRows := List.replicate rows.length thetas
  sound := fun hHW => by
    refine ⟨D.data hHW, D.hf_eq hHW, D.hS_eq hHW, D.hind_eq hHW, orbitBandUniform_sound (bwOf tk) 1 (D.data hHW) rows thetas ?_⟩
    have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
    have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
    have hlen : (bwOf tk).lens = tierLens tk := by interval_cases tk <;> rfl
    have hwbs : (bwOf tk).wbs = wbsValOf tk := by interval_cases tk <;> rfl
    have hmaxW : (bwOf tk).maxW = 3350000 := by interval_cases tk <;> rfl
    unfold checkOrbitEnvUniformFromQuads at hok
    simp only [load_eq, loadQuadList_eq, stitchBandsF_eq, orbitRowRawOKF_eq htk] at hok
    unfold orbitBandUniformOK
    rw [hnw, hnc, hlen, hwbs, hmaxW, D.hS_eq hHW, D.hcap hHW, D.hpL hHW, D.hnL hHW, D.hpH hHW, D.hnH hHW, D.hbpL hHW, D.hbnL hHW, D.hbpH hHW, D.hbnH hHW]
    exact hok

def checkOrbitEnvUniformFromTw (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (tw : Cyclo43.CycloToom.Tower7)
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (Low43.CommonBands.repeatBits 128 (tierNC tk) 1) fun o =>
  load (stitchBandsF 128 lens wbs thetas) fun thrW =>
  loadQuadList (computeQuadsFromTower tk S tw) fun qs =>
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    decide (thetas.length = lens.length) &&
    rows.all fun row =>
      decide (row.length = S.d) &&
      orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row

def mkEnvOrbitUniformSplitA7 {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInput tk f bw H.word S ind))
    (c2 : CacheVal (towerA2 S tk c1.val))
    (c3 : CacheVal (towerA3 S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val))
    (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val))
    (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ)
    (tw : Cyclo43.CycloToom.Tower7)
    (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hok : checkOrbitEnvUniformFromTw tk S (wbsValOf tk) (biasValOf tk) tw rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniform H hbw25 hfw S hv L ind hhom rows thetas (by
    have htw : tw = buildTower7SMF2 S tk (buildOrbitInput tk f bw H.word S ind) := by
      rw [htwDef, c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq, c1.eq]
      unfold buildTower7SMF2; simp only [loadList_eq]
    unfold checkOrbitEnvUniformFromTw at hok
    unfold checkOrbitEnvUniformRaw computeOrbitQuads
    simp only [load_eq, loadTower7_eq, loadList_eq, loadQuadList_eq] at hok ⊢
    rw [← htw]; exact hok) hbw8

theorem rowCombGoF_congr : ∀ (row : List ℤ) (p1 n1 p2 n2 : List ℕ) (a b : ℕ),
    p1.length = row.length → n1.length = row.length →
    p2.length = row.length → n2.length = row.length →
    (∀ k < row.length, row.getD k 0 ≠ 0 → p1.getD k 0 = p2.getD k 0 ∧ n1.getD k 0 = n2.getD k 0) →
    rowCombGoF row p1 n1 a b = rowCombGoF row p2 n2 a b
  | [], [], [], [], [], _, _, _, _, _, _, _ => rfl
  | c :: cs, x1 :: ps1, y1 :: ns1, x2 :: ps2, y2 :: ns2, a, b, hp1, hn1, hp2, hn2, h => by
    unfold rowCombGoF
    simp only [load_eq]
    have htail : ∀ a' b', rowCombGoF cs ps1 ns1 a' b' = rowCombGoF cs ps2 ns2 a' b' := fun a' b' =>
      rowCombGoF_congr cs ps1 ns1 ps2 ns2 a' b' (by simpa using hp1) (by simpa using hn1)
        (by simpa using hp2) (by simpa using hn2) fun k hk hne =>
        h (k + 1) (Nat.succ_lt_succ hk) hne
    by_cases hc0 : c = 0
    · simp only [hc0, ite_true]; exact htail a b
    · have h0 := h 0 (Nat.zero_lt_succ _) hc0
      simp only [List.getD_cons_zero] at h0
      rw [h0.1, h0.2]
      simp only [hc0, ite_false]
      split_ifs <;> exact htail _ _

def rowsSupport27 (rows : List (List ℤ)) : Bool :=
  decide (rows.length = 27) &&
  (List.range 9).all fun i =>
    [i, i + 9, i + 18].all fun idx =>
      let row := rows.getD idx []
      decide (row.length = 18) &&
      (List.range 18).all fun k => decide (k = i ∨ k = i + 9 ∨ row.getD k 0 = 0)

def checkPair18 (tk : ℕ) (wbs : List ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (tw : Cyclo43.CycloToom.Tower7)
    (rows : List (List ℤ)) (thetas : List ℕ) (i : ℕ) : Bool :=
  let lens := tierLens tk; let cap := orbitCap tk
  load (Low43.CommonBands.repeatBits 128 (tierNC tk) 1) fun o =>
  load (stitchBandsF 128 lens wbs thetas) fun thrW =>
  loadQuad (quadAt tk tw i) fun qi =>
  loadQuad (quadAt tk tw (i + 9)) fun qj =>
    let qf (r : ℕ) : ℕ × ℕ × ℕ × ℕ := if r = i then qi else if r = i + 9 then qj else (0, 0, 0, 0)
    let qs := (List.range 18).map qf
    let pL := qs.map (·.1); let nL := qs.map (·.2.1)
    let pH := qs.map (·.2.2.1); let nH := qs.map (·.2.2.2)
    [rows.getD i [], rows.getD (i + 9) [], rows.getD (i + 18) []].all fun row =>
      decide (row.length = 18) &&
      orbitRowRawOKF o cap (listMax thetas) thrW pL nL pH nH bias.1 bias.2.1 bias.2.2.1 bias.2.2.2 row

def mkEnvOrbitUniform18 {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (hd : S.d = 18) (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInput tk f bw H.word S ind))
    (c2 : CacheVal (towerA2 S tk c1.val))
    (c3 : CacheVal (towerA3 S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val))
    (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val))
    (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hth : thetas.length = (tierLens tk).length)
    (hsupp : rowsSupport27 rows = true)
    (tw : Cyclo43.CycloToom.Tower7)
    (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hp0 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 0 = true)
    (hp1 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 1 = true)
    (hp2 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 2 = true)
    (hp3 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 3 = true)
    (hp4 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 4 = true)
    (hp5 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 5 = true)
    (hp6 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 6 = true)
    (hp7 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 7 = true)
    (hp8 : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas 8 = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniform H hbw25 hfw S hv L ind hhom rows thetas (by
    have htw : tw = buildTower7SMF2 S tk (buildOrbitInput tk f bw H.word S ind) := by
      rw [htwDef, c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq, c1.eq]
      unfold buildTower7SMF2; simp only [loadList_eq]
    unfold rowsSupport27 at hsupp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hsupp
    obtain ⟨hrlen, hsupp⟩ := hsupp
    unfold checkOrbitEnvUniformRaw computeOrbitQuads
    simp only [load_eq, loadQuadList_eq, loadList_eq, loadTower7_eq, ← htw, computeQuadsFromTower_eq_map_quadAt, hd,
      Bool.and_eq_true, decide_eq_true_eq, hth, true_and, List.all_eq_true]
    intro row hrow
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrow
    have hidx27 : idx < 27 := hrlen ▸ hidx
    set i := idx % 9
    have hi9 : i < 9 := Nat.mod_lt _ (by decide)
    have hidx_case : idx = i ∨ idx = i + 9 ∨ idx = i + 18 := by omega
    have hpi : checkPair18 tk (wbsValOf tk) (biasValOf tk) tw rows thetas i = true := by
      match hi : i with
      | 0 => exact hp0 | 1 => exact hp1 | 2 => exact hp2
      | 3 => exact hp3 | 4 => exact hp4 | 5 => exact hp5
      | 6 => exact hp6 | 7 => exact hp7 | 8 => exact hp8
      | _ + 9 => omega
    unfold checkPair18 at hpi
    simp only [load_eq, loadQuad_eq, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq] at hpi
    have hget : rows.getD idx [] = rows[idx] := List.getD_eq_getElem rows [] hidx
    have hmem3 : rows[idx] = rows.getD i [] ∨ rows[idx] = rows.getD (i + 9) [] ∨ rows[idx] = rows.getD (i + 18) [] := by
      rcases hidx_case with h | h | h
      · left; rw [← h, hget]
      · right; left; rw [← h, hget]
      · right; right; rw [← h, hget]
    obtain ⟨hrow_len, hok_row⟩ := hpi rows[idx] hmem3
    refine ⟨hrow_len, ?_⟩
    have hzero : ∀ k < rows[idx].length, rows[idx].getD k 0 ≠ 0 → k = i ∨ k = i + 9 := fun k hk hne => by
      have hk18 : k < 18 := hrow_len ▸ hk
      have hs := (hsupp i hi9 idx hidx_case).2 k hk18
      rw [hget] at hs
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    have hcomb_eq : ∀ (f1 f2 : (ℕ × ℕ × ℕ × ℕ) → ℕ) (bp bn : ℕ),
        rowCombWF (((List.range 18).map fun r => if r = i then quadAt tk tw i else if r = i + 9 then quadAt tk tw (i + 9) else (0, 0, 0, 0)).map f1)
                  (((List.range 18).map fun r => if r = i then quadAt tk tw i else if r = i + 9 then quadAt tk tw (i + 9) else (0, 0, 0, 0)).map f2) bp bn rows[idx] =
        rowCombWF (((List.range 18).map (quadAt tk tw)).map f1)
                  (((List.range 18).map (quadAt tk tw)).map f2) bp bn rows[idx] := fun f1 f2 bp bn => by
      unfold rowCombWF; simp only [loadPair_eq]
      rw [rowCombGoF_congr rows[idx] _ _
        (((List.range 18).map (quadAt tk tw)).map f1)
        (((List.range 18).map (quadAt tk tw)).map f2) 0 0
        (by simp [hrow_len]) (by simp [hrow_len]) (by simp [hrow_len]) (by simp [hrow_len]) fun k hk hne => by
          have hki := hzero k hk hne
          have hk18 : k < 18 := hrow_len ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk18, Option.map_some, Option.getD_some]
          rcases hki with rfl | rfl <;> simp]
    unfold orbitRowRawOKF at hok_row ⊢
    simp only [loadPair_eq] at hok_row ⊢
    split_ifs at hok_row ⊢
    rw [← hcomb_eq (·.1) (·.2.1), ← hcomb_eq (·.2.2.1) (·.2.2.2)]
    exact hok_row) hbw8


def smToNatMod (P : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then (1 <<< P) - p.2 else p.2

def biasA1SM (m1 bs1 : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then (if p.2 ≤ bs1 then bs1 - p.2 else m1 + 1 + bs1 - p.2) &&& m1
  else (p.2 + bs1) &&& m1

theorem biasA1SM_eq (P bs1 : ℕ) (p : Bool × ℕ) (hp : p.2 ≤ 2 ^ P) :
    biasA1SM ((1 <<< P) - 1) bs1 p = (smToNatMod P p + bs1) &&& ((1 <<< P) - 1) := by
  rcases p with ⟨neg, v⟩
  cases neg
  · rfl
  · unfold biasA1SM smToNatMod
    simp only [ite_true, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    have hpos : 0 < 2 ^ P := Nat.two_pow_pos P
    by_cases hle : v ≤ bs1
    · rw [ite_eq_left hle, show 2 ^ P - v + bs1 = (bs1 - v) + 2 ^ P by omega, Nat.add_mod_right]
    · rw [ite_eq_right hle, show 2 ^ P - 1 + 1 + bs1 - v = 2 ^ P - v + bs1 by omega]

def buildOrbitInputSM (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    List (Bool × ℕ) :=
  let n1 := tierN1 tk; let w := tierW tk; let rowW := bw * n1
  let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
  let cops := copRes f
  let cols := cops.map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  let biasC := 1 <<< 15
  load Hword fun hw =>
  load ((1 <<< rowW) - 1) fun rowMask =>
  load ((1 <<< (w * n1)) - 1) fun fullMask =>
  load (repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
  load (repeatBits w2 nHalf biasC) fun bHalf =>
  load (repeatBits w n1 biasC) fun biasW =>
  loadPairList (mkSpreadMasksL 17 w2 (2 * w)) fun sm =>
  loadList ((List.range cops.length).map fun j => (hw >>> (rowW * j)) &&& rowMask) fun rws =>
  loadList (rws.map fun rw => rw &&& mEv) fun evs =>
  loadList (rws.map fun rw => (rw >>> bw) &&& mEv) fun ods =>
    (List.range S.d).map fun r =>
      loadPair (accumPosNegL r (evs.zip cols) 0 0) fun accE =>
      loadPair (accumPosNegL r (ods.zip cols) 0 0) fun accO =>
      load (bHalf + accE.1 - accE.2) fun uE =>
      load (bHalf + accO.1 - accO.2) fun uO =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uE) fun sE =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uO) fun sO =>
      load ((sE + (sO <<< w)) &&& fullMask) fun sFull =>
        if biasW ≤ sFull then (false, sFull - biasW) else (true, biasW - sFull)

theorem buildOrbitInputSM_len (tk f bw Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    (buildOrbitInputSM tk f bw Hword S ind).length = S.d := by
  unfold buildOrbitInputSM; dsimp only
  simp only [load_eq, loadPairList_eq, loadList_eq, List.length_map, List.length_range]

private theorem sm_sub_lt {a b B P : ℕ} (ha : a < B) (hb : b < B) (hBP : B ≤ P) :
    (if b ≤ a then (false, a - b) else (true, b - a)).2 < P := by
  split_ifs <;> dsimp only <;> omega

private theorem sm_sub_mod_eq {a b B P : ℕ} (ha : a < B) (hb : b < B) (hBP : B ≤ 2 ^ P) :
    smToNatMod P (if b ≤ a then (false, a - b) else (true, b - a)) =
      (a + (1 <<< P) - b) &&& ((1 <<< P) - 1) := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  by_cases hle : b ≤ a
  · rw [ite_eq_left hle]; unfold smToNatMod; dsimp only; rw [ite_eq_right (by decide)]
    rw [show a + 2 ^ P - b = (a - b) + 2 ^ P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hle]; unfold smToNatMod; dsimp only; rw [ite_eq_left rfl, Nat.one_shiftLeft]
    rw [show a + 2 ^ P - b = 2 ^ P - (b - a) by omega, Nat.mod_eq_of_lt (by omega)]

theorem buildOrbitInputSM_lt {tk : ℕ} (htk : tk < 4) (f bw Hword : ℕ)
    (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    ∀ p ∈ buildOrbitInputSM tk f bw Hword S ind, p.2 < 2 ^ tierPrec tk 1 := by
  have hw_pos : 0 < tierW tk := by interval_cases tk <;> decide
  have hw15 : 15 < tierW tk := by interval_cases tk <;> decide
  have hn1_le : tierN1 tk ≤ tierLenK tk 1 := by interval_cases tk <;> decide
  have hpow_le : 2 ^ (tierW tk * tierN1 tk) ≤ 2 ^ tierPrec tk 1 :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (tierW tk) hn1_le)
  have hbW_lt : repeatBits (tierW tk) (tierN1 tk) (1 <<< 15) < 2 ^ (tierW tk * tierN1 tk) := by
    rw [repeatBits_packed hw_pos]
    exact packed_lt _ _ _ fun _ _ => by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hw15
  have hsFull_lt : ∀ x, x &&& ((1 <<< (tierW tk * tierN1 tk)) - 1) < 2 ^ (tierW tk * tierN1 tk) := fun x => by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold buildOrbitInputSM; dsimp only
  simp only [load_eq, loadPairList_eq, loadList_eq, List.mem_map]
  rintro p ⟨r, _, rfl⟩
  simp only [loadPair_eq]
  exact sm_sub_lt (hsFull_lt _) hbW_lt hpow_le

theorem buildOrbitInputSM_eq {tk : ℕ} (htk : tk < 4) (f bw Hword : ℕ)
    (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    (buildOrbitInputSM tk f bw Hword S ind).map (smToNatMod (tierPrec tk 1)) =
      buildOrbitInput tk f bw Hword S ind := by
  have hw_pos : 0 < tierW tk := by interval_cases tk <;> decide
  have hw15 : 15 < tierW tk := by interval_cases tk <;> decide
  have hn1_le : tierN1 tk ≤ tierLenK tk 1 := by interval_cases tk <;> decide
  have hpow_le : 2 ^ (tierW tk * tierN1 tk) ≤ 2 ^ tierPrec tk 1 :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (tierW tk) hn1_le)
  have hbW_lt : repeatBits (tierW tk) (tierN1 tk) (1 <<< 15) < 2 ^ (tierW tk * tierN1 tk) := by
    rw [repeatBits_packed hw_pos]
    exact packed_lt _ _ _ fun _ _ => by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hw15
  have hsFull_lt : ∀ x, x &&& ((1 <<< (tierW tk * tierN1 tk)) - 1) < 2 ^ (tierW tk * tierN1 tk) := fun x => by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold buildOrbitInputSM buildOrbitInput; dsimp only
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  dsimp only [Function.comp_def]
  simp only [loadPair_eq]
  exact sm_sub_mod_eq (hsFull_lt _) hbW_lt hpow_le

def evalSignedSM (cs : List ℤ) (vs : List (Bool × ℕ)) : Bool × ℕ :=
  loadPair (Cyclo43.CycloToom.dotSignedProd cs vs 0 0) fun pn =>
    if pn.2 ≤ pn.1 then (false, pn.1 - pn.2) else (true, pn.2 - pn.1)

def cycloSqSMF_SM (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) : List ℕ :=
  let M2 := M + S.sh
  load (1 <<< M2) fun pow2 =>
  load (pow2 - 1) fun mask2 =>
  load (if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2) fun inv =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedSM r A) fun evA =>
    loadBoolNatList (evA.map fun a => (false, (Nat.pow a.2 2) &&& mask2)) fun cs =>
      interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv S.combMat cs

def cycloMulSMF_SML (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) (B : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  load (1 <<< M2) fun pow2 =>
  load (pow2 - 1) fun mask2 =>
  load (if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2) fun inv =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedSM r A) fun evA =>
    loadBoolNatList (rows.map fun r => evalSignedF r B) fun evB =>
    loadBoolNatList (List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB) fun cs =>
      interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv S.combMat cs

def towerA2SM (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 : List (Bool × ℕ)) : List ℕ :=
  cycloSqSMF_SM S (tierPrec tk 2) a1

def towerA3SM (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 : List (Bool × ℕ)) (a2 : List ℕ) : List ℕ :=
  loadList (trimVecL (tierPrec tk 3) a2) fun t2 =>
    cycloMulSMF_SML S (tierPrec tk 3) a1 t2

private theorem dotSignedProd_spec_l : ∀ (cs : List ℤ) (vs : List (Bool × ℕ)) (p n : ℕ),
    ((Cyclo43.CycloToom.dotSignedProd cs vs p n).1 : ℤ) - ((Cyclo43.CycloToom.dotSignedProd cs vs p n).2 : ℤ) =
      (p : ℤ) - (n : ℤ) + Cyclo43.CycloToom.listDotSMZ cs vs
  | [], _, p, n => by simp [Cyclo43.CycloToom.dotSignedProd, Cyclo43.CycloToom.listDotSMZ]
  | _ :: _, [], p, n => by simp [Cyclo43.CycloToom.dotSignedProd, Cyclo43.CycloToom.listDotSMZ]
  | c :: cs, (neg, v) :: vs, p, n => by
    unfold Cyclo43.CycloToom.dotSignedProd Cyclo43.CycloToom.listDotSMZ
    by_cases hc0 : c = 0
    · simp only [hc0, ite_true, zero_mul, zero_add]; exact dotSignedProd_spec_l cs vs p n
    · simp only [hc0, ite_false]
      by_cases hpos : 0 < c
      · simp only [hpos, ite_true]
        cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, Cyclo43.CycloToom.smVal] <;>
          rw [dotSignedProd_spec_l cs vs] <;>
          (by_cases hc1 : c = 1
           · subst hc1; simp only [ite_true, Nat.cast_add]; ring
           · simp only [hc1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hpos.le]; ring)
      · simp only [hpos, ite_false]
        have hneg : 0 ≤ -c := by omega
        cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, Cyclo43.CycloToom.smVal] <;>
          rw [dotSignedProd_spec_l cs vs] <;>
          (by_cases hcm1 : c = -1
           · subst hcm1; simp only [ite_true, Nat.cast_add]; ring
           · simp only [hcm1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hneg]; ring)

private theorem listDotSMZ_eq_sum_l : ∀ (cs : List ℤ) (vs : List (Bool × ℕ)),
    cs.length = vs.length →
    Cyclo43.CycloToom.listDotSMZ cs vs =
      ∑ i ∈ range cs.length, cs.getD i 0 * Cyclo43.CycloToom.smVal (vs.getD i (false, 0))
  | [], [], _ => by simp [Cyclo43.CycloToom.listDotSMZ]
  | c :: cs, v :: vs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [Cyclo43.CycloToom.listDotSMZ, listDotSMZ_eq_sum_l cs vs hlen, List.length_cons, Finset.sum_range_succ']
    simp [List.getD]; ring

private theorem listDotNatZ_eq_sum_l : ∀ (cs : List ℤ) (vs : List ℕ),
    cs.length = vs.length →
    Cyclo43.CycloToom.listDotNatZ cs vs =
      ∑ i ∈ range cs.length, cs.getD i 0 * (vs.getD i 0 : ℤ)
  | [], [], _ => by simp [Cyclo43.CycloToom.listDotNatZ]
  | c :: cs, v :: vs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [Cyclo43.CycloToom.listDotNatZ, listDotNatZ_eq_sum_l cs vs hlen, List.length_cons, Finset.sum_range_succ']
    simp [List.getD]; ring

private theorem evalSignedSM_spec (cs : List ℤ) (vs : List (Bool × ℕ)) :
    Cyclo43.CycloToom.smVal (evalSignedSM cs vs) = Cyclo43.CycloToom.listDotSMZ cs vs := by
  unfold evalSignedSM Cyclo43.CycloToom.smVal; rw [loadPair_eq]
  set pn := Cyclo43.CycloToom.dotSignedProd cs vs 0 0
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) = Cyclo43.CycloToom.listDotSMZ cs vs := by
    have := dotSignedProd_spec_l cs vs 0 0; simpa [pn] using this
  by_cases hle : pn.2 ≤ pn.1
  · simp only [hle, ite_true, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub hle, hpn]
  · simp only [hle, ite_false, ite_true]; rw [Nat.cast_sub (by omega)]; linarith

private theorem dotSignedProd_mod_spec_l (M2 : ℕ) (cs : List ℤ) (vs : List (Bool × ℕ)) :
    let pn := Cyclo43.CycloToom.dotSignedProd cs vs 0 0
    let pm := pn.1 &&& ((1 <<< M2) - 1)
    let nm := pn.2 &&& ((1 <<< M2) - 1)
    let val := if nm ≤ pm then pm - nm else (1 <<< M2) + pm - nm
    val < 2 ^ M2 ∧ (val : ℤ) ≡ Cyclo43.CycloToom.listDotSMZ cs vs [ZMOD (2 ^ M2 : ℤ)] := by
  dsimp only
  set pn := Cyclo43.CycloToom.dotSignedProd cs vs 0 0
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hplt : pn.1 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hnlt : pn.2 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) = Cyclo43.CycloToom.listDotSMZ cs vs := by
    have := dotSignedProd_spec_l cs vs 0 0; simpa [pn] using this
  have hpmZ : ((pn.1 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.1 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    exact_mod_cast Nat.mod_modEq pn.1 (2 ^ M2)
  have hnmZ : ((pn.2 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.2 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    exact_mod_cast Nat.mod_modEq pn.2 (2 ^ M2)
  by_cases hle : pn.2 % 2 ^ M2 ≤ pn.1 % 2 ^ M2
  · simp only [hle, ite_true]; refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hle, ← hpn]; exact hpmZ.sub hnmZ
  · simp only [hle, ite_false]; refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hpn]
    exact (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩).trans (hpmZ.sub hnmZ)

private theorem smMul_modEq_l (M2 : ℕ) (a b : Bool × ℕ) :
    Cyclo43.CycloToom.smVal (a.1 != b.1, (a.2 * b.2) &&& ((1 <<< M2) - 1)) ≡
      Cyclo43.CycloToom.smVal a * Cyclo43.CycloToom.smVal b [ZMOD (2 ^ M2 : ℤ)] := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : (((a.2 * b.2) % 2 ^ M2 : ℕ) : ℤ) ≡ (a.2 : ℤ) * (b.2 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (a.2 * b.2) (2 ^ M2)
  rcases a with ⟨sa, va⟩; rcases b with ⟨sb, vb⟩
  cases sa <;> cases sb <;> simp only [Cyclo43.CycloToom.smVal, bne_self_eq_false, Bool.false_bne,
    Bool.bne_false, Bool.false_eq_true, ite_true, ite_false]
  · exact hmod
  · simpa only [mul_neg] using hmod.neg
  · simpa only [neg_mul] using hmod.neg
  · simpa only [neg_mul_neg] using hmod

private theorem cycloMulGen_coord_modEq {S : Cyclo43.CycloToom.CycloSpec}
    (hv : Cyclo43.CycloToom.validSpec S = true) (M : ℕ)
    (vA vB : ℕ → ℤ) (evA evB : List (Bool × ℕ))
    (hLenA : evA.length = 2 * S.d - 1) (hLenB : evB.length = 2 * S.d - 1)
    (hevA : ∀ t < 2 * S.d - 1, Cyclo43.CycloToom.smVal (evA.getD t (false, 0)) =
      ∑ a ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ a * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - a)) * vA a)
    (hevB : ∀ t < 2 * S.d - 1, Cyclo43.CycloToom.smVal (evB.getD t (false, 0)) =
      ∑ b ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ b * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - b)) * vB b) :
    let M2 := M + S.sh
    let pow2 := 1 <<< M2
    let mask2 := pow2 - 1
    let inv := if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2
    let cs := List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB
    let out := interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv S.combMat cs
    out.length = S.d ∧
    ∀ r < S.d, out.getD r 0 < 2 ^ M ∧
      ((out.getD r 0 : ℕ) : ℤ) ≡
        ∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (a + b)).getD r 0 * vA a * vB b [ZMOD (2 ^ M : ℤ)] := by
  obtain ⟨_, hdOdd, hodd, hpts, _, hcomb, hrowLen, hmat⟩ := Cyclo43.CycloToom.validSpec_unpack hv
  intro M2 pow2 mask2 inv cs out
  have hcsLen : cs.length = 2 * S.d - 1 := by simp [cs, hLenA, hLenB]
  have hcs : ∀ t < 2 * S.d - 1, Cyclo43.CycloToom.smVal (cs.getD t (false, 0)) ≡
      ∑ a ∈ range S.d, ∑ b ∈ range S.d,
        ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) * (vA a * vB b)
      [ZMOD (2 ^ M2 : ℤ)] := fun t ht => by
    have hg : cs.getD t (false, 0) =
        ((evA.getD t (false, 0)).1 != (evB.getD t (false, 0)).1,
         ((evA.getD t (false, 0)).2 * (evB.getD t (false, 0)).2) &&& mask2) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [cs, List.getElem_zipWith]
      rw [← List.getD_eq_getElem evA (false, 0) (by omega), ← List.getD_eq_getElem evB (false, 0) (by omega)]
    rw [hg]
    refine (smMul_modEq_l M2 _ _).trans ?_
    rw [hevA t ht, hevB t ht, Finset.sum_mul]
    have heq : (∑ a ∈ range S.d,
        (S.pts.getD t (0, 0)).1 ^ a * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - a) * vA a *
          ∑ b ∈ range S.d, (S.pts.getD t (0, 0)).1 ^ b * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - b) * vB b) =
        ∑ a ∈ range S.d, ∑ b ∈ range S.d,
          ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) * (vA a * vB b) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
      have ha' := mem_range.mp ha; have hb' := mem_range.mp hb
      have hexp : S.d - 1 - a + (S.d - 1 - b) = 2 * S.d - 2 - (a + b) := by omega
      rw [pow_add, ← hexp, pow_add]; ring
    rw [heq]
  refine ⟨by simp [out, interpSignedDivF, hcomb], fun r hr => ?_⟩
  have hout : out.getD r 0 =
      Cyclo43.CycloToom.exactDivOdd M2 S.sh S.dOdd inv
        (let pn := Cyclo43.CycloToom.dotSignedProd (S.combMat.getD r []) cs 0 0
         let pm := pn.1 &&& mask2; let nm := pn.2 &&& mask2
         if nm ≤ pm then pm - nm else pow2 + pm - nm) := by
    dsimp only [out]; unfold interpSignedDivF
    rw [List.getD_eq_getElem _ _ (by simp [hcomb, hr]), List.getElem_map,
      ← List.getD_eq_getElem S.combMat [] (by omega)]
    simp only [loadPair_eq, load_eq, exactDivOddL_eq]
  rw [hout]
  have hinvSpec : S.dOdd ≠ 1 → 2 ^ M2 * inv ≡ 1 [MOD S.dOdd] := fun hne => by
    dsimp only [inv]; rw [ite_eq_right hne]; exact Cyclo43.CycloToom.invTwoPowMod_spec hodd M2
  obtain ⟨hxlt, hxmod⟩ := dotSignedProd_mod_spec_l M2 (S.combMat.getD r []) cs
  have hdotEq : Cyclo43.CycloToom.listDotSMZ (S.combMat.getD r []) cs =
      ∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 * Cyclo43.CycloToom.smVal (cs.getD t (false, 0)) := by
    rw [listDotSMZ_eq_sum_l _ _ (by rw [hrowLen r hr, hcsLen]), hrowLen r hr]
  have hsumMod : (∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 * Cyclo43.CycloToom.smVal (cs.getD t (false, 0))) ≡
      ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
        (∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (a + b)).getD r 0 * vA a * vB b) [ZMOD (2 ^ M2 : ℤ)] := by
    have hstep : _ ≡ ∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 *
        (∑ a ∈ range S.d, ∑ b ∈ range S.d,
          ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) * (vA a * vB b))
        [ZMOD (2 ^ M2 : ℤ)] := Int.ModEq.sum fun t ht => (hcs t (mem_range.mp ht)).mul_left _
    refine hstep.trans ?_
    have heq : (∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 *
        (∑ a ∈ range S.d, ∑ b ∈ range S.d,
          ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) * (vA a * vB b))) =
        ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
          (∑ a ∈ range S.d, ∑ b ∈ range S.d,
            (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (a + b)).getD r 0 * vA a * vB b) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a + b < 2 * S.d - 1 := by have := mem_range.mp ha; have := mem_range.mp hb; omega
      calc ∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 *
            (((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) * (vA a * vB b))
          = (∑ t ∈ range (2 * S.d - 1), (S.combMat.getD r []).getD t 0 *
              ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b)))) * (vA a * vB b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) * (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (a + b)).getD r 0 * (vA a * vB b) := by
            rw [hmat r hr (a + b) hab]
        _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) * ((Cyclo43.CycloToom.redCol S.d S.phiCoeffs (a + b)).getD r 0 * vA a * vB b) := by ring
    rw [heq]
  exact Cyclo43.CycloToom.exactDivOdd_spec hdOdd hodd hinvSpec hxlt (hxmod.trans (hdotEq ▸ hsumMod))

private theorem smVal_modEq_smToNatMod (P : ℕ) (p : Bool × ℕ) (hp : p.2 < 2 ^ P) :
    Cyclo43.CycloToom.smVal p ≡ (smToNatMod P p : ℤ) [ZMOD (2 ^ P : ℤ)] := by
  rcases p with ⟨neg, v⟩
  cases neg
  · rfl
  · unfold Cyclo43.CycloToom.smVal smToNatMod; dsimp only at hp ⊢
    simp only [ite_true, Nat.one_shiftLeft]
    rw [Nat.cast_sub (le_of_lt hp), Nat.cast_pow, Nat.cast_ofNat]
    exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

private theorem list_eq_of_modEq {M : ℕ} {L1 L2 : List ℕ} (hlen : L1.length = L2.length)
    (h1 : ∀ r < L1.length, L1.getD r 0 < 2 ^ M)
    (h2 : ∀ r < L1.length, L2.getD r 0 < 2 ^ M)
    (hmod : ∀ r < L1.length, (L1.getD r 0 : ℤ) ≡ (L2.getD r 0 : ℤ) [ZMOD (2 ^ M : ℤ)]) :
    L1 = L2 := by
  refine List.ext_getElem hlen fun r hr1 hr2 => ?_
  have hg1 := List.getD_eq_getElem L1 0 hr1
  have hg2 := List.getD_eq_getElem L2 0 hr2
  have hm := hmod r hr1; rw [hg1, hg2] at hm
  have hlt1 := h1 r hr1; rw [hg1] at hlt1
  have hlt2 := h2 r hr1; rw [hg2] at hlt2
  have hnm : L1[r] % 2 ^ M = L2[r] % 2 ^ M := by exact_mod_cast hm
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnm
  exact hnm

private theorem evalRow_sm_eq {S : Cyclo43.CycloToom.CycloSpec} (hpts : S.pts.length = 2 * S.d - 1)
    {A : List (Bool × ℕ)} (hA : A.length = S.d) :
    let evA := (S.pts.map (Cyclo43.CycloToom.evalRow S.d)).map fun r => evalSignedSM r A
    evA.length = 2 * S.d - 1 ∧
    ∀ t < 2 * S.d - 1, Cyclo43.CycloToom.smVal (evA.getD t (false, 0)) =
      ∑ a ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ a * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - a)) *
        Cyclo43.CycloToom.smVal (A.getD a (false, 0)) := by
  refine ⟨by simp [hpts], fun t ht => ?_⟩
  have ht' : t < S.pts.length := hpts.symm ▸ ht
  rw [List.getD_eq_getElem _ _ (by simp [hpts, ht]), List.getElem_map, List.getElem_map,
    ← List.getD_eq_getElem S.pts (0, 0) ht', evalSignedSM_spec,
    listDotSMZ_eq_sum_l _ _ (by simp [Cyclo43.CycloToom.evalRow, hA])]
  simp only [Cyclo43.CycloToom.evalRow, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  rw [List.getD_eq_getElem _ _ (by simp [ha']), List.getElem_map, List.getElem_range]

private theorem evalRow_nat_eq {S : Cyclo43.CycloToom.CycloSpec} (hpts : S.pts.length = 2 * S.d - 1)
    {B : List ℕ} (hB : B.length = S.d) :
    let evB := (S.pts.map (Cyclo43.CycloToom.evalRow S.d)).map fun r => evalSignedF r B
    evB.length = 2 * S.d - 1 ∧
    ∀ t < 2 * S.d - 1, Cyclo43.CycloToom.smVal (evB.getD t (false, 0)) =
      ∑ b ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ b * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - b)) *
        (B.getD b 0 : ℤ) := by
  refine ⟨by simp [hpts], fun t ht => ?_⟩
  have ht' : t < S.pts.length := hpts.symm ▸ ht
  rw [List.getD_eq_getElem _ _ (by simp [hpts, ht]), List.getElem_map, List.getElem_map,
    ← List.getD_eq_getElem S.pts (0, 0) ht']
  have hev : evalSignedF (Cyclo43.CycloToom.evalRow S.d (S.pts.getD t (0, 0))) B =
      Cyclo43.CycloToom.evalSigned (Cyclo43.CycloToom.evalRow S.d (S.pts.getD t (0, 0))) B := by
    unfold evalSignedF Cyclo43.CycloToom.evalSigned; rw [loadPair_eq]
  rw [hev, Cyclo43.CycloToom.evalSigned_spec, listDotNatZ_eq_sum_l _ _ (by simp [Cyclo43.CycloToom.evalRow, hB])]
  simp only [Cyclo43.CycloToom.evalRow, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := mem_range.mp hb
  rw [List.getD_eq_getElem _ _ (by simp [hb']), List.getElem_map, List.getElem_range]

theorem cycloMulSMF_SML_eq {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    {M P : ℕ} (hMP : M ≤ P) {A : List (Bool × ℕ)} {B : List ℕ}
    (hA : A.length = S.d) (hAlt : ∀ p ∈ A, p.2 < 2 ^ P) (hB : B.length = S.d) :
    cycloMulSMF_SML S M A B =
      cycloMulSMF S M (trimVecL M (A.map (smToNatMod P))) B := by
  have hpts := (Cyclo43.CycloToom.validSpec_unpack hv).2.2.2.1
  set A' := trimVecL M (A.map (smToNatMod P))
  have hA'len : A'.length = S.d := by simp [A', trimVecL, load_eq, hA]
  have hL := cycloMulGen_coord_modEq hv M (fun a => Cyclo43.CycloToom.smVal (A.getD a (false, 0)))
    (fun b => (B.getD b 0 : ℤ)) _ _ (evalRow_sm_eq hpts hA).1 (evalRow_nat_eq hpts hB).1
    (evalRow_sm_eq hpts hA).2 (evalRow_nat_eq hpts hB).2
  have hR := cycloMulGen_coord_modEq hv M (fun a => (A'.getD a 0 : ℤ))
    (fun b => (B.getD b 0 : ℤ)) _ _ (evalRow_nat_eq hpts hA'len).1 (evalRow_nat_eq hpts hB).1
    (evalRow_nat_eq hpts hA'len).2 (evalRow_nat_eq hpts hB).2
  unfold cycloMulSMF_SML cycloMulSMF; dsimp only
  simp only [load_eq, loadBoolNatList_eq]
  have hAmod : ∀ a < S.d, Cyclo43.CycloToom.smVal (A.getD a (false, 0)) ≡ (A'.getD a 0 : ℤ) [ZMOD (2 ^ M : ℤ)] := fun a ha => by
    have haA : a < A.length := hA.symm ▸ ha
    have hmem : A.getD a (false, 0) ∈ A := by rw [List.getD_eq_getElem _ _ haA]; exact List.getElem_mem haA
    have h1 := (smVal_modEq_smToNatMod P _ (hAlt _ hmem)).of_dvd (pow_dvd_pow (2 : ℤ) hMP)
    have h2 : A'.getD a 0 = smToNatMod P (A.getD a (false, 0)) % 2 ^ M := by
      dsimp only [A']; unfold trimVecL; rw [load_eq]
      rw [List.getD_eq_getElem _ _ (by simp [hA, ha]), List.getElem_map, List.getElem_map,
        ← List.getD_eq_getElem A (false, 0) haA, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2]
    exact h1.trans (by exact_mod_cast (Nat.mod_modEq _ (2 ^ M)).symm)
  refine list_eq_of_modEq (hL.1.trans hR.1.symm) (fun r hr => (hL.2 r (hL.1 ▸ hr)).1)
    (fun r hr => (hR.2 r (hL.1 ▸ hr)).1) fun r hr => ?_
  have hr' : r < S.d := hL.1 ▸ hr
  refine ((hL.2 r hr').2.trans ?_).trans (hR.2 r hr').2.symm
  refine Int.ModEq.sum fun a ha => Int.ModEq.sum fun b _ => ?_
  exact ((hAmod a (mem_range.mp ha)).mul_left _).mul_right _

theorem cycloSqSMF_SM_eq {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    {M P : ℕ} (hMP : M ≤ P) {A : List (Bool × ℕ)}
    (hA : A.length = S.d) (hAlt : ∀ p ∈ A, p.2 < 2 ^ P) :
    cycloSqSMF_SM S M A =
      cycloSqSMF S M (trimVecL M (A.map (smToNatMod P))) := by
  have hpts := (Cyclo43.CycloToom.validSpec_unpack hv).2.2.2.1
  set A' := trimVecL M (A.map (smToNatMod P))
  have hA'len : A'.length = S.d := by simp [A', trimVecL, load_eq, hA]
  have hzip : ∀ (l : List (Bool × ℕ)) (mask2 : ℕ),
      List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) l l =
        l.map fun a => (false, (Nat.pow a.2 2) &&& mask2) := fun l mask2 => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih, Nat.pow_two]
  have hL := cycloMulGen_coord_modEq hv M (fun a => Cyclo43.CycloToom.smVal (A.getD a (false, 0)))
    (fun b => Cyclo43.CycloToom.smVal (A.getD b (false, 0))) _ _ (evalRow_sm_eq hpts hA).1 (evalRow_sm_eq hpts hA).1
    (evalRow_sm_eq hpts hA).2 (evalRow_sm_eq hpts hA).2
  have hR := cycloMulGen_coord_modEq hv M (fun a => (A'.getD a 0 : ℤ))
    (fun b => (A'.getD b 0 : ℤ)) _ _ (evalRow_nat_eq hpts hA'len).1 (evalRow_nat_eq hpts hA'len).1
    (evalRow_nat_eq hpts hA'len).2 (evalRow_nat_eq hpts hA'len).2
  unfold cycloSqSMF_SM cycloSqSMF; dsimp only
  simp only [load_eq, loadBoolNatList_eq]
  rw [← hzip, ← hzip]
  have hAmod : ∀ a < S.d, Cyclo43.CycloToom.smVal (A.getD a (false, 0)) ≡ (A'.getD a 0 : ℤ) [ZMOD (2 ^ M : ℤ)] := fun a ha => by
    have haA : a < A.length := hA.symm ▸ ha
    have hmem : A.getD a (false, 0) ∈ A := by rw [List.getD_eq_getElem _ _ haA]; exact List.getElem_mem haA
    have h1 := (smVal_modEq_smToNatMod P _ (hAlt _ hmem)).of_dvd (pow_dvd_pow (2 : ℤ) hMP)
    have h2 : A'.getD a 0 = smToNatMod P (A.getD a (false, 0)) % 2 ^ M := by
      dsimp only [A']; unfold trimVecL; rw [load_eq]
      rw [List.getD_eq_getElem _ _ (by simp [hA, ha]), List.getElem_map, List.getElem_map,
        ← List.getD_eq_getElem A (false, 0) haA, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2]
    exact h1.trans (by exact_mod_cast (Nat.mod_modEq _ (2 ^ M)).symm)
  refine list_eq_of_modEq (hL.1.trans hR.1.symm) (fun r hr => (hL.2 r (hL.1 ▸ hr)).1)
    (fun r hr => (hR.2 r (hL.1 ▸ hr)).1) fun r hr => ?_
  have hr' : r < S.d := hL.1 ▸ hr
  refine ((hL.2 r hr').2.trans ?_).trans (hR.2 r hr').2.symm
  refine Int.ModEq.sum fun a ha => Int.ModEq.sum fun b hb => ?_
  exact ((hAmod a (mem_range.mp ha)).mul_left _).mul (hAmod b (mem_range.mp hb))

theorem towerA2SM_eq {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    {tk : ℕ} (htk : tk < 4) {a1 : List (Bool × ℕ)} (hA : a1.length = S.d)
    (hAlt : ∀ p ∈ a1, p.2 < 2 ^ tierPrec tk 1) :
    towerA2SM S tk a1 = towerA2 S tk (a1.map (smToNatMod (tierPrec tk 1))) := by
  have h21 : tierPrec tk 2 ≤ tierPrec tk 1 := by interval_cases tk <;> decide
  unfold towerA2SM towerA2; rw [loadList_eq]
  exact cycloSqSMF_SM_eq hv h21 hA hAlt

theorem towerA3SM_eq {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    {tk : ℕ} (htk : tk < 4) {a1 : List (Bool × ℕ)} {a2 : List ℕ}
    (hA : a1.length = S.d) (hAlt : ∀ p ∈ a1, p.2 < 2 ^ tierPrec tk 1) (h2 : a2.length = S.d) :
    towerA3SM S tk a1 a2 = towerA3 S tk (a1.map (smToNatMod (tierPrec tk 1))) a2 := by
  have h31 : tierPrec tk 3 ≤ tierPrec tk 1 := by interval_cases tk <;> decide
  unfold towerA3SM towerA3; simp only [loadList_eq]
  have ht2len : (trimVecL (tierPrec tk 3) a2).length = S.d := by simp [trimVecL, load_eq, h2]
  exact cycloMulSMF_SML_eq hv h31 hA hAlt ht2len

def evalSqSM (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) : List (Bool × ℕ) :=
  let M2 := M + S.sh
  load ((1 <<< M2) - 1) fun mask2 =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedSM r A) fun evA =>
      evA.map fun a => (false, (Nat.pow a.2 2) &&& mask2)

def evalSqF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List ℕ) : List (Bool × ℕ) :=
  let M2 := M + S.sh
  load ((1 <<< M2) - 1) fun mask2 =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedF r A) fun evA =>
      evA.map fun a => (false, (Nat.pow a.2 2) &&& mask2)

def evalMulSML (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) (B : List ℕ) : List (Bool × ℕ) :=
  let M2 := M + S.sh
  load ((1 <<< M2) - 1) fun mask2 =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedSM r A) fun evA =>
    loadBoolNatList (rows.map fun r => evalSignedF r B) fun evB =>
      List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB

def evalMulF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A B : List ℕ) : List (Bool × ℕ) :=
  let M2 := M + S.sh
  load ((1 <<< M2) - 1) fun mask2 =>
    let rows := S.pts.map (Cyclo43.CycloToom.evalRow S.d)
    loadBoolNatList (rows.map fun r => evalSignedF r A) fun evA =>
    loadBoolNatList (rows.map fun r => evalSignedF r B) fun evB =>
      List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB

def interpSliceF (S : Cyclo43.CycloToom.CycloSpec) (M start len : ℕ) (cs : List (Bool × ℕ)) : List ℕ :=
  let M2 := M + S.sh
  load (1 <<< M2) fun pow2 =>
  load (pow2 - 1) fun mask2 =>
  load (if S.dOdd = 1 then 0 else Cyclo43.CycloToom.invTwoPowMod S.dOdd M2) fun inv =>
    interpSignedDivF M2 pow2 mask2 S.sh S.dOdd inv ((S.combMat.drop start).take len) cs

theorem interpSliceF_append (S : Cyclo43.CycloToom.CycloSpec) (M a b c : ℕ) (cs : List (Bool × ℕ)) :
    interpSliceF S M a b cs ++ interpSliceF S M (a + b) c cs = interpSliceF S M a (b + c) cs := by
  unfold interpSliceF interpSignedDivF; simp only [load_eq, ← List.map_append]
  congr 1
  rw [← List.drop_drop, ← List.take_add]

theorem interpSliceF_full_sqSM (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) :
    interpSliceF S M 0 S.combMat.length (evalSqSM S M A) = cycloSqSMF_SM S M A := by
  unfold interpSliceF evalSqSM cycloSqSMF_SM; simp only [load_eq, loadBoolNatList_eq, List.drop_zero, List.take_length]

theorem interpSliceF_full_mulSML (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List (Bool × ℕ)) (B : List ℕ) :
    interpSliceF S M 0 S.combMat.length (evalMulSML S M A B) = cycloMulSMF_SML S M A B := by
  unfold interpSliceF evalMulSML cycloMulSMF_SML; simp only [load_eq, loadBoolNatList_eq, List.drop_zero, List.take_length]

theorem interpSliceF_full_sqF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A : List ℕ) :
    interpSliceF S M 0 S.combMat.length (evalSqF S M A) = cycloSqSMF S M A := by
  unfold interpSliceF evalSqF cycloSqSMF; simp only [load_eq, loadBoolNatList_eq, List.drop_zero, List.take_length]

theorem interpSliceF_full_mulF (S : Cyclo43.CycloToom.CycloSpec) (M : ℕ) (A B : List ℕ) :
    interpSliceF S M 0 S.combMat.length (evalMulF S M A B) = cycloMulSMF S M A B := by
  unfold interpSliceF evalMulF cycloMulSMF; simp only [load_eq, loadBoolNatList_eq, List.drop_zero, List.take_length]

structure Tower7SM where
  p1 : List (Bool × ℕ)
  p2 : List ℕ
  p3 : List ℕ
  p4 : List ℕ
  p5 : List ℕ
  p6 : List ℕ
  p7 : List ℕ

def loadTower7SM {α : Type} (tw : Tower7SM) (k : Tower7SM → α) : α :=
  loadBoolNatList tw.p1 fun p1 =>
  loadList tw.p2 fun p2 =>
  loadList tw.p3 fun p3 =>
  loadList tw.p4 fun p4 =>
  loadList tw.p5 fun p5 =>
  loadList tw.p6 fun p6 =>
  loadList tw.p7 fun p7 =>
    k ⟨p1, p2, p3, p4, p5, p6, p7⟩

theorem loadTower7SM_eq {α : Type} (tw : Tower7SM) (k : Tower7SM → α) :
    loadTower7SM tw k = k tw := by
  cases tw; unfold loadTower7SM; simp only [loadBoolNatList_eq, loadList_eq]

def buildTower7SM (S : Cyclo43.CycloToom.CycloSpec) (tk : ℕ) (a1 : List (Bool × ℕ)) : Tower7SM :=
  loadBoolNatList a1 fun a1 =>
  loadList (towerA2SM S tk a1) fun a2 =>
  loadList (towerA3SM S tk a1 a2) fun a3 =>
  loadList (towerA4 S tk a2) fun a4 =>
  loadList (towerA5 S tk a2 a3) fun a5 =>
  loadList (towerA6 S tk a3) fun a6 =>
  loadList (towerA7 S tk a3 a4) fun a7 =>
    ⟨a1, a2, a3, a4, a5, a6, a7⟩

structure QuadCtx where
  w : ℕ
  nc : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
  bs1 : ℕ
  bs2 : ℕ
  bs3 : ℕ
  bs4 : ℕ
  bs5 : ℕ
  bs6 : ℕ
  bs7 : ℕ
  mLow : ℕ
  meo : ℕ
  o128 : ℕ
  mask128cc : ℕ
  sm : List (ℕ × ℕ)
  fm : List (ℕ × ℕ)

def withQuadCtx {α : Type} (tk : ℕ) (k : QuadCtx → α) : α :=
  let w := tierW tk; let b := 1 <<< (w - 1); let cc := tierCC tk; let nc := (cc + 16383) / 16384
  let sw := if tierStride tk = 1 then w else 2 * w
  load ((1 <<< tierPrec tk 1) - 1) fun m1 => load ((1 <<< tierPrec tk 2) - 1) fun m2 =>
  load ((1 <<< tierPrec tk 3) - 1) fun m3 => load ((1 <<< tierPrec tk 4) - 1) fun m4 =>
  load ((1 <<< tierPrec tk 5) - 1) fun m5 => load ((1 <<< tierPrec tk 6) - 1) fun m6 =>
  load ((1 <<< tierPrec tk 7) - 1) fun m7 =>
  load (repeatBits w (tierLenK tk 1) b) fun bs1 =>
  load (bs1 &&& m2) fun bs2 => load (bs1 &&& m3) fun bs3 =>
  load (bs1 &&& m4) fun bs4 => load (bs1 &&& m5) fun bs5 =>
  load (bs1 &&& m6) fun bs6 => load (bs1 &&& m7) fun bs7 =>
  load (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBits (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBits 128 (cc + 1) 1) fun o128 =>
  load ((1 <<< (128 * cc)) - 1) fun mask128cc =>
  loadPairList (mkSpreadMasksL 14 sw 128) fun sm =>
  loadPairList (mkFastMasksL (tierD tk) 128) fun fm =>
    k ⟨w, nc, m1, m2, m3, m4, m5, m6, m7, bs1, bs2, bs3, bs4, bs5, bs6, bs7, mLow, meo, o128, mask128cc, sm, fm⟩

def mkQuadCtx (tk : ℕ) : QuadCtx := withQuadCtx tk id

theorem withQuadCtx_eq {α : Type} (tk : ℕ) (k : QuadCtx → α) :
    withQuadCtx tk k = k (mkQuadCtx tk) := by
  unfold mkQuadCtx withQuadCtx; simp only [load_eq, loadPairList_eq, id]

def quadAtSMWith (tk : ℕ) (ctx : QuadCtx) (tw : Tower7SM) (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  load (biasA1SM ctx.m1 ctx.bs1 (tw.p1.getD r (false, 0))) fun x1 =>
  load ((tw.p2.getD r 0 + ctx.bs2) &&& ctx.m2) fun x2 =>
  load ((tw.p3.getD r 0 + ctx.bs3) &&& ctx.m3) fun x3 =>
  load ((tw.p4.getD r 0 + ctx.bs4) &&& ctx.m4) fun x4 =>
  load ((tw.p5.getD r 0 + ctx.bs5) &&& ctx.m5) fun x5 =>
  load ((tw.p6.getD r 0 + ctx.bs6) &&& ctx.m6) fun x6 =>
  load ((tw.p7.getD r 0 + ctx.bs7) &&& ctx.m7) fun x7 =>
    momentPipeFastV2With tk ctx.w ctx.nc ctx.mLow ctx.meo ctx.o128 ctx.mask128cc ctx.sm ctx.fm x1 x2 x3 x4 x5 x6 x7

def quadAtSM (tk : ℕ) (tw : Tower7SM) (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  withQuadCtx tk fun ctx => quadAtSMWith tk ctx tw r

def computeQuadsFromTowerSM (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (tw : Tower7SM) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  loadTower7SM tw fun tw =>
  withQuadCtx tk fun ctx =>
    (List.range S.d).map fun r => quadAtSMWith tk ctx tw r

def computeOrbitQuadsSM (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  loadBoolNatList (buildOrbitInputSM tk f bw Hword S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
    computeQuadsFromTowerSM tk S tw

def Tower7SM.toTower7 (tk : ℕ) (tw : Tower7SM) : Cyclo43.CycloToom.Tower7 :=
  ⟨tw.p1.map (smToNatMod (tierPrec tk 1)), tw.p2, tw.p3, tw.p4, tw.p5, tw.p6, tw.p7⟩

theorem computeQuadsFromTowerSM_eq (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (tw : Tower7SM)
    (h1lt : ∀ p ∈ tw.p1, p.2 ≤ 2 ^ tierPrec tk 1) :
    computeQuadsFromTowerSM tk S tw = computeQuadsFromTower tk S (tw.toTower7 tk) := by
  unfold computeQuadsFromTowerSM computeQuadsFromTower withQuadCtx quadAtSMWith Tower7SM.toTower7
  dsimp only
  simp only [loadTower7SM_eq, loadTower7_eq, load_eq, loadPairList_eq]
  refine List.map_congr_left fun r _ => ?_
  have hget : (tw.p1.map (smToNatMod (tierPrec tk 1))).getD r 0 =
      smToNatMod (tierPrec tk 1) (tw.p1.getD r (false, 0)) := by
    by_cases hr : r < tw.p1.length
    · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getD_eq_getElem _ _ hr]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; rfl
  have hp : (tw.p1.getD r (false, 0)).2 ≤ 2 ^ tierPrec tk 1 := by
    by_cases hr : r < tw.p1.length
    · rw [List.getD_eq_getElem _ _ hr]; exact h1lt _ (List.getElem_mem hr)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  rw [hget, biasA1SM_eq _ _ _ hp]

theorem buildTower7SM_toTower7 {S : Cyclo43.CycloToom.CycloSpec} (hv : Cyclo43.CycloToom.validSpec S = true)
    {tk : ℕ} (htk : tk < 4) {a1 : List (Bool × ℕ)} (hA : a1.length = S.d)
    (hAlt : ∀ p ∈ a1, p.2 < 2 ^ tierPrec tk 1) :
    (buildTower7SM S tk a1).toTower7 tk = buildTower7SMF2 S tk (a1.map (smToNatMod (tierPrec tk 1))) := by
  unfold buildTower7SM buildTower7SMF2 Tower7SM.toTower7
  simp only [loadBoolNatList_eq, loadList_eq]
  have h2 := towerA2SM_eq hv htk hA hAlt
  have ha2len : (towerA2SM S tk a1).length = S.d := by
    rw [h2]; unfold towerA2 cycloSqSMF interpSignedDivF
    simp only [loadList_eq, load_eq, loadBoolNatList_eq, List.length_map]
    exact (Cyclo43.CycloToom.validSpec_unpack hv).2.2.2.2.2.1
  have h3 := towerA3SM_eq hv htk hA hAlt ha2len
  rw [h2] at h3 ⊢
  rw [h3]

theorem computeOrbitQuadsSM_eq {tk : ℕ} (htk : tk < 4) (f bw Hword : ℕ)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true) (ind : ℕ → ℕ) :
    computeOrbitQuadsSM tk f bw Hword S ind = computeOrbitQuads tk f bw Hword S ind := by
  unfold computeOrbitQuadsSM computeOrbitQuads
  simp only [loadBoolNatList_eq, loadTower7SM_eq, loadList_eq, loadTower7_eq]
  have hlen := buildOrbitInputSM_len tk f bw Hword S ind
  have hlt := buildOrbitInputSM_lt htk f bw Hword S ind
  have h1lt : ∀ p ∈ (buildTower7SM S tk (buildOrbitInputSM tk f bw Hword S ind)).p1, p.2 ≤ 2 ^ tierPrec tk 1 := by
    unfold buildTower7SM; simp only [loadBoolNatList_eq, loadList_eq]; exact fun p hp => (hlt p hp).le
  rw [computeQuadsFromTowerSM_eq tk S _ h1lt, buildTower7SM_toTower7 hv htk hlen hlt, buildOrbitInputSM_eq htk]



def mkTower7SMC {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (c1 : CacheVal (buildOrbitInputSM tk f bw Hword S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val))
    (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val))
    (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val))
    (c7 : CacheVal (towerA7 S tk c3.val c4.val)) :
    CacheVal (buildTower7SM S tk c1.val) :=
  ⟨⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩, by
    rw [c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq]
    unfold buildTower7SM; simp only [loadBoolNatList_eq, loadList_eq]⟩

def mkInterp2 {S : Cyclo43.CycloToom.CycloSpec} {M k1 k2 : ℕ} {cs : List (Bool × ℕ)}
    (hlen : k1 + k2 = S.combMat.length)
    (c0 : CacheVal (interpSliceF S M 0 k1 cs))
    (c1 : CacheVal (interpSliceF S M k1 k2 cs)) :
    CacheVal (interpSliceF S M 0 S.combMat.length cs) :=
  ⟨c0.val ++ c1.val, by
    have h := interpSliceF_append S M 0 k1 k2 cs
    rw [Nat.zero_add, hlen] at h
    rw [c0.eq, c1.eq, h]⟩

def mkInterp3 {S : Cyclo43.CycloToom.CycloSpec} {M k1 k2 k3 : ℕ} {cs : List (Bool × ℕ)}
    (hlen : k1 + k2 + k3 = S.combMat.length)
    (c0 : CacheVal (interpSliceF S M 0 k1 cs))
    (c1 : CacheVal (interpSliceF S M k1 k2 cs))
    (c2 : CacheVal (interpSliceF S M (k1 + k2) k3 cs)) :
    CacheVal (interpSliceF S M 0 S.combMat.length cs) :=
  ⟨c0.val ++ c1.val ++ c2.val, by
    have h1 := interpSliceF_append S M 0 k1 k2 cs
    rw [Nat.zero_add] at h1
    have h2 := interpSliceF_append S M 0 (k1 + k2) k3 cs
    rw [Nat.zero_add, hlen] at h2
    rw [c0.eq, c1.eq, c2.eq, h1, h2]⟩

def mkTowerA2FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a1 : List (Bool × ℕ)}
    (cEv : CacheVal (evalSqSM S (tierPrec tk 2) a1))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 2) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA2SM S tk a1) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_sqSM]; rfl⟩

def mkTowerA3FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a1 : List (Bool × ℕ)} {a2 : List ℕ}
    (cEv : CacheVal (evalMulSML S (tierPrec tk 3) a1 (trimVecL (tierPrec tk 3) a2)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 3) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA3SM S tk a1 a2) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_mulSML]; unfold towerA3SM; rw [loadList_eq]⟩

def mkTowerA4FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a2 : List ℕ}
    (cEv : CacheVal (evalSqF S (tierPrec tk 4) (trimVecL (tierPrec tk 4) a2)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 4) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA4 S tk a2) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_sqF]; unfold towerA4; rw [loadList_eq]⟩

def quadPairSM (tk : ℕ) (tw : Tower7SM) (r0 r1 : ℕ) : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) :=
  withQuadCtx tk fun ctx =>
  loadQuad (quadAtSMWith tk ctx tw r0) fun q0 =>
  loadQuad (quadAtSMWith tk ctx tw r1) fun q1 => (q0, q1)

theorem quadPairSM_eq (tk : ℕ) (tw : Tower7SM) (r0 r1 : ℕ) :
    quadPairSM tk tw r0 r1 = (quadAtSM tk tw r0, quadAtSM tk tw r1) := by
  unfold quadPairSM quadAtSM withQuadCtx; simp only [load_eq, loadPairList_eq, loadQuad_eq]

theorem computeQuadsFromTowerSM_eq_map_quadAtSM (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (tw : Tower7SM) :
    computeQuadsFromTowerSM tk S tw = (List.range S.d).map (quadAtSM tk tw) := by
  unfold computeQuadsFromTowerSM quadAtSM withQuadCtx
  simp only [loadTower7SM_eq, load_eq, loadPairList_eq]

def mkQuadsSMFrom {tk f bw : ℕ} {Hword : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    (htk : tk < 4) (hv : Cyclo43.CycloToom.validSpec S = true)
    (cA1 : CacheVal (buildOrbitInputSM tk f bw Hword S ind))
    (cTw : CacheVal (buildTower7SM S tk cA1.val))
    (qs : List (ℕ × ℕ × ℕ × ℕ))
    (hqs : qs = (List.range S.d).map (quadAtSM tk cTw.val)) :
    CacheVal (computeOrbitQuads tk f bw Hword S ind) :=
  ⟨qs, by
    rw [← computeOrbitQuadsSM_eq htk f bw Hword S hv ind]
    unfold computeOrbitQuadsSM
    simp only [loadBoolNatList_eq, loadTower7SM_eq, ← cA1.eq, ← cTw.eq, computeQuadsFromTowerSM_eq_map_quadAtSM]
    exact hqs⟩

theorem find_zip_map {α : Type*} (f : ℕ → α) :
    ∀ (cs : List ℕ) (k : ℕ), k ∈ cs →
      ((cs.zip (cs.map f)).find? fun p => p.1 == k) = some (k, f k)
  | [], _, hk => by simp at hk
  | a :: t, k, hk => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases h : a = k
    · subst h; simp
    · have hb : (a == k) = false := beq_false_of_ne h
      rw [hb]
      exact find_zip_map f t k (by simpa [Ne.symm h] using hk)

def blocksCoverOK (d : ℕ) (rows : List (List ℤ)) (blocks : List (List ℕ × List (List ℤ))) : Bool :=
  rows.all (fun row => blocks.any fun blk => decide (row ∈ blk.2)) &&
  blocks.all fun blk =>
    blk.2.all fun row =>
      decide (row.length = d) &&
      (List.range d).all fun k => decide (k ∈ blk.1 ∨ row.getD k 0 = 0)

def mkTowerA5FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a2 a3 : List ℕ}
    (cEv : CacheVal (evalMulF S (tierPrec tk 5) (trimVecL (tierPrec tk 5) a2) (trimVecL (tierPrec tk 5) a3)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 5) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA5 S tk a2 a3) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_mulF]; unfold towerA5; simp only [loadList_eq]⟩

def mkTowerA6FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a3 : List ℕ}
    (cEv : CacheVal (evalSqF S (tierPrec tk 6) (trimVecL (tierPrec tk 6) a3)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 6) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA6 S tk a3) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_sqF]; unfold towerA6; simp only [loadList_eq]⟩

def mkTowerA7FromEval {S : Cyclo43.CycloToom.CycloSpec} {tk : ℕ} {a3 a4 : List ℕ}
    (cEv : CacheVal (evalMulF S (tierPrec tk 7) (trimVecL (tierPrec tk 7) a3) (trimVecL (tierPrec tk 7) a4)))
    (cOut : CacheVal (interpSliceF S (tierPrec tk 7) 0 S.combMat.length cEv.val)) :
    CacheVal (towerA7 S tk a3 a4) :=
  ⟨cOut.val, by rw [cOut.eq, cEv.eq, interpSliceF_full_mulF]; unfold towerA7; simp only [loadList_eq]⟩

theorem lowSums4With_le {w L cut x : ℕ} (hw : 17 ≤ w) (hc : cut ≤ 4 * L) (hL : L ≤ 2 ^ 24) :
    let ls := lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cut x
    ls.1 ≤ cut * 2 ^ w ∧ ls.2 ≤ cut * cut * 2 ^ w := by
  have heq : lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cut x = lowSums4 w L cut x := by
    unfold lowSums4With lowSums4; simp only [load_eq]
    rw [repeatBits_mask (show 0 < 4 * w by omega), Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
  rw [heq, lowSums4_eq hw L cut x hc hL]
  have hlane : ∀ t, lane w t x ≤ 2 ^ w := fun t => (Nat.mod_lt _ (Nat.two_pow_pos w)).le
  refine ⟨?_, ?_⟩
  · calc ∑ t ∈ range cut, lane w t x ≤ ∑ _t ∈ range cut, 2 ^ w := Finset.sum_le_sum fun t _ => hlane t
      _ = cut * 2 ^ w := by simp
  · calc ∑ t ∈ range cut, t * lane w t x ≤ ∑ _t ∈ range cut, cut * 2 ^ w :=
        Finset.sum_le_sum fun t ht => Nat.mul_le_mul (Finset.mem_range.mp ht).le (hlane t)
      _ = cut * (cut * 2 ^ w) := by simp
      _ = cut * cut * 2 ^ w := by ring

theorem lowTailGo_le (w base cutLo e x : ℕ) :
    ∀ k acc, lowTailGo w ((1 <<< w) - 1) base cutLo e x k acc ≤
      acc + k * (base + e + cutLo + k) * 2 ^ w
  | 0, acc => by simp [lowTailGo]
  | j + 1, acc => by
    unfold lowTailGo; rw [load_eq]
    have hlt : (x >>> (w * (cutLo + j))) &&& ((1 <<< w) - 1) ≤ 2 ^ w := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact (Nat.mod_lt _ (Nat.two_pow_pos w)).le
    have h1 := lowTailGo_le w base cutLo e x j (acc + (base + e + (cutLo + j)) * ((x >>> (w * (cutLo + j))) &&& ((1 <<< w) - 1)))
    have h2 : (base + e + (cutLo + j)) * ((x >>> (w * (cutLo + j))) &&& ((1 <<< w) - 1)) ≤
        (base + e + cutLo + (j + 1)) * 2 ^ w := Nat.mul_le_mul (by omega) hlt
    have h3 : j * (base + e + cutLo + j) * 2 ^ w ≤ j * (base + e + cutLo + (j + 1)) * 2 ^ w :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (by omega))
    have h4 : (base + e + cutLo + (j + 1)) * 2 ^ w + j * (base + e + cutLo + (j + 1)) * 2 ^ w =
        (j + 1) * (base + e + cutLo + (j + 1)) * 2 ^ w := by ring
    omega

theorem momentPipeMod_low_bounds {tk : ℕ} (htk : tk < 4) (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let w := tierW tk; let W := tierModW tk; let cc := tierCC tk
    let Q := tierJ0 tk + 1; let o := tierO tk
    let mLow := repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)
    let maskW := (1 <<< w) - 1
    let cap := 704 * (2 * (Q + 7) * (Q + 7) * 2 ^ w)
    (420 * (1 * o * (lowSums4With w mLow (Q - 1 - 1 * o) x1).1 + (lowSums4With w mLow (Q - 1 - 1 * o) x1).2) +
     140 * (3 * o * (lowSums4With w mLow (Q - 3 - 3 * o) x3).1 + (lowSums4With w mLow (Q - 3 - 3 * o) x3).2) +
      84 * (5 * o * (lowSums4With w mLow (Q - 5 - 5 * o) x5).1 + (lowSums4With w mLow (Q - 5 - 5 * o) x5).2) +
      60 * (7 * o * (lowSums4With w mLow (Q - 7 - 7 * o) x7).1 + (lowSums4With w mLow (Q - 7 - 7 * o) x7).2) ≤ cap) ∧
    (210 * ((2 * o + 2) * (lowSums4With w mLow (Q - 2 - 2 * o) x2).1 + (lowSums4With w mLow (Q - 2 - 2 * o) x2).2 +
            lowTailGo w maskW (2 * o) (Q - 2 - 2 * o) 2 x2 2 0) +
     105 * ((4 * o + 4) * (lowSums4With w mLow (Q - 4 - 4 * o) x4).1 + (lowSums4With w mLow (Q - 4 - 4 * o) x4).2 +
            lowTailGo w maskW (4 * o) (Q - 4 - 4 * o) 4 x4 4 0) +
      70 * ((6 * o + 6) * (lowSums4With w mLow (Q - 6 - 6 * o) x6).1 + (lowSums4With w mLow (Q - 6 - 6 * o) x6).2 +
            lowTailGo w maskW (6 * o) (Q - 6 - 6 * o) 6 x6 6 0) ≤ cap) ∧
    (420 * ((1 * o + 1) * (lowSums4With w mLow (Q - 1 - 1 * o) x1).1 + (lowSums4With w mLow (Q - 1 - 1 * o) x1).2 +
            lowTailGo w maskW (1 * o) (Q - 1 - 1 * o) 1 x1 1 0) +
     140 * ((3 * o + 3) * (lowSums4With w mLow (Q - 3 - 3 * o) x3).1 + (lowSums4With w mLow (Q - 3 - 3 * o) x3).2 +
            lowTailGo w maskW (3 * o) (Q - 3 - 3 * o) 3 x3 3 0) +
      84 * ((5 * o + 5) * (lowSums4With w mLow (Q - 5 - 5 * o) x5).1 + (lowSums4With w mLow (Q - 5 - 5 * o) x5).2 +
            lowTailGo w maskW (5 * o) (Q - 5 - 5 * o) 5 x5 5 0) +
      60 * ((7 * o + 7) * (lowSums4With w mLow (Q - 7 - 7 * o) x7).1 + (lowSums4With w mLow (Q - 7 - 7 * o) x7).2 +
            lowTailGo w maskW (7 * o) (Q - 7 - 7 * o) 7 x7 7 0) ≤ cap) ∧
    (210 * (2 * o * (lowSums4With w mLow (Q - 2 - 2 * o) x2).1 + (lowSums4With w mLow (Q - 2 - 2 * o) x2).2) +
     105 * (4 * o * (lowSums4With w mLow (Q - 4 - 4 * o) x4).1 + (lowSums4With w mLow (Q - 4 - 4 * o) x4).2) +
      70 * (6 * o * (lowSums4With w mLow (Q - 6 - 6 * o) x6).1 + (lowSums4With w mLow (Q - 6 - 6 * o) x6).2) ≤ cap) ∧
    (cap + cc * ((Q + 2 * cc + 7) * (1408 * 2 ^ w) + 8000 * 2 ^ w) < 2 ^ W - 1) ∧
    (∀ qm (C R : ℕ → ℕ), qm ≤ Q → (∀ b < cc, C b ≤ 1408 * 2 ^ w) → (∀ b < cc, R b ≤ 8000 * 2 ^ w) →
      total (fun b => qm * C b + R b + tierStride tk * (b * C b)) cc ≤
        cc * ((Q + 2 * cc + 7) * (1408 * 2 ^ w) + 8000 * 2 ^ w)) := by
  intro w W cc Q o mLow maskW cap
  have hw : 17 ≤ w := by dsimp only [w]; interval_cases tk <;> decide
  have hL24 : tierLowL tk ≤ 2 ^ 24 := by interval_cases tk <;> decide
  have hko : ∀ k, 1 ≤ k → k ≤ 7 → k * o ≤ Q - k := fun k hk1 hk7 => by
    have : 7 * o ≤ Q - 7 := by dsimp only [Q, o]; interval_cases tk <;> decide
    have := Nat.mul_le_mul_right o hk7; omega
  have hQ7 : 7 ≤ Q := by dsimp only [Q]; interval_cases tk <;> decide
  have hcut4L : ∀ k, 1 ≤ k → k ≤ 7 → Q - k - k * o ≤ 4 * tierLowL tk := fun k hk1 hk7 => by
    have : Q - 1 - 1 * o ≤ 4 * tierLowL tk := by dsimp only [Q, o]; interval_cases tk <;> decide
    have := Nat.mul_le_mul_right o hk1; omega
  have hlow_k : ∀ k x, 1 ≤ k → k ≤ 7 →
      let ls := lowSums4With w mLow (Q - k - k * o) x
      k * o * ls.1 + ls.2 ≤ 2 * Q * Q * 2 ^ w ∧
      (k * o + k) * ls.1 + ls.2 + lowTailGo w maskW (k * o) (Q - k - k * o) k x k 0 ≤
        2 * (Q + 7) * (Q + 7) * 2 ^ w := fun k x hk1 hk7 => by
    obtain ⟨h1, h2⟩ := lowSums4With_le hw (hcut4L k hk1 hk7) hL24 (x := x)
    have ht := lowTailGo_le w (k * o) (Q - k - k * o) k x k 0
    have hko_le := hko k hk1 hk7
    have h1a : k * o * (lowSums4With w mLow (Q - k - k * o) x).1 ≤ Q * (Q * 2 ^ w) :=
      Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have h2a : (lowSums4With w mLow (Q - k - k * o) x).2 ≤ Q * Q * 2 ^ w :=
      h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    have h1b : (k * o + k) * (lowSums4With w mLow (Q - k - k * o) x).1 ≤ (Q + 7) * (Q * 2 ^ w) :=
      Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have htb : k * (k * o + k + (Q - k - k * o) + k) * 2 ^ w ≤ 7 * (Q + 7) * 2 ^ w :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hk7 (by omega))
    exact ⟨by nlinarith, by nlinarith⟩
  have hqle : 2 * Q * Q * 2 ^ w ≤ 2 * (Q + 7) * (Q + 7) * 2 ^ w := Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hlow_k 1 x1 (by decide) (by decide)).1; have := (hlow_k 3 x3 (by decide) (by decide)).1
    have := (hlow_k 5 x5 (by decide) (by decide)).1; have := (hlow_k 7 x7 (by decide) (by decide)).1; dsimp only [cap]; omega
  · have := (hlow_k 2 x2 (by decide) (by decide)).2; have := (hlow_k 4 x4 (by decide) (by decide)).2
    have := (hlow_k 6 x6 (by decide) (by decide)).2; dsimp only [cap]; nlinarith
  · have := (hlow_k 1 x1 (by decide) (by decide)).2; have := (hlow_k 3 x3 (by decide) (by decide)).2
    have := (hlow_k 5 x5 (by decide) (by decide)).2; have := (hlow_k 7 x7 (by decide) (by decide)).2; dsimp only [cap]; nlinarith
  · have := (hlow_k 2 x2 (by decide) (by decide)).1; have := (hlow_k 4 x4 (by decide) (by decide)).1
    have := (hlow_k 6 x6 (by decide) (by decide)).1; dsimp only [cap]; omega
  · dsimp only [cap, Q, cc, w, W, tierModW]; interval_cases tk <;> decide
  · intro qm C R hqm hCb hRb
    have hst2 : tierStride tk ≤ 2 := by interval_cases tk <;> decide
    calc total (fun b => qm * C b + R b + tierStride tk * (b * C b)) cc
        ≤ ∑ _b ∈ range cc, ((Q + 2 * cc + 7) * (1408 * 2 ^ w) + 8000 * 2 ^ w) :=
          Finset.sum_le_sum fun b hb => by
            have hb' := Finset.mem_range.mp hb; have hc := hCb b hb'; have hr := hRb b hb'
            have h1 : qm * C b ≤ Q * (1408 * 2 ^ w) := Nat.mul_le_mul hqm hc
            have h2 : tierStride tk * (b * C b) ≤ 2 * cc * (1408 * 2 ^ w) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hst2 hb'.le) hc
            nlinarith
      _ = _ := by simp

theorem combineSWithV2_packed {st cc D : ℕ} (hD : cc ≤ 2 ^ D) (low : ℕ) (yv cv : ℕ → ℕ)
    (fc : Fits 128 cc cv) (small : total (fun b => yv b + st * (b * cv b)) cc < 2 ^ 128 - 1) :
    combineSWithV2 st cc (repeatBits 128 (cc + 1) 1) (mkFastMasksL D 128) low
      (packed 128 cc yv) (packed 128 cc cv) =
    packed 128 (cc + 1) (fun i => low + total (fun b => yv b + st * (b * cv b)) i) := by
  rw [combineSWithV2_eq]; unfold combineSWith; simp only [load_eq]
  rw [mkFastMasksL_eq_m, fastWith_eq D 128 _ (by decide), prefixWF_eq,
    repeatBits_packed (by decide), ← ones_eq 128 (cc + 1) (by decide)]
  exact combineS_eq (by decide) hD low yv cv fc small

private theorem combMod4_eq_combineS {W D cc m m1 : ℕ} (hW : 0 < W) (hW128 : W ≤ 128)
    (hcc : cc = 4 * m1 + 1) (hm : m = m1 + 1) (hD : m ≤ 2 ^ D) (hD128 : cc ≤ 2 ^ 18)
    (qm low : ℕ) (C R : ℕ → ℕ) (hC : ∀ b < cc, C b < 2 ^ W)
    (hlow_lt : low + total (fun b => qm * C b + R b + 1 * (b * C b)) cc < 2 ^ W - 1) :
    let cq := (packed W m (fun j => C (4 * j)), packed W m1 (fun j => C (4 * j + 1)),
               packed W m1 (fun j => C (4 * j + 2)), packed W m1 (fun j => C (4 * j + 3)))
    let rq := (packed W m (fun j => R (4 * j)), packed W m1 (fun j => R (4 * j + 1)),
               packed W m1 (fun j => R (4 * j + 2)), packed W m1 (fun j => R (4 * j + 3)))
    let res := combMod4 W qm m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) (repeatBits W (m + 1) 1)
      (mkFastMasksL D W) low cq rq
    let q128 := combineSWithV2 1 cc (repeatBits 128 (cc + 1) 1) (mkFastMasksL 18 128)
      low (packed 128 cc (fun b => qm * C b + R b)) (packed 128 cc C)
    ∀ r < 4, res.getD r 0 = packed W (if r < 2 then m else m1) (fun j => lane 128 (4 * j + r) q128) := by
  intro cq rq res q128
  let y : ℕ → ℕ := fun b => qm * C b + R b + 1 * (b * C b)
  have hlow_y : low + total y cc < 2 ^ W - 1 := hlow_lt
  have hpowW : 2 ^ W ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hW128
  have hq128 : q128 = packed 128 (cc + 1) (fun i => low + total y i) :=
    combineSWithV2_packed (st := 1) (cc := cc) (D := 18) hD128 low _ _
      (fun b hb => (hC b hb).trans_le hpowW) (by omega)
  have hfit128 : Fits 128 (cc + 1) (fun i => low + total y i) := fun i hi => by
    dsimp only; have := total_mono y (show i ≤ cc by omega); omega
  have hfw : ∀ k (hk : k ≤ m) (a : ℕ) (ha : ∀ j < k, 4 * j + a < cc),
      fastWithV2 (mkFastMasksL D W) (packed W k (fun j => C (4 * j + a))) =
        packed W k (fun j => j * C (4 * j + a)) := fun k hk a ha => by
    rw [fastWithV2_eq, mkFastMasksL_eq_m, fastWith_eq D W _ hW,
      fast_ok hW (hk.trans hD) _ (fun j hj => hC _ (ha j hj))]
  have hy0 : qm * cq.1 + rq.1 + 4 * fastWithV2 (mkFastMasksL D W) cq.1 = packed W m (fun j => y (4 * j)) := by
    dsimp only [cq, rq]
    have h0 := hfw m le_rfl 0 (fun j hj => by omega); simp only [Nat.add_zero] at h0
    rw [h0, scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr W m fun j _ => by dsimp only [y]; ring
  have hy1 : qm * cq.2.1 + rq.2.1 + cq.2.1 + 4 * fastWithV2 (mkFastMasksL D W) cq.2.1 = packed W m1 (fun j => y (4 * j + 1)) := by
    dsimp only [cq, rq]; rw [hfw m1 (by omega) 1 (fun j hj => by omega), scale_pack, scale_pack, pack_add, pack_add, pack_add]
    exact pack_congr W m1 fun j _ => by dsimp only [y]; ring
  have hy2 : qm * cq.2.2.1 + rq.2.2.1 + 2 * cq.2.2.1 + 4 * fastWithV2 (mkFastMasksL D W) cq.2.2.1 = packed W m1 (fun j => y (4 * j + 2)) := by
    dsimp only [cq, rq]; rw [hfw m1 (by omega) 2 (fun j hj => by omega), scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
    exact pack_congr W m1 fun j _ => by dsimp only [y]; ring
  have hy3 : qm * cq.2.2.2 + rq.2.2.2 + 3 * cq.2.2.2 + 4 * fastWithV2 (mkFastMasksL D W) cq.2.2.2 = packed W m1 (fun j => y (4 * j + 3)) := by
    dsimp only [cq, rq]; rw [hfw m1 (by omega) 3 (fun j hj => by omega), scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
    exact pack_congr W m1 fun j _ => by dsimp only [y]; ring
  have hcore := combMod4_core hW hcc hm low y (by omega) (by omega)
  have hres : res = [packed W m (fun j => low + total y (4 * j)), packed W m (fun j => low + total y (4 * j + 1)),
                     packed W m1 (fun j => low + total y (4 * j + 2)), packed W m1 (fun j => low + total y (4 * j + 3))] := by
    dsimp only [res]; unfold combMod4; simp only [load_eq]; rw [hy0, hy1, hy2, hy3]
    exact congrArg₂ List.cons hcore.1 (congrArg₂ List.cons hcore.2.1 (congrArg₂ List.cons hcore.2.2.1 (congrArg₂ List.cons hcore.2.2.2 rfl)))
  intro r hr; rw [hres, hq128]
  interval_cases r <;> (
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.add_zero,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
      ite_true, ite_false]
    refine pack_congr W _ fun j hj => ?_
    rw [lane_packed 128 (cc + 1) _ hfit128, ite_eq_left (by omega)])

private theorem lin4_and {W L M a1 a2 a3 a4 : ℕ} (hW : 0 < W) (hML : M ≤ L)
    (u1 u2 u3 u4 f1 f2 f3 f4 : ℕ → ℕ)
    (hfit : ∀ j < L, a1 * u1 j + a2 * u2 j + a3 * u3 j + a4 * u4 j < 2 ^ W)
    (heq : ∀ j < M, u1 j = f1 j ∧ u2 j = f2 j ∧ u3 j = f3 j ∧ u4 j = f4 j) :
    (a1 * packed W L u1 + a2 * packed W L u2 + a3 * packed W L u3 + a4 * packed W L u4) &&& ((1 <<< (W * M)) - 1) =
      packed W M (fun j => a1 * f1 j + a2 * f2 j + a3 * f3 j + a4 * f4 j) := by
  rw [scale_pack, scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add, packed_and_pref_l hW hML _ hfit]
  exact pack_congr W M fun j hj => by obtain ⟨e1, e2, e3, e4⟩ := heq j hj; rw [e1, e2, e3, e4]

private theorem lin3_and {W L M a1 a2 a3 : ℕ} (hW : 0 < W) (hML : M ≤ L)
    (u1 u2 u3 f1 f2 f3 : ℕ → ℕ)
    (hfit : ∀ j < L, a1 * u1 j + a2 * u2 j + a3 * u3 j < 2 ^ W)
    (heq : ∀ j < M, u1 j = f1 j ∧ u2 j = f2 j ∧ u3 j = f3 j) :
    (a1 * packed W L u1 + a2 * packed W L u2 + a3 * packed W L u3) &&& ((1 <<< (W * M)) - 1) =
      packed W M (fun j => a1 * f1 j + a2 * f2 j + a3 * f3 j) := by
  rw [scale_pack, scale_pack, scale_pack, pack_add, pack_add, packed_and_pref_l hW hML _ hfit]
  exact pack_congr W M fun j hj => by obtain ⟨e1, e2, e3⟩ := heq j hj; rw [e1, e2, e3]

private theorem lin2_and {W L M a1 a2 : ℕ} (hW : 0 < W) (hML : M ≤ L)
    (u1 u2 f1 f2 : ℕ → ℕ)
    (hfit : ∀ j < L, a1 * u1 j + a2 * u2 j < 2 ^ W)
    (heq : ∀ j < M, u1 j = f1 j ∧ u2 j = f2 j) :
    (a1 * packed W L u1 + a2 * packed W L u2) &&& ((1 <<< (W * M)) - 1) =
      packed W M (fun j => a1 * f1 j + a2 * f2 j) := by
  rw [scale_pack, scale_pack, pack_add, packed_and_pref_l hW hML _ hfit]
  exact pack_congr W M fun j hj => by obtain ⟨e1, e2⟩ := heq j hj; rw [e1, e2]

private theorem linQuad4_eq {w W L m m1 a1 a2 a3 a4 : ℕ}
    (hW : 0 < W) (hmL : m ≤ L) (hm1L : m1 ≤ L) (hbd : (a1 + a2 + a3 + a4) * 2 ^ w < 2 ^ W)
    (p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33 p40 p41 p42 p43 f1 f2 f3 f4 : ℕ → ℕ)
    (hlt : ∀ j < L, p10 j < 2 ^ w ∧ p11 j < 2 ^ w ∧ p12 j < 2 ^ w ∧ p13 j < 2 ^ w ∧
                    p20 j < 2 ^ w ∧ p21 j < 2 ^ w ∧ p22 j < 2 ^ w ∧ p23 j < 2 ^ w ∧
                    p30 j < 2 ^ w ∧ p31 j < 2 ^ w ∧ p32 j < 2 ^ w ∧ p33 j < 2 ^ w ∧
                    p40 j < 2 ^ w ∧ p41 j < 2 ^ w ∧ p42 j < 2 ^ w ∧ p43 j < 2 ^ w)
    (he0 : ∀ j < m, p10 j = f1 (4 * j) ∧ p20 j = f2 (4 * j) ∧ p30 j = f3 (4 * j) ∧ p40 j = f4 (4 * j))
    (he1 : ∀ j < m1, p11 j = f1 (4 * j + 1) ∧ p21 j = f2 (4 * j + 1) ∧ p31 j = f3 (4 * j + 1) ∧ p41 j = f4 (4 * j + 1) ∧
                     p12 j = f1 (4 * j + 2) ∧ p22 j = f2 (4 * j + 2) ∧ p32 j = f3 (4 * j + 2) ∧ p42 j = f4 (4 * j + 2) ∧
                     p13 j = f1 (4 * j + 3) ∧ p23 j = f2 (4 * j + 3) ∧ p33 j = f3 (4 * j + 3) ∧ p43 j = f4 (4 * j + 3)) :
    let F := fun b => a1 * f1 b + a2 * f2 b + a3 * f3 b + a4 * f4 b
    linQuad4 ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) a1 a2 a3 a4
      (packed W L p10, packed W L p11, packed W L p12, packed W L p13)
      (packed W L p20, packed W L p21, packed W L p22, packed W L p23)
      (packed W L p30, packed W L p31, packed W L p32, packed W L p33)
      (packed W L p40, packed W L p41, packed W L p42, packed W L p43) =
      (packed W m (fun j => F (4 * j)), packed W m1 (fun j => F (4 * j + 1)),
       packed W m1 (fun j => F (4 * j + 2)), packed W m1 (fun j => F (4 * j + 3))) := by
  intro F; unfold linQuad4; simp only [load_eq]
  have hb : ∀ x1 x2 x3 x4, x1 < 2 ^ w → x2 < 2 ^ w → x3 < 2 ^ w → x4 < 2 ^ w →
      a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 < 2 ^ W := fun x1 x2 x3 x4 h1 h2 h3 h4 => by
    have m1 := Nat.mul_le_mul_left a1 h1.le; have m2 := Nat.mul_le_mul_left a2 h2.le
    have m3 := Nat.mul_le_mul_left a3 h3.le; have m4 := Nat.mul_le_mul_left a4 h4.le
    have : a1 * 2 ^ w + a2 * 2 ^ w + a3 * 2 ^ w + a4 * 2 ^ w = (a1 + a2 + a3 + a4) * 2 ^ w := by ring
    omega
  exact Prod.ext (lin4_and hW hmL p10 p20 p30 p40 (fun j => f1 (4 * j)) (fun j => f2 (4 * j)) (fun j => f3 (4 * j)) (fun j => f4 (4 * j))
      (fun j hj => by have h := hlt j hj; exact hb _ _ _ _ h.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1) he0)
    (Prod.ext (lin4_and hW hm1L p11 p21 p31 p41 (fun j => f1 (4 * j + 1)) (fun j => f2 (4 * j + 1)) (fun j => f3 (4 * j + 1)) (fun j => f4 (4 * j + 1))
        (fun j hj => by have h := hlt j hj; exact hb _ _ _ _ h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        fun j hj => ⟨(he1 j hj).1, (he1 j hj).2.1, (he1 j hj).2.2.1, (he1 j hj).2.2.2.1⟩)
      (Prod.ext (lin4_and hW hm1L p12 p22 p32 p42 (fun j => f1 (4 * j + 2)) (fun j => f2 (4 * j + 2)) (fun j => f3 (4 * j + 2)) (fun j => f4 (4 * j + 2))
          (fun j hj => by have h := hlt j hj; exact hb _ _ _ _ h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          fun j hj => ⟨(he1 j hj).2.2.2.2.1, (he1 j hj).2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.1⟩)
        (lin4_and hW hm1L p13 p23 p33 p43 (fun j => f1 (4 * j + 3)) (fun j => f2 (4 * j + 3)) (fun j => f3 (4 * j + 3)) (fun j => f4 (4 * j + 3))
          (fun j hj => by have h := hlt j hj; exact hb _ _ _ _ h.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
          fun j hj => ⟨(he1 j hj).2.2.2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.2.2.2.2⟩)))

private theorem linQuad3_eq {w W L m m1 a1 a2 a3 : ℕ}
    (hW : 0 < W) (hmL : m ≤ L) (hm1L : m1 ≤ L) (hbd : (a1 + a2 + a3) * 2 ^ w < 2 ^ W)
    (p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33 f1 f2 f3 : ℕ → ℕ)
    (hlt : ∀ j < L, p10 j < 2 ^ w ∧ p11 j < 2 ^ w ∧ p12 j < 2 ^ w ∧ p13 j < 2 ^ w ∧
                    p20 j < 2 ^ w ∧ p21 j < 2 ^ w ∧ p22 j < 2 ^ w ∧ p23 j < 2 ^ w ∧
                    p30 j < 2 ^ w ∧ p31 j < 2 ^ w ∧ p32 j < 2 ^ w ∧ p33 j < 2 ^ w)
    (he0 : ∀ j < m, p10 j = f1 (4 * j) ∧ p20 j = f2 (4 * j) ∧ p30 j = f3 (4 * j))
    (he1 : ∀ j < m1, p11 j = f1 (4 * j + 1) ∧ p21 j = f2 (4 * j + 1) ∧ p31 j = f3 (4 * j + 1) ∧
                     p12 j = f1 (4 * j + 2) ∧ p22 j = f2 (4 * j + 2) ∧ p32 j = f3 (4 * j + 2) ∧
                     p13 j = f1 (4 * j + 3) ∧ p23 j = f2 (4 * j + 3) ∧ p33 j = f3 (4 * j + 3)) :
    let F := fun b => a1 * f1 b + a2 * f2 b + a3 * f3 b
    linQuad3 ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) a1 a2 a3
      (packed W L p10, packed W L p11, packed W L p12, packed W L p13)
      (packed W L p20, packed W L p21, packed W L p22, packed W L p23)
      (packed W L p30, packed W L p31, packed W L p32, packed W L p33) =
      (packed W m (fun j => F (4 * j)), packed W m1 (fun j => F (4 * j + 1)),
       packed W m1 (fun j => F (4 * j + 2)), packed W m1 (fun j => F (4 * j + 3))) := by
  intro F; unfold linQuad3; simp only [load_eq]
  have hb : ∀ x1 x2 x3, x1 < 2 ^ w → x2 < 2 ^ w → x3 < 2 ^ w → a1 * x1 + a2 * x2 + a3 * x3 < 2 ^ W := fun x1 x2 x3 h1 h2 h3 => by
    have m1 := Nat.mul_le_mul_left a1 h1.le; have m2 := Nat.mul_le_mul_left a2 h2.le; have m3 := Nat.mul_le_mul_left a3 h3.le
    have : a1 * 2 ^ w + a2 * 2 ^ w + a3 * 2 ^ w = (a1 + a2 + a3) * 2 ^ w := by ring
    omega
  exact Prod.ext (lin3_and hW hmL p10 p20 p30 (fun j => f1 (4 * j)) (fun j => f2 (4 * j)) (fun j => f3 (4 * j))
      (fun j hj => by have h := hlt j hj; exact hb _ _ _ h.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1) he0)
    (Prod.ext (lin3_and hW hm1L p11 p21 p31 (fun j => f1 (4 * j + 1)) (fun j => f2 (4 * j + 1)) (fun j => f3 (4 * j + 1))
        (fun j hj => by have h := hlt j hj; exact hb _ _ _ h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1)
        fun j hj => ⟨(he1 j hj).1, (he1 j hj).2.1, (he1 j hj).2.2.1⟩)
      (Prod.ext (lin3_and hW hm1L p12 p22 p32 (fun j => f1 (4 * j + 2)) (fun j => f2 (4 * j + 2)) (fun j => f3 (4 * j + 2))
          (fun j hj => by have h := hlt j hj; exact hb _ _ _ h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1)
          fun j hj => ⟨(he1 j hj).2.2.2.1, (he1 j hj).2.2.2.2.1, (he1 j hj).2.2.2.2.2.1⟩)
        (lin3_and hW hm1L p13 p23 p33 (fun j => f1 (4 * j + 3)) (fun j => f2 (4 * j + 3)) (fun j => f3 (4 * j + 3))
          (fun j hj => by have h := hlt j hj; exact hb _ _ _ h.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2)
          fun j hj => ⟨(he1 j hj).2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.1, (he1 j hj).2.2.2.2.2.2.2.2⟩)))

private theorem linQuad2_eq {w W L m m1 a1 a2 : ℕ}
    (hW : 0 < W) (hmL : m ≤ L) (hm1L : m1 ≤ L) (hbd : (a1 + a2) * 2 ^ w < 2 ^ W)
    (p10 p11 p12 p13 p20 p21 p22 p23 f1 f2 : ℕ → ℕ)
    (hlt : ∀ j < L, p10 j < 2 ^ w ∧ p11 j < 2 ^ w ∧ p12 j < 2 ^ w ∧ p13 j < 2 ^ w ∧
                    p20 j < 2 ^ w ∧ p21 j < 2 ^ w ∧ p22 j < 2 ^ w ∧ p23 j < 2 ^ w)
    (he0 : ∀ j < m, p10 j = f1 (4 * j) ∧ p20 j = f2 (4 * j))
    (he1 : ∀ j < m1, p11 j = f1 (4 * j + 1) ∧ p21 j = f2 (4 * j + 1) ∧
                     p12 j = f1 (4 * j + 2) ∧ p22 j = f2 (4 * j + 2) ∧
                     p13 j = f1 (4 * j + 3) ∧ p23 j = f2 (4 * j + 3)) :
    let F := fun b => a1 * f1 b + a2 * f2 b
    linQuad2 ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) a1 a2
      (packed W L p10, packed W L p11, packed W L p12, packed W L p13)
      (packed W L p20, packed W L p21, packed W L p22, packed W L p23) =
      (packed W m (fun j => F (4 * j)), packed W m1 (fun j => F (4 * j + 1)),
       packed W m1 (fun j => F (4 * j + 2)), packed W m1 (fun j => F (4 * j + 3))) := by
  intro F; unfold linQuad2; simp only [load_eq]
  have hb : ∀ x1 x2, x1 < 2 ^ w → x2 < 2 ^ w → a1 * x1 + a2 * x2 < 2 ^ W := fun x1 x2 h1 h2 => by
    have m1 := Nat.mul_le_mul_left a1 h1.le; have m2 := Nat.mul_le_mul_left a2 h2.le
    have : a1 * 2 ^ w + a2 * 2 ^ w = (a1 + a2) * 2 ^ w := by ring
    omega
  exact Prod.ext (lin2_and hW hmL p10 p20 (fun j => f1 (4 * j)) (fun j => f2 (4 * j))
      (fun j hj => by have h := hlt j hj; exact hb _ _ h.1 h.2.2.2.2.1) he0)
    (Prod.ext (lin2_and hW hm1L p11 p21 (fun j => f1 (4 * j + 1)) (fun j => f2 (4 * j + 1))
        (fun j hj => by have h := hlt j hj; exact hb _ _ h.2.1 h.2.2.2.2.2.1)
        fun j hj => ⟨(he1 j hj).1, (he1 j hj).2.1⟩)
      (Prod.ext (lin2_and hW hm1L p12 p22 (fun j => f1 (4 * j + 2)) (fun j => f2 (4 * j + 2))
          (fun j hj => by have h := hlt j hj; exact hb _ _ h.2.2.1 h.2.2.2.2.2.2.1)
          fun j hj => ⟨(he1 j hj).2.2.1, (he1 j hj).2.2.2.1⟩)
        (lin2_and hW hm1L p13 p23 (fun j => f1 (4 * j + 3)) (fun j => f2 (4 * j + 3))
          (fun j hj => by have h := hlt j hj; exact hb _ _ h.2.2.2.1 h.2.2.2.2.2.2.2)
          fun j hj => ⟨(he1 j hj).2.2.2.2.1, (he1 j hj).2.2.2.2.2⟩)))

set_option maxHeartbeats 1200000 in
theorem momentPipeModWith_eq_lanes_st1 (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let w := tierW 3; let W := tierModW 3; let cc := tierCC 3
    let m := tierModM 3; let m1 := tierModM1 3; let nc14 := (cc + 16383) / 16384
    let sw := if tierStride 3 = 1 then w else 2 * w
    let q128 := momentPipeFastV2With 3 w nc14 (repeatBits (4 * w) (tierLowL 3) ((1 <<< w) - 1))
      (repeatBits (2 * w) cc ((1 <<< w) - 1)) (repeatBits 128 (cc + 1) 1) ((1 <<< (128 * cc)) - 1)
      (mkSpreadMasksL 14 sw 128) (mkFastMasksL (tierD 3) 128) x1 x2 x3 x4 x5 x6 x7
    let qMod := momentPipeModWith 3 w W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
      ((1 <<< (W * tierModCnt 3 0)) - 1) ((1 <<< (W * tierModCnt 3 1)) - 1)
      (repeatBits (4 * w) (tierLowL 3) ((1 <<< w) - 1)) (repeatBits W (m + 2) ((1 <<< w) - 1))
      (repeatBits W (m + 1) 1) (mkFastMasksL (tierModD 3) W) x1 x2 x3 x4 x5 x6 x7
    ∀ r < tierModS 3,
      qMod.1.getD r 0 = packed W (tierModCnt 3 r) (fun j => lane 128 (tierModS 3 * j + r) q128.1) ∧
      qMod.2.1.getD r 0 = packed W (tierModCnt 3 r) (fun j => lane 128 (tierModS 3 * j + r) q128.2.1) ∧
      qMod.2.2.1.getD r 0 = packed W (tierModCnt 3 r) (fun j => lane 128 (tierModS 3 * j + r) q128.2.2.1) ∧
      qMod.2.2.2.getD r 0 = packed W (tierModCnt 3 r) (fun j => lane 128 (tierModS 3 * j + r) q128.2.2.2) := by
  intro w W cc m m1 nc14 sw q128 qMod
  obtain ⟨hlowPL_bd, hlowNL_bd, hlowPH_bd, hlowNH_bd, htot_cap, htot_bd⟩ :=
    momentPipeMod_low_bounds (by decide : 3 < 4) x1 x2 x3 x4 x5 x6 x7
  set Q := tierJ0 3 + 1; set o := tierO 3
  have hcc_eq : cc = 154725 := rfl
  have hm_eq : m = 38682 := by decide
  have hm1_eq : m1 = 38681 := by decide
  have hnc14_eq : nc14 = 10 := by decide
  have hW_eq : W = 112 := rfl
  have hw_eq : w = 28 := rfl
  have hst1 : tierStride 3 = 1 := rfl
  have hcnt_eq : ∀ r < 4, tierModCnt 3 r = if r < 2 then m else m1 := fun r hr => by
    rw [hm_eq, hm1_eq]; interval_cases r <;> decide
  have hsl : ∀ len off x, streamLenF w len off 0 x = packed w len (zl w off 0 x) := fun len off x => by
    unfold streamLenF; rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact streamLen_eq (by rw [hw_eq]; decide) len off 0 x
  have hsp128 : ∀ k x, 1 ≤ k → k ≤ 7 →
      spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (cc + k) (Q - k - k * o) 0 x) &&& ((1 <<< (128 * cc)) - 1) =
        packed 128 cc (zl w (Q - k - k * o) 0 x) ∧
      spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (cc + k) (Q - k - k * o) 0 x) >>> (128 * k) =
        packed 128 cc (fun b => zl w (Q - k - k * o) 0 x (b + k)) := fun k x hk1 hk7 => by
    have hnc : cc + k ≤ 2 ^ 14 * nc14 := by omega
    have hf : Fits 128 (cc + k) (zl w (Q - k - k * o) 0 x) := fun b _ => (zl_lt w _ _ x b).trans (by rw [hw_eq]; decide)
    rw [hsl (cc + k) _ x, spreadTreeL_eq 14 (by rw [hw_eq]; decide) (by rw [hw_eq]; decide) nc14 nc14 (cc + k) _ le_rfl hnc (fun _ _ => zl_lt w _ _ x _)]
    refine ⟨packed_and_pref_l (by decide) (Nat.le_add_right cc k) _ hf, ?_⟩
    rw [Nat.add_comm cc k, packed_shr_k _ (Nat.add_comm k cc ▸ hf)]
    exact pack_congr 128 cc fun b _ => by congr 1; omega
  have hsl4 : ∀ k x, 1 ≤ k → k ≤ 7 →
      let g := fun t => if t < cc + k then zl w (Q - k - k * o) 0 x t else 0
      slice4 w (repeatBits W (m + 2) ((1 <<< w) - 1)) (streamLenF w (cc + k) (Q - k - k * o) 0 x) =
        (packed W (m + 2) (fun j => g (4 * j)), packed W (m + 2) (fun j => g (4 * j + 1)),
         packed W (m + 2) (fun j => g (4 * j + 2)), packed W (m + 2) (fun j => g (4 * j + 3))) := fun k x hk1 hk7 => by
    rw [hsl (cc + k) _ x]
    exact slice4_packed (by rw [hw_eq]; decide) (by omega) _ (fun _ _ => zl_lt w _ _ x _)
  have hg_lt : ∀ k x t, (if t < cc + k then zl w (Q - k - k * o) 0 x t else 0) < 2 ^ w := fun k x t => by
    split_ifs; exact zl_lt w _ _ x t; rw [hw_eq]; decide
  have hsh : ∀ k x (hk1 : 1 ≤ k) (hk7 : k ≤ 7),
      ∃ u0 u1 u2 u3 : ℕ → ℕ,
        (∀ j < m + 2, u0 j < 2 ^ w ∧ u1 j < 2 ^ w ∧ u2 j < 2 ^ w ∧ u3 j < 2 ^ w) ∧
        (∀ j < m, u0 j = zl w (Q - k - k * o) 0 x (4 * j + k)) ∧
        (∀ j < m1, u1 j = zl w (Q - k - k * o) 0 x (4 * j + 1 + k) ∧
                   u2 j = zl w (Q - k - k * o) 0 x (4 * j + 2 + k) ∧
                   u3 j = zl w (Q - k - k * o) 0 x (4 * j + 3 + k)) ∧
        shiftQuad W k (slice4 w (repeatBits W (m + 2) ((1 <<< w) - 1)) (streamLenF w (cc + k) (Q - k - k * o) 0 x)) =
          (packed W (m + 2) u0, packed W (m + 2) u1, packed W (m + 2) u2, packed W (m + 2) u3) := fun k x hk1 hk7 => by
    rw [hsl4 k x hk1 hk7]
    obtain ⟨u0, u1, u2, u3, hle, heq, hsq⟩ := shiftQuad_pad (W := W) (L := m + 2) (by omega) hk7
      (fun t => if t < cc + k then zl w (Q - k - k * o) 0 x t else 0) (fun t _ => (hg_lt k x t).trans (by rw [hw_eq, hW_eq]; decide))
    refine ⟨u0, u1, u2, u3, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hsq⟩
    · obtain ⟨a, b, c, d⟩ := hle j hj
      exact ⟨lt_of_le_of_lt a (hg_lt k x _), lt_of_le_of_lt b (hg_lt k x _),
             lt_of_le_of_lt c (hg_lt k x _), lt_of_le_of_lt d (hg_lt k x _)⟩
    · have h0 := (heq j (by omega)).1; rw [h0, ite_eq_left (by omega)]
    · obtain ⟨_, h1, h2, h3⟩ := heq j (by omega)
      rw [h1, h2, h3, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨by congr 1; omega, by congr 1; omega, by congr 1; omega⟩
  have h8k : 8000 * 2 ^ w < 2 ^ W := by rw [hw_eq, hW_eq]; decide
  have hq4s : ∀ m0 m1 a s1 s2 s3 s4, linQuad4Sum m0 m1 a s1 s2 s3 s4 = linQuad4 m0 m1 a a a a s1 s2 s3 s4 := by
    intro m0 m1 a s1 s2 s3 s4; unfold linQuad4Sum linQuad4; simp only [load_eq, Nat.mul_add]
  have hq3s : ∀ m0 m1 a s1 s2 s3, linQuad3Sum m0 m1 a s1 s2 s3 = linQuad3 m0 m1 a a a s1 s2 s3 := by
    intro m0 m1 a s1 s2 s3; unfold linQuad3Sum linQuad3; simp only [load_eq, Nat.mul_add]
  have hg0 : ∀ k x j, 1 ≤ k → j < m → (if 4 * j < cc + k then zl w (Q - k - k * o) 0 x (4 * j) else 0) = zl w (Q - k - k * o) 0 x (4 * j) :=
    fun k x j hk hj => ite_eq_left (by omega)
  have hg1 : ∀ k x j a, 1 ≤ k → j < m1 → a < 4 → (if 4 * j + a < cc + k then zl w (Q - k - k * o) 0 x (4 * j + a) else 0) = zl w (Q - k - k * o) 0 x (4 * j + a) :=
    fun k x j a hk hj ha => ite_eq_left (by omega)
  have hW_pos : 0 < W := by rw [hW_eq]; decide
  have hW128 : W ≤ 128 := by rw [hW_eq]; decide
  have hD_m : m ≤ 2 ^ tierModD 3 := by rw [hm_eq]; decide
  have hD_cc : cc ≤ 2 ^ 18 := by rw [hcc_eq]; decide
  dsimp only [q128, qMod]; unfold momentPipeModWith momentPipeFastV2With; dsimp only
  simp only [load_eq, loadPair_eq, loadQuad_eq, loadList_eq]
  rw [ite_eq_left hst1, ite_eq_left hst1, show sw = w from by dsimp only [sw]; rw [ite_eq_left hst1], mkSpreadMasksL_eq]
  have h1 := hsp128 1 x1 (by decide) (by decide); have h3 := hsp128 3 x3 (by decide) (by decide)
  have h5 := hsp128 5 x5 (by decide) (by decide); have h7 := hsp128 7 x7 (by decide) (by decide)
  have h2 := hsp128 2 x2 (by decide) (by decide); have h4 := hsp128 4 x4 (by decide) (by decide)
  have h6 := hsp128 6 x6 (by decide) (by decide)
  simp only [Nat.reduceMul] at h1 h3 h5 h7 h2 h4 h6
  rw [h1.1, h1.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, h2.1, h2.2, h4.1, h4.2, h6.1, h6.2]
  obtain ⟨u10, u11, u12, u13, hl1, he10, he11, hs1⟩ := hsh 1 x1 (by decide) (by decide)
  obtain ⟨u30, u31, u32, u33, hl3, he30, he31, hs3⟩ := hsh 3 x3 (by decide) (by decide)
  obtain ⟨u50, u51, u52, u53, hl5, he50, he51, hs5⟩ := hsh 5 x5 (by decide) (by decide)
  obtain ⟨u70, u71, u72, u73, hl7, he70, he71, hs7⟩ := hsh 7 x7 (by decide) (by decide)
  obtain ⟨u20, u21, u22, u23, hl2, he20, he21, hs2⟩ := hsh 2 x2 (by decide) (by decide)
  obtain ⟨u40, u41, u42, u43, hl4, he40, he41, hs4⟩ := hsh 4 x4 (by decide) (by decide)
  obtain ⟨u60, u61, u62, u63, hl6, he60, he61, hs6⟩ := hsh 6 x6 (by decide) (by decide)
  rw [hs1, hs3, hs5, hs7, hs2, hs4, hs6,
      hsl4 1 x1 (by decide) (by decide), hsl4 3 x3 (by decide) (by decide),
      hsl4 5 x5 (by decide) (by decide), hsl4 7 x7 (by decide) (by decide),
      hsl4 2 x2 (by decide) (by decide), hsl4 4 x4 (by decide) (by decide),
      hsl4 6 x6 (by decide) (by decide)]
  intro r hr; rw [hcnt_eq r hr]; refine ⟨?_, ?_, ?_, ?_⟩
  · let C := fun b => 420 * zl w (Q - 1 - 1 * o) 0 x1 b + 140 * zl w (Q - 3 - 3 * o) 0 x3 b +
      84 * zl w (Q - 5 - 5 * o) 0 x5 b + 60 * zl w (Q - 7 - 7 * o) 0 x7 b
    let R := fun b => 2520 * zl w (Q - 1 - 1 * o) 0 x1 b + 560 * zl w (Q - 3 - 3 * o) 0 x3 b +
      168 * zl w (Q - 5 - 5 * o) 0 x5 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 1 - 1 * o) 0 x1 b; have := zl_lt w (Q - 3 - 3 * o) 0 x3 b
      have := zl_lt w (Q - 5 - 5 * o) 0 x5 b; have := zl_lt w (Q - 7 - 7 * o) 0 x7 b; dsimp only [C]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 1 - 1 * o) 0 x1 b; have := zl_lt w (Q - 3 - 3 * o) 0 x3 b
      have := zl_lt w (Q - 5 - 5 * o) 0 x5 b; dsimp only [R]; omega
    rw [linQuad4_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (zl w (Q - 1 - 1 * o) 0 x1) (zl w (Q - 3 - 3 * o) 0 x3)
          (zl w (Q - 5 - 5 * o) 0 x5) (zl w (Q - 7 - 7 * o) 0 x7)
          (fun _ _ => ⟨hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _,
                       hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 7 x7 _, hg_lt 7 x7 _, hg_lt 7 x7 _, hg_lt 7 x7 _⟩)
          (fun j hj => ⟨hg0 1 x1 j (by decide) hj, hg0 3 x3 j (by decide) hj, hg0 5 x5 j (by decide) hj, hg0 7 x7 j (by decide) hj⟩)
          (fun j hj => ⟨hg1 1 x1 j 1 (by decide) hj (by decide), hg1 3 x3 j 1 (by decide) hj (by decide), hg1 5 x5 j 1 (by decide) hj (by decide), hg1 7 x7 j 1 (by decide) hj (by decide),
                        hg1 1 x1 j 2 (by decide) hj (by decide), hg1 3 x3 j 2 (by decide) hj (by decide), hg1 5 x5 j 2 (by decide) hj (by decide), hg1 7 x7 j 2 (by decide) hj (by decide),
                        hg1 1 x1 j 3 (by decide) hj (by decide), hg1 3 x3 j 3 (by decide) hj (by decide), hg1 5 x5 j 3 (by decide) hj (by decide), hg1 7 x7 j 3 (by decide) hj (by decide)⟩),
        linQuad3_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ (zl w (Q - 1 - 1 * o) 0 x1) (zl w (Q - 3 - 3 * o) 0 x3) (zl w (Q - 5 - 5 * o) 0 x5)
          (fun _ _ => ⟨hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _,
                       hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _⟩)
          (fun j hj => ⟨hg0 1 x1 j (by decide) hj, hg0 3 x3 j (by decide) hj, hg0 5 x5 j (by decide) hj⟩)
          (fun j hj => ⟨hg1 1 x1 j 1 (by decide) hj (by decide), hg1 3 x3 j 1 (by decide) hj (by decide), hg1 5 x5 j 1 (by decide) hj (by decide),
                        hg1 1 x1 j 2 (by decide) hj (by decide), hg1 3 x3 j 2 (by decide) hj (by decide), hg1 5 x5 j 2 (by decide) hj (by decide),
                        hg1 1 x1 j 3 (by decide) hj (by decide), hg1 3 x3 j 3 (by decide) hj (by decide), hg1 5 x5 j 3 (by decide) hj (by decide)⟩)]
    simp only [scale_pack, pack_add]
    exact combMod4_eq_combineS hW_pos hW128 (by omega) (by omega) hD_m hD_cc (Q - 7) _ C R
      (fun b hb => (hC_bd b hb).trans_lt (by omega))
      (by have := htot_bd (Q - 7) C R (by omega) hC_bd hR_bd; exact (Nat.add_le_add hlowPL_bd this).trans_lt htot_cap) r hr
  · let C := fun b => 210 * zl w (Q - 2 - 2 * o) 0 x2 (b + 2) + 105 * zl w (Q - 4 - 4 * o) 0 x4 (b + 4) +
      70 * zl w (Q - 6 - 6 * o) 0 x6 (b + 6)
    let R := fun b => 420 * zl w (Q - 2 - 2 * o) 0 x2 (b + 2) + 420 * zl w (Q - 4 - 4 * o) 0 x4 (b + 4) +
      420 * zl w (Q - 6 - 6 * o) 0 x6 (b + 6)
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 2 - 2 * o) 0 x2 (b + 2); have := zl_lt w (Q - 4 - 4 * o) 0 x4 (b + 4)
      have := zl_lt w (Q - 6 - 6 * o) 0 x6 (b + 6); dsimp only [C]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 2 - 2 * o) 0 x2 (b + 2); have := zl_lt w (Q - 4 - 4 * o) 0 x4 (b + 4)
      have := zl_lt w (Q - 6 - 6 * o) 0 x6 (b + 6); dsimp only [R]; omega
    have hlt246 : ∀ j < m + 2, u20 j < 2 ^ w ∧ u21 j < 2 ^ w ∧ u22 j < 2 ^ w ∧ u23 j < 2 ^ w ∧
        u40 j < 2 ^ w ∧ u41 j < 2 ^ w ∧ u42 j < 2 ^ w ∧ u43 j < 2 ^ w ∧
        u60 j < 2 ^ w ∧ u61 j < 2 ^ w ∧ u62 j < 2 ^ w ∧ u63 j < 2 ^ w := fun j hj =>
      ⟨(hl2 j hj).1, (hl2 j hj).2.1, (hl2 j hj).2.2.1, (hl2 j hj).2.2.2,
       (hl4 j hj).1, (hl4 j hj).2.1, (hl4 j hj).2.2.1, (hl4 j hj).2.2.2,
       (hl6 j hj).1, (hl6 j hj).2.1, (hl6 j hj).2.2.1, (hl6 j hj).2.2.2⟩
    have he0_246 : ∀ j < m, u20 j = zl w (Q - 2 - 2 * o) 0 x2 (4 * j + 2) ∧ u40 j = zl w (Q - 4 - 4 * o) 0 x4 (4 * j + 4) ∧ u60 j = zl w (Q - 6 - 6 * o) 0 x6 (4 * j + 6) :=
      fun j hj => ⟨he20 j hj, he40 j hj, he60 j hj⟩
    have he1_246 : ∀ j < m1, u21 j = zl w (Q - 2 - 2 * o) 0 x2 (4 * j + 1 + 2) ∧ u41 j = zl w (Q - 4 - 4 * o) 0 x4 (4 * j + 1 + 4) ∧ u61 j = zl w (Q - 6 - 6 * o) 0 x6 (4 * j + 1 + 6) ∧
        u22 j = zl w (Q - 2 - 2 * o) 0 x2 (4 * j + 2 + 2) ∧ u42 j = zl w (Q - 4 - 4 * o) 0 x4 (4 * j + 2 + 4) ∧ u62 j = zl w (Q - 6 - 6 * o) 0 x6 (4 * j + 2 + 6) ∧
        u23 j = zl w (Q - 2 - 2 * o) 0 x2 (4 * j + 3 + 2) ∧ u43 j = zl w (Q - 4 - 4 * o) 0 x4 (4 * j + 3 + 4) ∧ u63 j = zl w (Q - 6 - 6 * o) 0 x6 (4 * j + 3 + 6) :=
      fun j hj => ⟨(he21 j hj).1, (he41 j hj).1, (he61 j hj).1, (he21 j hj).2.1, (he41 j hj).2.1, (he61 j hj).2.1, (he21 j hj).2.2, (he41 j hj).2.2, (he61 j hj).2.2⟩
    rw [hq3s,
        linQuad3_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ (fun b => zl w (Q - 2 - 2 * o) 0 x2 (b + 2))
          (fun b => zl w (Q - 4 - 4 * o) 0 x4 (b + 4)) (fun b => zl w (Q - 6 - 6 * o) 0 x6 (b + 6)) hlt246 he0_246 he1_246,
        linQuad3_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ (fun b => zl w (Q - 2 - 2 * o) 0 x2 (b + 2))
          (fun b => zl w (Q - 4 - 4 * o) 0 x4 (b + 4)) (fun b => zl w (Q - 6 - 6 * o) 0 x6 (b + 6)) hlt246 he0_246 he1_246]
    have hR128 : 420 * (packed 128 cc (fun b => zl w (Q - 2 - 2 * o) 0 x2 (b + 2)) +
        packed 128 cc (fun b => zl w (Q - 4 - 4 * o) 0 x4 (b + 4)) +
        packed 128 cc (fun b => zl w (Q - 6 - 6 * o) 0 x6 (b + 6))) = packed 128 cc R := by
      rw [Nat.mul_add, Nat.mul_add]; simp only [scale_pack, pack_add]; rfl
    rw [hR128]; simp only [scale_pack, pack_add]
    exact combMod4_eq_combineS hW_pos hW128 (by omega) (by omega) hD_m hD_cc Q _ C R
      (fun b hb => (hC_bd b hb).trans_lt (by omega))
      (by have := htot_bd Q C R le_rfl hC_bd hR_bd; exact (Nat.add_le_add hlowNL_bd this).trans_lt htot_cap) r hr
  · let C := fun b => 420 * zl w (Q - 1 - 1 * o) 0 x1 (b + 1) + 140 * zl w (Q - 3 - 3 * o) 0 x3 (b + 3) +
      84 * zl w (Q - 5 - 5 * o) 0 x5 (b + 5) + 60 * zl w (Q - 7 - 7 * o) 0 x7 (b + 7)
    let R := fun b => 420 * zl w (Q - 1 - 1 * o) 0 x1 (b + 1) + 420 * zl w (Q - 3 - 3 * o) 0 x3 (b + 3) +
      420 * zl w (Q - 5 - 5 * o) 0 x5 (b + 5) + 420 * zl w (Q - 7 - 7 * o) 0 x7 (b + 7)
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 1 - 1 * o) 0 x1 (b + 1); have := zl_lt w (Q - 3 - 3 * o) 0 x3 (b + 3)
      have := zl_lt w (Q - 5 - 5 * o) 0 x5 (b + 5); have := zl_lt w (Q - 7 - 7 * o) 0 x7 (b + 7); dsimp only [C]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 1 - 1 * o) 0 x1 (b + 1); have := zl_lt w (Q - 3 - 3 * o) 0 x3 (b + 3)
      have := zl_lt w (Q - 5 - 5 * o) 0 x5 (b + 5); have := zl_lt w (Q - 7 - 7 * o) 0 x7 (b + 7); dsimp only [R]; omega
    have hlt1357 : ∀ j < m + 2, u10 j < 2 ^ w ∧ u11 j < 2 ^ w ∧ u12 j < 2 ^ w ∧ u13 j < 2 ^ w ∧
        u30 j < 2 ^ w ∧ u31 j < 2 ^ w ∧ u32 j < 2 ^ w ∧ u33 j < 2 ^ w ∧
        u50 j < 2 ^ w ∧ u51 j < 2 ^ w ∧ u52 j < 2 ^ w ∧ u53 j < 2 ^ w ∧
        u70 j < 2 ^ w ∧ u71 j < 2 ^ w ∧ u72 j < 2 ^ w ∧ u73 j < 2 ^ w := fun j hj =>
      ⟨(hl1 j hj).1, (hl1 j hj).2.1, (hl1 j hj).2.2.1, (hl1 j hj).2.2.2,
       (hl3 j hj).1, (hl3 j hj).2.1, (hl3 j hj).2.2.1, (hl3 j hj).2.2.2,
       (hl5 j hj).1, (hl5 j hj).2.1, (hl5 j hj).2.2.1, (hl5 j hj).2.2.2,
       (hl7 j hj).1, (hl7 j hj).2.1, (hl7 j hj).2.2.1, (hl7 j hj).2.2.2⟩
    have he0_1357 : ∀ j < m, u10 j = zl w (Q - 1 - 1 * o) 0 x1 (4 * j + 1) ∧ u30 j = zl w (Q - 3 - 3 * o) 0 x3 (4 * j + 3) ∧
        u50 j = zl w (Q - 5 - 5 * o) 0 x5 (4 * j + 5) ∧ u70 j = zl w (Q - 7 - 7 * o) 0 x7 (4 * j + 7) :=
      fun j hj => ⟨he10 j hj, he30 j hj, he50 j hj, he70 j hj⟩
    have he1_1357 : ∀ j < m1, u11 j = zl w (Q - 1 - 1 * o) 0 x1 (4 * j + 1 + 1) ∧ u31 j = zl w (Q - 3 - 3 * o) 0 x3 (4 * j + 1 + 3) ∧
        u51 j = zl w (Q - 5 - 5 * o) 0 x5 (4 * j + 1 + 5) ∧ u71 j = zl w (Q - 7 - 7 * o) 0 x7 (4 * j + 1 + 7) ∧
        u12 j = zl w (Q - 1 - 1 * o) 0 x1 (4 * j + 2 + 1) ∧ u32 j = zl w (Q - 3 - 3 * o) 0 x3 (4 * j + 2 + 3) ∧
        u52 j = zl w (Q - 5 - 5 * o) 0 x5 (4 * j + 2 + 5) ∧ u72 j = zl w (Q - 7 - 7 * o) 0 x7 (4 * j + 2 + 7) ∧
        u13 j = zl w (Q - 1 - 1 * o) 0 x1 (4 * j + 3 + 1) ∧ u33 j = zl w (Q - 3 - 3 * o) 0 x3 (4 * j + 3 + 3) ∧
        u53 j = zl w (Q - 5 - 5 * o) 0 x5 (4 * j + 3 + 5) ∧ u73 j = zl w (Q - 7 - 7 * o) 0 x7 (4 * j + 3 + 7) :=
      fun j hj => ⟨(he11 j hj).1, (he31 j hj).1, (he51 j hj).1, (he71 j hj).1, (he11 j hj).2.1, (he31 j hj).2.1, (he51 j hj).2.1, (he71 j hj).2.1, (he11 j hj).2.2, (he31 j hj).2.2, (he51 j hj).2.2, (he71 j hj).2.2⟩
    rw [hq4s,
        linQuad4_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => zl w (Q - 1 - 1 * o) 0 x1 (b + 1)) (fun b => zl w (Q - 3 - 3 * o) 0 x3 (b + 3))
          (fun b => zl w (Q - 5 - 5 * o) 0 x5 (b + 5)) (fun b => zl w (Q - 7 - 7 * o) 0 x7 (b + 7)) hlt1357 he0_1357 he1_1357,
        linQuad4_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => zl w (Q - 1 - 1 * o) 0 x1 (b + 1)) (fun b => zl w (Q - 3 - 3 * o) 0 x3 (b + 3))
          (fun b => zl w (Q - 5 - 5 * o) 0 x5 (b + 5)) (fun b => zl w (Q - 7 - 7 * o) 0 x7 (b + 7)) hlt1357 he0_1357 he1_1357]
    have hR128 : 420 * (packed 128 cc (fun b => zl w (Q - 1 - 1 * o) 0 x1 (b + 1)) +
        packed 128 cc (fun b => zl w (Q - 3 - 3 * o) 0 x3 (b + 3)) +
        packed 128 cc (fun b => zl w (Q - 5 - 5 * o) 0 x5 (b + 5)) +
        packed 128 cc (fun b => zl w (Q - 7 - 7 * o) 0 x7 (b + 7))) = packed 128 cc R := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; simp only [scale_pack, pack_add]; rfl
    rw [hR128]; simp only [scale_pack, pack_add]
    exact combMod4_eq_combineS hW_pos hW128 (by omega) (by omega) hD_m hD_cc Q _ C R
      (fun b hb => (hC_bd b hb).trans_lt (by omega))
      (by have := htot_bd Q C R le_rfl hC_bd hR_bd; exact (Nat.add_le_add hlowPH_bd this).trans_lt htot_cap) r hr
  · let C := fun b => 210 * zl w (Q - 2 - 2 * o) 0 x2 b + 105 * zl w (Q - 4 - 4 * o) 0 x4 b +
      70 * zl w (Q - 6 - 6 * o) 0 x6 b
    let R := fun b => 840 * zl w (Q - 2 - 2 * o) 0 x2 b + 210 * zl w (Q - 4 - 4 * o) 0 x4 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 2 - 2 * o) 0 x2 b; have := zl_lt w (Q - 4 - 4 * o) 0 x4 b
      have := zl_lt w (Q - 6 - 6 * o) 0 x6 b; dsimp only [C]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := zl_lt w (Q - 2 - 2 * o) 0 x2 b; have := zl_lt w (Q - 4 - 4 * o) 0 x4 b; dsimp only [R]; omega
    rw [linQuad3_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ _ _ _ _ (zl w (Q - 2 - 2 * o) 0 x2) (zl w (Q - 4 - 4 * o) 0 x4) (zl w (Q - 6 - 6 * o) 0 x6)
          (fun _ _ => ⟨hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _,
                       hg_lt 6 x6 _, hg_lt 6 x6 _, hg_lt 6 x6 _, hg_lt 6 x6 _⟩)
          (fun j hj => ⟨hg0 2 x2 j (by decide) hj, hg0 4 x4 j (by decide) hj, hg0 6 x6 j (by decide) hj⟩)
          (fun j hj => ⟨hg1 2 x2 j 1 (by decide) hj (by decide), hg1 4 x4 j 1 (by decide) hj (by decide), hg1 6 x6 j 1 (by decide) hj (by decide),
                        hg1 2 x2 j 2 (by decide) hj (by decide), hg1 4 x4 j 2 (by decide) hj (by decide), hg1 6 x6 j 2 (by decide) hj (by decide),
                        hg1 2 x2 j 3 (by decide) hj (by decide), hg1 4 x4 j 3 (by decide) hj (by decide), hg1 6 x6 j 3 (by decide) hj (by decide)⟩),
        linQuad2_eq (w := w) (W := W) (L := m + 2) (m := m) (m1 := m1) hW_pos (by omega) (by omega) (by omega)
          _ _ _ _ _ _ _ _ (zl w (Q - 2 - 2 * o) 0 x2) (zl w (Q - 4 - 4 * o) 0 x4)
          (fun _ _ => ⟨hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _⟩)
          (fun j hj => ⟨hg0 2 x2 j (by decide) hj, hg0 4 x4 j (by decide) hj⟩)
          (fun j hj => ⟨hg1 2 x2 j 1 (by decide) hj (by decide), hg1 4 x4 j 1 (by decide) hj (by decide),
                        hg1 2 x2 j 2 (by decide) hj (by decide), hg1 4 x4 j 2 (by decide) hj (by decide),
                        hg1 2 x2 j 3 (by decide) hj (by decide), hg1 4 x4 j 3 (by decide) hj (by decide)⟩)]
    simp only [scale_pack, pack_add]
    exact combMod4_eq_combineS hW_pos hW128 (by omega) (by omega) hD_m hD_cc (Q - 6) _ C R
      (fun b hb => (hC_bd b hb).trans_lt (by omega))
      (by have := htot_bd (Q - 6) C R (by omega) hC_bd hR_bd; exact (Nat.add_le_add hlowNH_bd this).trans_lt htot_cap) r hr

end Task4791Tiers
