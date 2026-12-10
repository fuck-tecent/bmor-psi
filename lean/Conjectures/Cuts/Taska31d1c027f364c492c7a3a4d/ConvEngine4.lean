import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine3

open scoped BigOperators

namespace TA31D

/-! ### Part 6A: `ModMeta`, `modMetaOK`, `laneOfGrp`, and `rough57Val` -/

def qOffOf (q : ℕ) : ℕ :=
  if q = 53 then 0 else if q = 59 then 53
  else if q = 61 then 0 else if q = 67 then 61
  else if q = 71 then 0 else if q = 73 then 71
  else if q = 79 then 0 else if q = 83 then 79
  else if q = 89 then 0 else if q = 97 then 89
  else if q = 101 then 0 else 101

def bucketIdxOf (g b : ℕ) : ℕ :=
  (bucketsOf g).idxOf b

def laneOfGrp (G : GrpDesc) (j : ℕ) : ℕ :=
  let a := grpRes G j
  let q := G.q
  let g := gOf q
  let L := lOf q
  let bi := if g = 1 then 0 else bucketIdxOf g (a % g)
  let r := (invStep g L * (a / g)) % L
  qOffOf q + bi * L + r

structure ModMeta where
  G : GrpDesc
  d_M : ℕ
  rl : ℕ
  b0 : ℕ
  nTilesLo : ℕ
  D_lo : ℕ
  D_t3 : ℕ
  first : ℕ
  last : ℕ
  step : ℕ
  band : ℕ
  sh : ℕ
  grp : ℕ
  dlog : List (ℕ × ℕ)

def modMetaOK (mm : ModMeta) : Bool :=
  let M := grpM mm.G
  let phi := mm.G.phi
  let R := Nat.shiftLeft 1 mm.rl
  let sh_rl := Nat.sub 48 mm.rl
  let nLo := Nat.mul 512 mm.nTilesLo
  Nat.ble 3 mm.G.q && Nat.ble mm.G.q 105 &&
  Nat.ble 12 mm.rl && Nat.ble mm.rl 18 &&
  Nat.ble M (Nat.shiftLeft 1 mm.d_M) &&
  Nat.ble mm.nTilesLo (Nat.shiftLeft 1 12) &&
  Nat.blt mm.D_lo 24 && Nat.blt mm.D_t3 24 &&
  Nat.ble nLo (Nat.shiftLeft 1 mm.D_t3) &&
  Nat.ble (Nat.mul 33 splitMax) (Nat.mul (Nat.mul 32 R) (Nat.lcm 2 mm.G.q)) &&
  Nat.ble mm.b0 (Nat.shiftRight (fastLog 563).1 sh_rl) &&
  Nat.blt (Nat.sub (Nat.add (Nat.shiftRight (fastLog splitMax).1 sh_rl) 1) mm.b0) nLo &&
  Nat.blt 0 mm.first && Nat.blt 0 mm.step && Nat.blt mm.first mm.last &&
  Nat.ble (Nat.mul mm.step mm.last) upper &&
  Nat.blt (Nat.shiftRight (Nat.sub mm.last mm.first) mm.sh) 999999 &&
  Nat.ble mm.sh 10 &&
  Nat.blt (Nat.mul 6 (Nat.mul R phi)) (Nat.shiftLeft 1 23) &&
  Nat.blt (Nat.mul (Nat.mul 3 phi) (Nat.add (Nat.mul 2 mm.b0) 2)) (Nat.shiftLeft 1 27) &&
  Nat.blt (Nat.mul (Nat.mul 2 phi) (Nat.add (Nat.mul 3 mm.b0) 3)) (Nat.shiftLeft 1 27) &&
  Nat.blt mm.band (Nat.shiftLeft 1 20) && Nat.blt mm.step (Nat.shiftLeft 1 24) &&
  Nat.blt (Nat.mul 3 mm.b0) (Nat.shiftLeft 1 25) &&
  validDlog mm.G mm.dlog &&
  natEvery (fun c =>
    if Nat.beq (clsQ c) mm.G.q then
      Nat.beq (clsPhi c) phi && Nat.beq (clsFirst c) mm.first && Nat.beq (clsLast c) mm.last &&
      Nat.beq (clsStep c) mm.step && Nat.beq (clsBand c) mm.band &&
      Nat.beq (clsShSeg c) mm.sh && Nat.beq (clsGrp c) mm.grp &&
      natEvery (fun j =>
        if Nat.beq (grpRes mm.G j) (clsA c) then Nat.beq (clsLane c) (laneOfGrp mm.G j) else true) phi 0
    else true) 924 0

theorem modMetaOK_facts {mm : ModMeta} (hm : modMetaOK mm = true) :
    3 ≤ mm.G.q ∧ mm.G.q ≤ 105 ∧ 12 ≤ mm.rl ∧ mm.rl ≤ 18 ∧
    grpM mm.G ≤ 2 ^ mm.d_M ∧ mm.nTilesLo ≤ 2 ^ 12 ∧ mm.D_lo < 24 ∧ mm.D_t3 < 24 ∧
    512 * mm.nTilesLo ≤ 2 ^ mm.D_t3 ∧
    33 * splitMax ≤ 32 * 2 ^ mm.rl * (Nat.lcm 2 mm.G.q) ∧
    mm.b0 ≤ (fastLog 563).1 >>> (48 - mm.rl) ∧
    (fastLog splitMax).1 >>> (48 - mm.rl) + 1 - mm.b0 < 512 * mm.nTilesLo ∧
    0 < mm.first ∧ 0 < mm.step ∧ mm.first < mm.last ∧ mm.step * mm.last ≤ upper ∧
    (mm.last - mm.first) >>> mm.sh < 999999 ∧ mm.sh ≤ 10 ∧
    6 * 2 ^ mm.rl * mm.G.phi < 2 ^ 23 ∧
    3 * mm.G.phi * (2 * mm.b0 + 2) < 2 ^ 27 ∧
    2 * mm.G.phi * (3 * mm.b0 + 3) < 2 ^ 27 ∧
    mm.band < 2 ^ 20 ∧ mm.step < 2 ^ 24 ∧ 3 * mm.b0 < 2 ^ 25 ∧
    validDlog mm.G mm.dlog = true ∧
    (∀ c < 924, clsQ c = mm.G.q →
      clsPhi c = mm.G.phi ∧ clsFirst c = mm.first ∧ clsLast c = mm.last ∧
      clsStep c = mm.step ∧ clsBand c = mm.band ∧ clsShSeg c = mm.sh ∧ clsGrp c = mm.grp ∧
      ∀ j < mm.G.phi, grpRes mm.G j = clsA c → clsLane c = laneOfGrp mm.G j) := by
  unfold modMetaOK at hm; dsimp only at hm
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, hsh1] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq3, hq105⟩, hrl12⟩, hrl18⟩, hdM⟩, hnT⟩, hDlo⟩, hDt3⟩, hLoDt3⟩,
    h1⟩, hb0_le⟩, hb0_hi⟩, hfirst0⟩, hstep0⟩, hfl⟩, hlast_up⟩, hs999⟩, hsh10⟩,
    hD23⟩, h3phi27⟩, h2phi27⟩, hband20⟩, hstep24⟩, h3b25⟩, hvd⟩, hcls⟩ := hm
  refine ⟨hq3, hq105, hrl12, hrl18, hdM, hnT, hDlo, hDt3, hLoDt3,
    h1, hb0_le, hb0_hi, hfirst0, hstep0, hfl, hlast_up, hs999, hsh10,
    by rw [Nat.mul_assoc]; exact hD23, h3phi27, h2phi27, hband20, hstep24, h3b25, hvd, ?_⟩
  intro c hc hcq
  have h := natEvery_cover _ 924 0 hcls c (Nat.zero_le _) hc
  dsimp only at h; simp only [hcq, ite_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hphi, hF⟩, hL⟩, hSt⟩, hBd⟩, hSh⟩, hGr⟩, hLn⟩ := h
  refine ⟨hphi, hF, hL, hSt, hBd, hSh, hGr, fun j hj hga => ?_⟩
  have h2 := natEvery_cover _ mm.G.phi 0 hLn j (Nat.zero_le _) (by omega)
  dsimp only at h2; simp only [hga, ite_true, Nat.beq_eq] at h2; exact h2

noncomputable def rough57Val : ℕ :=
  buildRough57 (precomputeGroups blockLen grp562) (allBits blockLen)

theorem buildRough57_sound :
    ∀ s < 57 * blockLen, rough57Val.testBit s = true ↔ cutoff < (val6 0 s).minFac :=
  fun _ hs => buildRough57_testBit hs

/-! ### Part 6B: Zero-`ConvSpl` Direct Final Sweep (`DirectSweepCtx`, `sweepDirectInner/Outer`) -/

structure DirectSweepCtx where
  mTab : ℕ
  G : GrpDesc
  M : ℕ
  rl : ℕ
  R : ℕ
  b0 : ℕ
  nBinsLo : ℕ
  nBinsT : ℕ
  first : ℕ
  step : ℕ
  nKnots : ℕ
  band : ℕ
  sh : ℕ
  maskSh : ℕ
  D_val : ℕ
  S_step : ℕ
  S : ℕ
  maskS : ℕ
  mask64S : ℕ
  mask4096S : ℕ
  mTop26_1 : ℕ
  mTop2_1 : ℕ
  guard63 : ℕ
  canonGuard63 : ℕ
  ones64 : ℕ
  m32_64 : ℕ
  m54_64 : ℕ
  m60_64 : ℕ
  spl : ℕ
  splL : ℕ
  laneMap : List (ℕ × ℕ)
  sp32to64 : List (ℕ × ℕ × ℕ)

noncomputable def sweepDirectInner (sw : DirectSweepCtx) :
    ℕ → ℕ → BufCursorW → BufCursorW → BufCursorW → BufCursorW → SplCacheQ → ℕ →
      Option (BufCursorW × BufCursorW × BufCursorW × BufCursorW × SplCacheQ × ℕ)
  | 0, _, pL, pH, tL, tH, sc, B => some (pL, pH, tL, tH, sc, B)
  | rem + 1, ki, pL, pH, tL, tH, sc, B =>
    let N := Nat.mul (Nat.add sw.first ki) sw.step
    let lg := fastLogWith sw.mTab N
    let K_hi := Nat.shiftRight lg.2 (Nat.sub 48 sw.rl)
    let K16_lo := Nat.shiftRight lg.1 (Nat.sub 44 sw.rl)
    let cPL_raw := if Nat.blt K16_lo 33 then 0 else Nat.shiftRight (Nat.sub K16_lo 33) 4
    let cTL_raw := if Nat.blt K16_lo 49 then 0 else Nat.shiftRight (Nat.sub K16_lo 49) 4
    let b2 := Nat.mul 2 sw.b0
    let b3 := Nat.mul 3 sw.b0
    let cPL := if Nat.blt cPL_raw b2 then 0 else Nat.min (Nat.add (Nat.sub cPL_raw b2) 1) sw.nBinsLo
    let cPH := if Nat.blt K_hi b2 then 0 else Nat.min (Nat.add (Nat.sub K_hi b2) 1) sw.nBinsLo
    let cTL := if Nat.blt cTL_raw b3 then 0 else Nat.min (Nat.add (Nat.sub cTL_raw b3) 1) sw.nBinsT
    let cTH := if Nat.blt K_hi b3 then 0 else Nat.min (Nat.add (Nat.sub K_hi b3) 1) sw.nBinsT
    let unp := unpack32to64 sw.sp32to64
    match advanceCursorToW sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 unp cPL pL with
    | none => none
    | some pL1 =>
    match advanceCursorToW sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 unp cPH pH with
    | none => none
    | some pH1 =>
    match advanceCursorToW sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 unp cTL tL with
    | none => none
    | some tL1 =>
    match advanceCursorToW sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 unp cTH tH with
    | none => none
    | some tH1 =>
    if Nat.beq (Nat.land pL1.cnt sw.m32_64) pL1.cnt &&
       Nat.beq (Nat.land pH1.cnt sw.m32_64) pH1.cnt &&
       Nat.beq (Nat.land tL1.cnt sw.m32_64) tL1.cnt &&
       Nat.beq (Nat.land tH1.cnt sw.m32_64) tH1.cnt &&
       Nat.beq (Nat.land pL1.wsum sw.m54_64) pL1.wsum &&
       Nat.beq (Nat.land pH1.wsum sw.m54_64) pH1.wsum &&
       Nat.beq (Nat.land tL1.wsum sw.m54_64) tL1.wsum &&
       Nat.beq (Nat.land tH1.wsum sw.m54_64) tH1.wsum then
      let sR := Nat.shiftRight ki sw.sh
      let rR := Nat.land ki sw.maskSh
      match refreshSplQ sw.spl sw.splL sR sw.laneMap sc with
      | none => none
      | some sc1 =>
      forceNat (Nat.shiftLeft (Nat.add sc1.y0 (Nat.land (Nat.shiftRight (Nat.mul sc1.dy rR) sw.sh) sw.m32_64)) 12) fun ctrV =>
      let lim := Nat.mul (Nat.mul 16 (Nat.sub N sw.step)) (Nat.mul sw.D_val sw.D_val)
      let B1 := Nat.shiftRight (Nat.add B (Nat.div lim B)) 1
      let B' := if Nat.blt lim (Nat.mul B1 B1) then Nat.div lim B1 else B1
      if Nat.ble (Nat.mul B' B') lim && Nat.blt B' (Nat.shiftLeft 1 50) then
        forceNat (Nat.add pL1.wsum (Nat.mul b2 pL1.cnt)) fun pNL =>
        forceNat (Nat.add (Nat.add pH1.wsum (Nat.mul (Nat.add b2 2) pH1.cnt))
          (Nat.land (Nat.shiftRight (Nat.add pH1.cnt (Nat.mul 15 sw.ones64)) 4) sw.m60_64)) fun pNH =>
        forceNat (Nat.add tL1.wsum (Nat.mul b3 tL1.cnt)) fun tNL =>
        forceNat (Nat.add (Nat.add tH1.wsum (Nat.mul (Nat.add b3 3) tH1.cnt))
          (Nat.land (Nat.shiftRight (Nat.add tH1.cnt (Nat.mul 15 sw.ones64)) 4) sw.m60_64)) fun tNH =>
        let phi := sw.G.phi
        let S_main := Nat.mul (Nat.mul 6 sw.R) N
        let cU_lhs := Nat.add (Nat.mul (Nat.add sw.band smallCap) sw.D_val) sw.S_step
        let cU_rhs := Nat.add S_main B'
        let cL_lhs := Nat.add (Nat.add S_main sw.S_step) (Nat.mul sw.band sw.D_val)
        forceNat (Nat.add (Nat.add (Nat.mul ctrV sw.D_val) (Nat.mul (Nat.mul 2 phi) tNH)) (Nat.mul cU_lhs sw.ones64)) fun lhsU =>
        forceNat (Nat.add (Nat.mul (Nat.mul 3 phi) pNL) (Nat.mul cU_rhs sw.ones64)) fun rhsU =>
        forceNat (Nat.add (Nat.mul (Nat.mul 3 phi) pNH) (Nat.mul cL_lhs sw.ones64)) fun lhsL =>
        forceNat (Nat.add (Nat.add (Nat.mul ctrV sw.D_val) (Nat.mul (Nat.mul 2 phi) tNL)) (Nat.mul B' sw.ones64)) fun rhsL =>
        if Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsU) lhsU) sw.canonGuard63) sw.canonGuard63 &&
           Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsL) lhsL) sw.canonGuard63) sw.canonGuard63 then
          sweepDirectInner sw rem (Nat.add ki 1) pL1 pH1 tL1 tH1 sc1 B'
        else none
      else none
    else none

noncomputable def sweepDirectOuter (sw : DirectSweepCtx) :
    ℕ → ℕ → BufCursorW → BufCursorW → BufCursorW → BufCursorW → SplCacheQ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | remBlk + 1, ki, pL, pH, tL, tH, sc, B =>
    if Nat.ble sw.nKnots ki then true
    else
      let len := Nat.min 256 (Nat.sub sw.nKnots ki)
      match sweepDirectInner sw len ki pL pH tL tH sc B with
      | none => false
      | some (pL', pH', tL', tH', sc', B') =>
        sweepDirectOuter sw remBlk (Nat.add ki len) pL' pH' tL' tH' sc' B'

set_option maxHeartbeats 2400000 in
theorem sweepDirectOuter_sound {mm : ModMeta} {binLo : ℕ → ℕ}
    {Pfn Tfn : ℕ → ℕ → ℕ} {sw : DirectSweepCtx} {B0 : ℕ}
    (hm : modMetaOK mm = true) (hb0_pos : 1 ≤ mm.b0)
    (h3nLo : 3 * (512 * mm.nTilesLo) ≤ 2 ^ mm.D_t3)
    (hVLo : ValidBinFn64 (2 ^ mm.rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + 512 * mm.nTilesLo)
    (hP_b : ∀ (N lN_lo lN_hi cPL cPH j : ℕ), 1 ≤ N → N ≤ mm.last * mm.step → j < mm.G.phi →
      (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) →
      (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ) →
      (cPL = 0 ∨ 16 * (2 * mm.b0 + (cPL - 1)) + 33 ≤ lN_lo >>> (44 - mm.rl)) →
      cPH = (if lN_hi >>> (48 - mm.rl) < 2 * mm.b0 then 0 else min (lN_hi >>> (48 - mm.rl) - 2 * mm.b0 + 1) (2 ^ mm.D_lo)) →
      (((∑ t ∈ Finset.range cPL, t * Pfn t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, Pfn t j) : ℕ) : ℝ) ≤
        ((2 ^ mm.rl : ℕ) : ℝ) * (∑ p ∈ roughPairs mm.G.q N (grpRes mm.G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ∧
      ((2 ^ mm.rl : ℕ) : ℝ) * (∑ p ∈ roughPairs mm.G.q N (grpRes mm.G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        (((∑ t ∈ Finset.range cPH, t * Pfn t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, Pfn t j) +
          (((∑ t ∈ Finset.range cPH, Pfn t j) + 15) >>> 4) : ℕ) : ℝ))
    (hTfn : Tfn = conv2DGrp mm.G (conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo)
        (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (2 ^ mm.D_t3) (2 ^ mm.D_t3))
      (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (2 ^ mm.D_t3) (2 ^ mm.D_t3))
    (hPlt32 : ∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, Pfn t j < 2 ^ 32)
    (hTlt32 : ∀ t < 2 ^ mm.D_t3, ∀ j < mm.G.phi, Tfn t j < 2 ^ 32)
    (hsw : sw = ⟨mantissaPacked, mm.G, grpM mm.G, mm.rl, 2 ^ mm.rl, mm.b0, 2 ^ mm.D_lo, 2 ^ mm.D_t3,
      mm.first, mm.step, mm.last - mm.first + 1, mm.band, mm.sh, allBits mm.sh,
      6 * (2 ^ mm.rl * mm.G.phi), 6 * 2 ^ mm.rl * mm.step, 64 * grpM mm.G,
      allBits (64 * grpM mm.G), allBits (64 * (64 * grpM mm.G)), allBits (4096 * (64 * grpM mm.G)),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 38), packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 62),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 63),
      packW 64 (grpM mm.G) (fun k => if grpIsCanon mm.G k then 2 ^ 63 else 0),
      packW 64 (grpM mm.G) (fun _ => 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 32 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 54 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 60 - 1),
      grpSpline mm.grp, grpLen mm.grp, mkLaneMapGrp mm.G (laneOfGrp mm.G),
      mkLaneSpread 32 0 (64 * grpM mm.G) (grpM mm.G) mm.d_M⟩) :
    let M := grpM mm.G
    let XP := packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp mm.G Pfn t))
    let XT := packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp mm.G Tfn t))
    let p0 : BufCursorW := ⟨0, 0, 0, 0, 0, 0, 0, XP⟩
    let t0 : BufCursorW := ⟨0, 0, 0, 0, 0, 0, 0, XT⟩
    let nBlks := ((mm.last - mm.first) >>> 8) + 1
    sweepDirectOuter sw nBlks 0 p0 p0 t0 t0 ⟨999999, 0, 0⟩ B0 = true →
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  obtain ⟨hq3, hq105, hrl12, hrl18, hdM, _, hDlo, hDt3, hLoDt3, _, _, _,
    hfirst0, hstep0, hfl, hlast_up, hs999, hsh10, hD23, h3phi27, h2phi27,
    hband20, hstep24, h3b25, hvd, hcls_meta⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl
  set nBinsLo := 2 ^ mm.D_lo; set nBinsT := 2 ^ mm.D_t3; set nKnots := mm.last - mm.first + 1
  set D_val := 6 * (R * phi)
  have hM0 : 0 < M := grpM_pos hG
  have hphi0 : 0 < phi := grpPhi_pos hG
  have hphi_le : phi ≤ 105 := by
    have h1 : G.phi ≤ G.q := by
      have hcard : ((Finset.range G.phi).image (grpRes G)).card ≤ (Finset.range G.q).card := by
        apply Finset.card_le_card; intro a ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by have := hG.1; omega))
      rw [Finset.card_image_of_injOn (fun j1 hj1 j2 hj2 he =>
        (validDlog_facts hvd).2.2.2.2.1 j1 (Finset.mem_range.mp hj1) j2 (Finset.mem_range.mp hj2) he),
        Finset.card_range, Finset.card_range] at hcard; exact hcard
    omega
  have hR0 : 0 < R := by positivity
  have hR_le : R ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hrl18
  have hnLo24 : nBinsLo < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hDlo
  have hnT24 : nBinsT < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hDt3
  have hPlt32M : ∀ t < nBinsLo, ∀ k < M, liftGrp G Pfn t k < 2 ^ 32 := fun t ht k _ => by
    unfold liftGrp; split_ifs with hcan; exact hPlt32 t ht _ (grpKIdx_grpJOfK hG hcan).2; decide
  have hTlt32M : ∀ t < nBinsT, ∀ k < M, liftGrp G Tfn t k < 2 ^ 32 := fun t ht k _ => by
    unfold liftGrp; split_ifs with hcan; exact hTlt32 t ht _ (grpKIdx_grpJOfK hG hcan).2; decide
  have hunpP : ∀ t < nBinsLo, unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M) (packW 32 M (liftGrp G Pfn t)) =
      packW 64 M (liftGrp G Pfn t) := fun t ht => unpack32to64_eq hM0 hdM (hPlt32M t ht)
  have hunpT : ∀ t < nBinsT, unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M) (packW 32 M (liftGrp G Tfn t)) =
      packW 64 M (liftGrp G Tfn t) := fun t ht => unpack32to64_eq hM0 hdM (hTlt32M t ht)
  set XP := packW (64 * M) nBinsLo (fun t => packW 32 M (liftGrp G Pfn t))
  set XT := packW (64 * M) nBinsT (fun t => packW 32 M (liftGrp G Tfn t))
  have hInner : ∀ rem ki pL pH tL tH sc B pL' pH' tL' tH' sc' B',
      ki + rem ≤ nKnots →
      BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pL → BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pH →
      BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tL → BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tH →
      SplCacheQGrpOK mm.grp G (laneOfGrp G) sc →
      sweepDirectInner sw rem ki pL pH tL tH sc B = some (pL', pH', tL', tH', sc', B') →
      BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pL' ∧ BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pH' ∧
      BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tL' ∧ BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tH' ∧
      SplCacheQGrpOK mm.grp G (laneOfGrp G) sc' ∧
      ∀ k < rem, ∀ c < 924, clsQ c = G.q → KnotOK c (mm.first + (ki + k)) := by
    intro rem; induction rem with
    | zero =>
      intro ki pL pH tL tH sc B pL' pH' tL' tH' sc' B' _ hpL hpH htL htH hsc hok
      unfold sweepDirectInner at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hok
      exact ⟨hpL, hpH, htL, htH, hsc, fun _ h => by omega⟩
    | succ rem ih =>
      intro ki pL pH tL tH sc B pL' pH' tL' tH' sc' B_out hkle hpL hpH htL htH hsc hok
      unfold sweepDirectInner at hok; rw [hsw] at hok; dsimp only at hok
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hND : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
      have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hNShl : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
      have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      simp only [hNA, hNS, hNM, hND, hNR, hNShl, hNL, hNMin, ite_natBlt] at hok
      set N := (mm.first + ki) * mm.step
      have hN1 : 1 ≤ N := Nat.mul_pos (by omega) hstep0
      have hN_up : N ≤ upper := le_trans (Nat.mul_le_mul_right mm.step (show mm.first + ki ≤ mm.last by dsimp [nKnots] at hkle; omega)) (by rw [Nat.mul_comm] at hlast_up; exact hlast_up)
      have hlg_eq : fastLogWith mantissaPacked N = fastLog N := fastLogWith_eq N
      have hlog := scaledLogSound (by omega : 0 < N); rw [← fastLog_eq tableOK, ← hlg_eq] at hlog
      set lg := fastLogWith mantissaPacked N
      set K_hi := lg.2 >>> (48 - mm.rl); set K16_lo := lg.1 >>> (44 - mm.rl)
      set cPL_raw := if K16_lo < 33 then 0 else (K16_lo - 33) >>> 4
      set cTL_raw := if K16_lo < 49 then 0 else (K16_lo - 49) >>> 4
      set cPL := if cPL_raw < 2 * mm.b0 then 0 else min (cPL_raw - 2 * mm.b0 + 1) nBinsLo
      set cPH := if K_hi < 2 * mm.b0 then 0 else min (K_hi - 2 * mm.b0 + 1) nBinsLo
      set cTL := if cTL_raw < 3 * mm.b0 then 0 else min (cTL_raw - 3 * mm.b0 + 1) nBinsT
      set cTH := if K_hi < 3 * mm.b0 then 0 else min (K_hi - 3 * mm.b0 + 1) nBinsT
      have hcPL_le : cPL ≤ nBinsLo := by dsimp [cPL]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      have hcPH_le : cPH ≤ nBinsLo := by dsimp [cPH]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      have hcTL_le : cTL ≤ nBinsT := by dsimp [cTL]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      have hcTH_le : cTH ≤ nBinsT := by dsimp [cTH]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      cases hAPL : advanceCursorToW (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M)) cPL pL with
      | none => rw [hAPL] at hok; cases hok
      | some pL1 =>
        rw [hAPL] at hok; dsimp only at hok
        cases hAPH : advanceCursorToW (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
            (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
            (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M)) cPH pH with
        | none => rw [hAPH] at hok; cases hok
        | some pH1 =>
          rw [hAPH] at hok; dsimp only at hok
          cases hATL : advanceCursorToW (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
              (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
              (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M)) cTL tL with
          | none => rw [hATL] at hok; cases hok
          | some tL1 =>
            rw [hATL] at hok; dsimp only at hok
            cases hATH : advanceCursorToW (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
                (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
                (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (unpack32to64 (mkLaneSpread 32 0 (64 * M) M mm.d_M)) cTH tH with
            | none => rw [hATH] at hok; cases hok
            | some tH1 =>
              rw [hATH] at hok; dsimp only at hok
              obtain ⟨hpPL, hOPL⟩ := advanceCursorToW_sound (by decide) (by decide) hM0 hdM hnLo24 hPlt32M hunpP hcPL_le hpL hAPL
              obtain ⟨hpPH, hOPH⟩ := advanceCursorToW_sound (by decide) (by decide) hM0 hdM hnLo24 hPlt32M hunpP hcPH_le hpH hAPH
              obtain ⟨hpTL, hOTL⟩ := advanceCursorToW_sound (by decide) (by decide) hM0 hdM hnT24 hTlt32M hunpT hcTL_le htL hATL
              obtain ⟨hpTH, hOTH⟩ := advanceCursorToW_sound (by decide) (by decide) hM0 hdM hnT24 hTlt32M hunpT hcTH_le htH hATH
              cases hchkCW : (Nat.beq (pL1.cnt &&& packW 64 M fun _ => 2 ^ 32 - 1) pL1.cnt &&
                  Nat.beq (pH1.cnt &&& packW 64 M fun _ => 2 ^ 32 - 1) pH1.cnt &&
                  Nat.beq (tL1.cnt &&& packW 64 M fun _ => 2 ^ 32 - 1) tL1.cnt &&
                  Nat.beq (tH1.cnt &&& packW 64 M fun _ => 2 ^ 32 - 1) tH1.cnt &&
                  Nat.beq (pL1.wsum &&& packW 64 M fun _ => 2 ^ 54 - 1) pL1.wsum &&
                  Nat.beq (pH1.wsum &&& packW 64 M fun _ => 2 ^ 54 - 1) pH1.wsum &&
                  Nat.beq (tL1.wsum &&& packW 64 M fun _ => 2 ^ 54 - 1) tL1.wsum &&
                  Nat.beq (tH1.wsum &&& packW 64 M fun _ => 2 ^ 54 - 1) tH1.wsum) with
              | false => rw [hchkCW] at hok; cases hok
              | true =>
                rw [hchkCW] at hok; simp only [ite_true] at hok
                simp only [Bool.and_eq_true, Nat.beq_eq] at hchkCW
                obtain ⟨⟨⟨⟨⟨⟨⟨hcpL, hcpH⟩, hctL⟩, hctH⟩, hwpL⟩, hwpH⟩, hwtL⟩, hwtH⟩ := hchkCW
                set sR := ki >>> mm.sh; set rR := ki &&& allBits mm.sh
                have hsR_lt : sR < 999999 := by
                  have : ki ≤ mm.last - mm.first := by dsimp [nKnots] at hkle; omega
                  have hdiv : ki >>> mm.sh ≤ (mm.last - mm.first) >>> mm.sh := by
                    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right this
                  omega
                have hrR_lt : rR < 2 ^ mm.sh := by
                  dsimp [rR]; rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
                cases hrfS : refreshSplQ (grpSpline mm.grp) (grpLen mm.grp) sR (mkLaneMapGrp G (laneOfGrp G)) sc with
                | none => rw [hrfS] at hok; cases hok
                | some sc1 =>
                  rw [hrfS] at hok; dsimp only at hok; simp only [forceNat_eq] at hok
                  obtain ⟨hSC1, hsc1s⟩ := refreshSplQGrp_sound hG hsR_lt hsc hrfS
                  have hSC1' := hSC1.resolve_left (by omega); rw [hsc1s] at hSC1'
                  set lim := 16 * (N - mm.step) * (D_val * D_val)
                  set B1 := (B + lim / B) >>> 1
                  set B' := if lim < B1 * B1 then lim / B1 else B1
                  cases hchkB : (Nat.ble (B' * B') lim && Nat.blt B' (1 <<< 50)) with
                  | false => rw [hchkB] at hok; cases hok
                  | true =>
                    rw [hchkB] at hok; simp only [ite_true, forceNat_eq] at hok
                    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchkB
                    have hB2_le : B' * B' ≤ lim := hchkB.1
                    have hB50 : B' < 2 ^ 50 := by have := hchkB.2; rwa [show (1 <<< 50 : ℕ) = 2 ^ 50 by decide] at this
                    set fCntPL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPL, liftGrp G Pfn t k
                    set fWPL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPL, t * liftGrp G Pfn t k
                    set fCntPH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPH, liftGrp G Pfn t k
                    set fWPH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPH, t * liftGrp G Pfn t k
                    set fCntTL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTL, liftGrp G Tfn t k
                    set fWTL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTL, t * liftGrp G Tfn t k
                    set fCntTH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTH, liftGrp G Tfn t k
                    set fWTH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTH, t * liftGrp G Tfn t k
                    have hpL_c : pL1.cnt = packW 64 M fCntPL := by simpa [hpPL] using hOPL.2.1
                    have hpL_w : pL1.wsum = packW 64 M fWPL := by simpa [hpPL] using hOPL.2.2.1
                    have hpH_c : pH1.cnt = packW 64 M fCntPH := by simpa [hpPH] using hOPH.2.1
                    have hpH_w : pH1.wsum = packW 64 M fWPH := by simpa [hpPH] using hOPH.2.2.1
                    have htL_c : tL1.cnt = packW 64 M fCntTL := by simpa [hpTL] using hOTL.2.1
                    have htL_w : tL1.wsum = packW 64 M fWTL := by simpa [hpTL] using hOTL.2.2.1
                    have htH_c : tH1.cnt = packW 64 M fCntTH := by simpa [hpTH] using hOTH.2.1
                    have htH_w : tH1.wsum = packW 64 M fWTH := by simpa [hpTH] using hOTH.2.2.1
                    have hbcPL : ∀ k < M, fCntPL k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpPL] using hOPL.2.2.2.1 k hk : fCntPL k < 2 ^ 38).trans (by decide)) (by rw [← hpL_c]; exact hcpL)
                    have hbcPH : ∀ k < M, fCntPH k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpPH] using hOPH.2.2.2.1 k hk : fCntPH k < 2 ^ 38).trans (by decide)) (by rw [← hpH_c]; exact hcpH)
                    have hbcTL : ∀ k < M, fCntTL k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpTL] using hOTL.2.2.2.1 k hk : fCntTL k < 2 ^ 38).trans (by decide)) (by rw [← htL_c]; exact hctL)
                    have hbcTH : ∀ k < M, fCntTH k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpTH] using hOTH.2.2.2.1 k hk : fCntTH k < 2 ^ 38).trans (by decide)) (by rw [← htH_c]; exact hctH)
                    have hbwPL : ∀ k < M, fWPL k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpPL] using hOPL.2.2.2.2.1 k hk : fWPL k < 2 ^ 62).trans (by decide)) (by rw [← hpL_w]; exact hwpL)
                    have hbwPH : ∀ k < M, fWPH k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpPH] using hOPH.2.2.2.2.1 k hk : fWPH k < 2 ^ 62).trans (by decide)) (by rw [← hpH_w]; exact hwpH)
                    have hbwTL : ∀ k < M, fWTL k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpTL] using hOTL.2.2.2.2.1 k hk : fWTL k < 2 ^ 62).trans (by decide)) (by rw [← htL_w]; exact hwtL)
                    have hbwTH : ∀ k < M, fWTH k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
                      (fun k hk => (by simpa [hpTH] using hOTH.2.2.2.2.1 k hk : fWTH k < 2 ^ 62).trans (by decide)) (by rw [← htH_w]; exact hwtH)
                    set fy0 : ℕ → ℕ := fun j => (grpSpline mm.grp >>> (32 * (grpLen mm.grp * sR + laneOfGrp G j))) &&& 0xffffffff
                    set fy1 : ℕ → ℕ := fun j => (grpSpline mm.grp >>> (32 * (grpLen mm.grp * (sR + 1) + laneOfGrp G j))) &&& 0xffffffff
                    set fCtr : ℕ → ℕ := fun k => (liftGrp G (fun _ j => fy0 j) 0 k + ((liftGrp G (fun _ j => fy1 j - fy0 j) 0 k * rR) >>> mm.sh)) <<< 12
                    have hctr_lt37 : ∀ k < M, fCtr k < 2 ^ 37 := fun k _ => by
                      dsimp [fCtr]; unfold liftGrp; split_ifs with hcan
                      · have hj := (grpKIdx_grpJOfK hG hcan).2
                        have h1 : fy1 (grpJOfK G k) < 2 ^ 25 := hSC1'.2.2.1 _ hj
                        have h2 : fy0 (grpJOfK G k) ≤ fy1 (grpJOfK G k) := hSC1'.2.2.2 _ hj
                        have h3 : ((fy1 (grpJOfK G k) - fy0 (grpJOfK G k)) * rR) >>> mm.sh ≤ fy1 (grpJOfK G k) - fy0 (grpJOfK G k) := by
                          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (le_of_lt hrR_lt))
                        dsimp only; rw [Nat.shiftLeft_eq]; omega
                      · simp
                    have hctrV_eq : ((sc1.y0 + (((sc1.dy * rR) >>> mm.sh) &&& packW 64 M (fun _ => 2 ^ 32 - 1))) <<< 12) =
                        packW 64 M fCtr := by
                      rw [hSC1'.1, hSC1'.2.1, packW64_mul_const]
                      rw [packW64_shiftRight_and_mask (sh := mm.sh) (b := 32) (by omega) (fun k _ => by
                        unfold liftGrp; split_ifs with hcan
                        · have hj := (grpKIdx_grpJOfK hG hcan).2
                          have h1 : fy1 (grpJOfK G k) < 2 ^ 25 := hSC1'.2.2.1 _ hj
                          have h2 : (fy1 (grpJOfK G k) - fy0 (grpJOfK G k)) * rR < 2 ^ 25 * 2 ^ mm.sh := Nat.mul_lt_mul'' (by omega) hrR_lt
                          have h3 : 2 ^ 25 * 2 ^ mm.sh ≤ 2 ^ (32 + mm.sh) := by rw [pow_add]; exact Nat.mul_le_mul_right _ (by decide)
                          exact lt_of_lt_of_le h2 h3
                        · simp)]
                      rw [packW_add, Nat.shiftLeft_eq, packW64_mul_const]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fCtr]; rw [Nat.shiftLeft_eq]
                    set fPNL : ℕ → ℕ := fun k => fWPL k + (2 * mm.b0) * fCntPL k
                    set fPNH : ℕ → ℕ := fun k => fWPH k + (2 * mm.b0 + 2) * fCntPH k + ((fCntPH k + 15) >>> 4)
                    set fTNL : ℕ → ℕ := fun k => fWTL k + (3 * mm.b0) * fCntTL k
                    set fTNH : ℕ → ℕ := fun k => fWTH k + (3 * mm.b0 + 3) * fCntTH k + ((fCntTH k + 15) >>> 4)
                    set S_main := 6 * R * N
                    set cU_lhs := (mm.band + smallCap) * D_val + 6 * R * mm.step
                    set cU_rhs := S_main + B'
                    set cL_lhs := S_main + 6 * R * mm.step + mm.band * D_val
                    set fLhsU : ℕ → ℕ := fun k => fCtr k * D_val + (2 * phi) * fTNH k + cU_lhs
                    set fRhsU : ℕ → ℕ := fun k => (3 * phi) * fPNL k + cU_rhs
                    set fLhsL : ℕ → ℕ := fun k => (3 * phi) * fPNH k + cL_lhs
                    set fRhsL : ℕ → ℕ := fun k => fCtr k * D_val + (2 * phi) * fTNL k + B'
                    have hpNL_eq : pL1.wsum + (2 * mm.b0) * pL1.cnt = packW 64 M fPNL := by
                      rw [hpL_w, hpL_c, Nat.mul_comm (2 * mm.b0), packW64_mul_const, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNL]; ring
                    have hpHc_eq : ((pH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1) =
                        packW 64 M (fun k => (fCntPH k + 15) >>> 4) := by
                      rw [hpH_c, packW64_const_mul_ones, packW_add]
                      exact packW64_shiftRight_and_mask (sh := 4) (b := 60) (by decide) (fun k hk => by have := hbcPH k hk; omega)
                    have hpNH_eq : pH1.wsum + (2 * mm.b0 + 2) * pH1.cnt +
                        (((pH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1)) =
                        packW 64 M fPNH := by
                      rw [hpHc_eq, hpH_w, hpH_c, Nat.mul_comm (2 * mm.b0 + 2), packW64_mul_const, packW_add, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNH]; ring
                    have htNL_eq : tL1.wsum + (3 * mm.b0) * tL1.cnt = packW 64 M fTNL := by
                      rw [htL_w, htL_c, Nat.mul_comm (3 * mm.b0), packW64_mul_const, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fTNL]; ring
                    have htHc_eq : ((tH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1) =
                        packW 64 M (fun k => (fCntTH k + 15) >>> 4) := by
                      rw [htH_c, packW64_const_mul_ones, packW_add]
                      exact packW64_shiftRight_and_mask (sh := 4) (b := 60) (by decide) (fun k hk => by have := hbcTH k hk; omega)
                    have htNH_eq : tH1.wsum + (3 * mm.b0 + 3) * tH1.cnt +
                        (((tH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1)) =
                        packW 64 M fTNH := by
                      rw [htHc_eq, htH_w, htH_c, Nat.mul_comm (3 * mm.b0 + 3), packW64_mul_const, packW_add, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fTNH]; ring
                    have hD23' : D_val < 2 ^ 23 := by dsimp [D_val]; rwa [← Nat.mul_assoc]
                    have hS_main_lt : S_main < 2 ^ 58 := by
                      have : 6 * R * N ≤ 6 * 2 ^ 18 * upper := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hR_le) hN_up
                      dsimp [S_main]; unfold upper at this; omega
                    have hS_step_lt : 6 * R * mm.step < 2 ^ 45 := by
                      have : 6 * R * mm.step ≤ 6 * 2 ^ 18 * 2 ^ 24 := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hR_le) (by omega)
                      omega
                    have hcU_lhs_lt : cU_lhs < 2 ^ 48 := by
                      have h1 : (mm.band + smallCap) * D_val ≤ (2 ^ 20 + smallCap) * 2 ^ 23 := Nat.mul_le_mul (by omega) (by omega)
                      dsimp [cU_lhs]; unfold smallCap at h1 ⊢; omega
                    have hcL_lhs_lt : cL_lhs < 2 ^ 59 := by
                      have h1 : mm.band * D_val ≤ 2 ^ 20 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by omega)
                      dsimp [cL_lhs]; omega
                    have hLhsU63 : ∀ k < M, fLhsU k < 2 ^ 63 := fun k hk => by
                      have h1 : fCtr k * D_val < 2 ^ 37 * 2 ^ 23 := Nat.mul_lt_mul'' (hctr_lt37 k hk) hD23'
                      have h2 : (2 * phi) * fWTH k ≤ 210 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by have := hbwTH k hk; omega)
                      have h3 : (2 * phi * (3 * mm.b0 + 3)) * fCntTH k ≤ 2 ^ 27 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by have := hbcTH k hk; omega)
                      have h4 : (2 * phi) * ((fCntTH k + 15) >>> 4) ≤ 210 * 2 ^ 29 := by
                        have : (fCntTH k + 15) >>> 4 ≤ 2 ^ 29 := by rw [Nat.shiftRight_eq_div_pow]; have := hbcTH k hk; omega
                        exact Nat.mul_le_mul (by omega) this
                      have h5 : (2 * phi) * fTNH k = (2 * phi) * fWTH k + (2 * phi * (3 * mm.b0 + 3)) * fCntTH k +
                          (2 * phi) * ((fCntTH k + 15) >>> 4) := by dsimp [fTNH]; ring
                      dsimp [fLhsU]; omega
                    have hRhsU63 : ∀ k < M, fRhsU k < 2 ^ 63 := fun k hk => by
                      have h1 : (3 * phi) * fWPL k ≤ 315 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by have := hbwPL k hk; omega)
                      have h2 : (3 * phi * (2 * mm.b0)) * fCntPL k ≤ 2 ^ 27 * 2 ^ 32 :=
                        Nat.mul_le_mul (by have : 3 * phi * (2 * mm.b0) ≤ 3 * phi * (2 * mm.b0 + 2) := Nat.mul_le_mul_left _ (by omega); omega)
                          (by have := hbcPL k hk; omega)
                      have h4 : (3 * phi) * fPNL k = (3 * phi) * fWPL k + (3 * phi * (2 * mm.b0)) * fCntPL k := by dsimp [fPNL]; ring
                      dsimp [fRhsU, cU_rhs]; omega
                    have hLhsL63 : ∀ k < M, fLhsL k < 2 ^ 63 := fun k hk => by
                      have h1 : (3 * phi) * fWPH k ≤ 315 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by have := hbwPH k hk; omega)
                      have h2 : (3 * phi * (2 * mm.b0 + 2)) * fCntPH k ≤ 2 ^ 27 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by have := hbcPH k hk; omega)
                      have h3 : (3 * phi) * ((fCntPH k + 15) >>> 4) ≤ 315 * 2 ^ 29 := by
                        have : (fCntPH k + 15) >>> 4 ≤ 2 ^ 29 := by rw [Nat.shiftRight_eq_div_pow]; have := hbcPH k hk; omega
                        exact Nat.mul_le_mul (by omega) this
                      have h5 : (3 * phi) * fPNH k = (3 * phi) * fWPH k + (3 * phi * (2 * mm.b0 + 2)) * fCntPH k +
                          (3 * phi) * ((fCntPH k + 15) >>> 4) := by dsimp [fPNH]; ring
                      dsimp [fLhsL]; omega
                    have hRhsL63 : ∀ k < M, fRhsL k < 2 ^ 63 := fun k hk => by
                      have h1 : fCtr k * D_val < 2 ^ 37 * 2 ^ 23 := Nat.mul_lt_mul'' (hctr_lt37 k hk) hD23'
                      have h2 : (2 * phi) * fWTL k ≤ 210 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by have := hbwTL k hk; omega)
                      have h3 : (2 * phi * (3 * mm.b0)) * fCntTL k ≤ 2 ^ 27 * 2 ^ 32 :=
                        Nat.mul_le_mul (by have : 2 * phi * (3 * mm.b0) ≤ 2 * phi * (3 * mm.b0 + 3) := Nat.mul_le_mul_left _ (by omega); omega)
                          (by have := hbcTL k hk; omega)
                      have h4 : (2 * phi) * fTNL k = (2 * phi) * fWTL k + (2 * phi * (3 * mm.b0)) * fCntTL k := by dsimp [fTNL]; ring
                      dsimp [fRhsL]; omega
                    set ctrV_pk := ((sc1.y0 + (((sc1.dy * rR) >>> mm.sh) &&& packW 64 M (fun _ => 2 ^ 32 - 1))) <<< 12)
                    set pNL_pk := pL1.wsum + (2 * mm.b0) * pL1.cnt
                    set pNH_pk := pH1.wsum + (2 * mm.b0 + 2) * pH1.cnt +
                      (((pH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1))
                    set tNL_pk := tL1.wsum + (3 * mm.b0) * tL1.cnt
                    set tNH_pk := tH1.wsum + (3 * mm.b0 + 3) * tH1.cnt +
                      (((tH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1))
                    set lhsU_pk := ctrV_pk * D_val + (2 * phi) * tNH_pk + cU_lhs * packW 64 M (fun _ => 1)
                    set rhsU_pk := (3 * phi) * pNL_pk + cU_rhs * packW 64 M (fun _ => 1)
                    set lhsL_pk := (3 * phi) * pNH_pk + cL_lhs * packW 64 M (fun _ => 1)
                    set rhsL_pk := ctrV_pk * D_val + (2 * phi) * tNL_pk + B' * packW 64 M (fun _ => 1)
                    have hlhsU_eq : lhsU_pk = packW 64 M fLhsU := by
                      dsimp [lhsU_pk]; rw [hctrV_eq, htNH_eq, packW64_mul_const, Nat.mul_comm (2 * phi),
                        packW64_mul_const, packW64_const_mul_ones, packW_add, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fLhsU]; ring
                    have hrhsU_eq : rhsU_pk = packW 64 M fRhsU := by
                      dsimp [rhsU_pk]; rw [hpNL_eq, Nat.mul_comm (3 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fRhsU]; ring
                    have hlhsL_eq : lhsL_pk = packW 64 M fLhsL := by
                      dsimp [lhsL_pk]; rw [hpNH_eq, Nat.mul_comm (3 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fLhsL]; ring
                    have hrhsL_eq : rhsL_pk = packW 64 M fRhsL := by
                      dsimp [rhsL_pk]; rw [hctrV_eq, htNL_eq, packW64_mul_const, Nat.mul_comm (2 * phi),
                        packW64_mul_const, packW64_const_mul_ones, packW_add, packW_add]
                      unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fRhsL]; ring
                    set cG63 := packW 64 M (fun k => if grpIsCanon G k then 2 ^ 63 else 0)
                    cases hchkUL : (Nat.beq ((packW 64 M (fun _ => 2 ^ 63) + rhsU_pk - lhsU_pk) &&& cG63) cG63 &&
                        Nat.beq ((packW 64 M (fun _ => 2 ^ 63) + rhsL_pk - lhsL_pk) &&& cG63) cG63) with
                    | false => rw [hchkUL] at hok; cases hok
                    | true =>
                      rw [hchkUL] at hok; simp only [ite_true] at hok; rw [← hsw] at hok
                      simp only [Bool.and_eq_true, Nat.beq_eq] at hchkUL
                      have hleU : ∀ j < phi, fLhsU (grpKIdx G j) ≤ fRhsU (grpKIdx G j) := by
                        have h := hchkUL.1; rw [hrhsU_eq, hlhsU_eq, packW_add] at h
                        exact packW64_guard_sub_bit_canon hG hRhsU63 hLhsU63 h
                      have hleL : ∀ j < phi, fLhsL (grpKIdx G j) ≤ fRhsL (grpKIdx G j) := by
                        have h := hchkUL.2; rw [hrhsL_eq, hlhsL_eq, packW_add] at h
                        exact packW64_guard_sub_bit_canon hG hRhsL63 hLhsL63 h
                      obtain ⟨hpL', hpH', htL', htH', hsc', hrest⟩ := ih (ki + 1) pL1 pH1 tL1 tH1 sc1 B'
                        pL' pH' tL' tH' sc' B_out (by omega) hOPL hOPH hOTL hOTH hSC1 hok
                      refine ⟨hpL', hpH', htL', htH', hsc', fun k hk c hc hcq => ?_⟩
                      cases k with
                      | zero =>
                        rw [Nat.add_zero]
                        obtain ⟨hcphi, hcF, hcL, hcSt, hcBd, hcSh, hcGr, hcLn⟩ := hcls_meta c hc hcq
                        have hA_b := clsA_bounds hc; rw [hcq] at hA_b
                        obtain ⟨j, hj, hga⟩ := validDlog_surj hvd hA_b.1 hA_b.2
                        have hln := hcLn j hj hga
                        have hN_le_last : N ≤ mm.last * mm.step := by dsimp [N]; exact Nat.mul_le_mul_right mm.step (by omega)
                        have hP_lane := hP_b N lg.1 lg.2 cPL cPH j hN1 hN_le_last hj hlog.1 hlog.2
                          (eval_cL_ok' (by omega : 1 ≤ 2 * mm.b0)) rfl
                        have hT_lane := tripleSum_gen_bounds (binLo := binLo) (rl := mm.rl) (b0 := mm.b0) (G := G)
                          (j := j) (N := N) (lN_lo := lg.1) (lN_hi := lg.2) (cTL := cTL) (cTH := cTH) (nT := nBinsT)
                          hrl12 hrl18 hN_up hN1 hcTL_le hcTH_le hvd hj hVLo
                          (fun u hu hr => ⟨(hbLo u hu hr).1, lt_of_lt_of_le (hbLo u hu hr).2 (Nat.add_le_add_left hLoDt3 mm.b0)⟩)
                          hlog (eval_cTL_ok (by omega : 1 ≤ 3 * mm.b0))
                          (fun u v w hru hrv hrw huvw => by
                            have hu_sp : u ≤ splitMax := by
                              by_contra hgt'; have h1 := rough_ge_563 hrv; have h2 := rough_ge_563 hrw
                              have h3 : (splitMax + 1) * 563 * 563 ≤ u * v * w := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2
                              have h4 : upper < (splitMax + 1) * 563 * 563 := by unfold upper splitMax; decide
                              omega
                            have hv_sp : v ≤ splitMax := by
                              by_contra hgt'; have h1 := rough_ge_563 hru; have h2 := rough_ge_563 hrw
                              have h3 : 563 * (splitMax + 1) * 563 ≤ u * v * w := Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) h2
                              have h4 : upper < 563 * (splitMax + 1) * 563 := by unfold upper splitMax; decide
                              omega
                            have hw_sp : w ≤ splitMax := by
                              by_contra hgt'; have h1 := rough_ge_563 hru; have h2 := rough_ge_563 hrv
                              have h3 : 563 * 563 * (splitMax + 1) ≤ u * v * w := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by omega)
                              have h4 : upper < 563 * 563 * (splitMax + 1) := by unfold upper splitMax; decide
                              omega
                            have hb1 := hbLo u (Finset.mem_range.mpr (by omega)) hru
                            have hb2 := hbLo v (Finset.mem_range.mpr (by omega)) hrv
                            have hb3 := hbLo w (Finset.mem_range.mpr (by omega)) hrw
                            have hu1 := rough_ge_563 hru; have hv1 := rough_ge_563 hrv; have hw1 := rough_ge_563 hrw
                            have hlt := (validBin_mul3_bounds (R := R) (A := (Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) (binA := binLo)
                              (by omega) (by omega) (by omega)
                              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hru⟩)
                              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrv⟩)
                              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrw⟩) hVLo).1
                            have hlog_le : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≤ Real.log (N : ℝ) :=
                              Real.log_le_log (by positivity) (by exact_mod_cast huvw)
                            have hsumR : ((binLo u + binLo v + binLo w : ℕ) : ℝ) ≤ (R : ℝ) * Real.log (N : ℝ) :=
                              le_trans hlt (mul_le_mul_of_nonneg_left hlog_le (by positivity))
                            have hls : (logScale : ℝ) = (R : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
                              unfold logScale; dsimp [R]; push_cast; rw [← pow_add, show mm.rl + (48 - mm.rl) = 48 by omega]; norm_num
                            have hdiv_gt : (lg.2 : ℝ) < ((K_hi : ℝ) + 1) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
                              dsimp [K_hi]; rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul lg.2 (2 ^ (48 - mm.rl)) (by positivity)
                            have hltR : ((binLo u + binLo v + binLo w : ℕ) : ℝ) < (K_hi : ℝ) + 1 := by
                              rw [hls] at hlog; have h2p : (0 : ℝ) < ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by positivity
                              have hmul := mul_le_mul_of_nonneg_right hsumR h2p.le
                              have hassoc : (R : ℝ) * Real.log (N : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) = (R : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) * Real.log (N : ℝ) := by ring
                              rw [hassoc] at hmul; exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (hmul.trans hlog.2) hdiv_gt) h2p.le
                            have hltN : binLo u + binLo v + binLo w < K_hi + 1 := by exact_mod_cast hltR
                            dsimp [cTH]; split_ifs with hlt0
                            · omega
                            · by_cases hm' : K_hi - 3 * mm.b0 + 1 ≤ nBinsT
                              · rw [Nat.min_eq_left hm']; omega
                              · rw [Nat.min_eq_right (by omega)]; omega)
                        have hTfn' : Tfn = conv2DGrp G (conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) nBinsT nBinsT) (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) nBinsT nBinsT := hTfn
                        dsimp only at hT_lane; rw [← hTfn'] at hT_lane
                        -- Simplify `fCntPL (grpKIdx G j)` etc. via `liftGrp_grpKIdx`!
                        have hEqPLc : fCntPL (grpKIdx G j) = ∑ t ∈ Finset.range cPL, Pfn t j := by
                          dsimp [fCntPL]; refine Finset.sum_congr rfl fun t _ => liftGrp_grpKIdx hG Pfn hj
                        have hEqPLw : fWPL (grpKIdx G j) = ∑ t ∈ Finset.range cPL, t * Pfn t j := by
                          dsimp [fWPL]; refine Finset.sum_congr rfl fun t _ => congrArg (t * ·) (liftGrp_grpKIdx hG Pfn hj)
                        have hEqPHc : fCntPH (grpKIdx G j) = ∑ t ∈ Finset.range cPH, Pfn t j := by
                          dsimp [fCntPH]; refine Finset.sum_congr rfl fun t _ => liftGrp_grpKIdx hG Pfn hj
                        have hEqPHw : fWPH (grpKIdx G j) = ∑ t ∈ Finset.range cPH, t * Pfn t j := by
                          dsimp [fWPH]; refine Finset.sum_congr rfl fun t _ => congrArg (t * ·) (liftGrp_grpKIdx hG Pfn hj)
                        have hEqTLc : fCntTL (grpKIdx G j) = ∑ t ∈ Finset.range cTL, Tfn t j := by
                          dsimp [fCntTL]; refine Finset.sum_congr rfl fun t _ => liftGrp_grpKIdx hG Tfn hj
                        have hEqTLw : fWTL (grpKIdx G j) = ∑ t ∈ Finset.range cTL, t * Tfn t j := by
                          dsimp [fWTL]; refine Finset.sum_congr rfl fun t _ => congrArg (t * ·) (liftGrp_grpKIdx hG Tfn hj)
                        have hEqTHc : fCntTH (grpKIdx G j) = ∑ t ∈ Finset.range cTH, Tfn t j := by
                          dsimp [fCntTH]; refine Finset.sum_congr rfl fun t _ => liftGrp_grpKIdx hG Tfn hj
                        have hEqTHw : fWTH (grpKIdx G j) = ∑ t ∈ Finset.range cTH, t * Tfn t j := by
                          dsimp [fWTH]; refine Finset.sum_congr rfl fun t _ => congrArg (t * ·) (liftGrp_grpKIdx hG Tfn hj)
                        have hctr_eq : ctrVal c (mm.first + ki - clsFirst c) = fCtr (grpKIdx G j) := by
                          rw [hcF, show mm.first + ki - mm.first = ki by omega]
                          unfold ctrVal ctrOf; rw [hcGr, hcSh, hln]; dsimp only [fCtr]
                          rw [liftGrp_grpKIdx hG (fun _ j0 => fy0 j0) hj, liftGrp_grpKIdx hG (fun _ j0 => fy1 j0 - fy0 j0) hj]
                          dsimp only [fy0, fy1, sR, rR]
                          rw [allBits_eq, show (1 <<< mm.sh) = 2 ^ mm.sh by rw [Nat.shiftLeft_eq, Nat.one_mul], Nat.shiftLeft_eq]
                        have hN_eq : clsStep c * (mm.first + ki) = N := by rw [hcSt, Nat.mul_comm]
                        have hU_nat : ctrVal c (mm.first + ki - clsFirst c) * (6 * R * phi) + (2 * phi) * fTNH (grpKIdx G j) +
                            ((clsBand c + smallCap) * (6 * R * phi) + 6 * R * clsStep c) ≤
                            (3 * phi) * fPNL (grpKIdx G j) + (6 * R * (clsStep c * (mm.first + ki)) + B') := by
                          rw [hctr_eq, hN_eq, hcBd, hcSt]
                          have h := hleU j hj; dsimp [fLhsU, fRhsU, cU_lhs, cU_rhs, S_main, D_val] at h
                          rw [show 6 * (R * phi) = 6 * R * phi by ring] at h; omega
                        have hL_nat : (3 * phi) * fPNH (grpKIdx G j) +
                            (6 * R * (clsStep c * (mm.first + ki)) + 6 * R * clsStep c + clsBand c * (6 * R * phi)) ≤
                            ctrVal c (mm.first + ki - clsFirst c) * (6 * R * phi) + (2 * phi) * fTNL (grpKIdx G j) + B' := by
                          rw [hctr_eq, hN_eq, hcBd, hcSt]
                          have h := hleL j hj; dsimp [fLhsL, fRhsL, cL_lhs, S_main, D_val] at h
                          rw [show 6 * (R * phi) = 6 * R * phi by ring] at h; omega
                        have hB_nat : B' * B' ≤ 16 * (clsStep c * (mm.first + ki) - clsStep c) * (6 * R * phi) * (6 * R * phi) := by
                          rw [hN_eq, hcSt]; dsimp [lim, D_val] at hB2_le
                          have : 16 * (N - mm.step) * (6 * (R * phi) * (6 * (R * phi))) =
                              16 * (N - mm.step) * (6 * R * phi) * (6 * R * phi) := by ring
                          omega
                        exact knotFit_lane_sound hc hR0 hcphi hphi0 (by rw [hcF]; omega)
                          (by rw [hcL]; dsimp [nKnots] at hkle; omega) (by rw [hN_eq]; exact hN_up)
                          hB_nat
                          (by rw [hcq, hN_eq, ← hga]; dsimp [fPNL]; rw [hEqPLw, hEqPLc]; exact hP_lane.1)
                          (by rw [hcq, hN_eq, ← hga]; dsimp [fPNH]; rw [hEqPHw, hEqPHc]; exact hP_lane.2)
                          (by rw [hcq, hN_eq, ← hga]; dsimp [fTNL]; rw [hEqTLw, hEqTLc]; exact hT_lane.1)
                          (by rw [hcq, hN_eq, ← hga]; dsimp [fTNH]; rw [hEqTHw, hEqTHc]; exact hT_lane.2)
                          hU_nat hL_nat
                      | succ k' => simpa [show ki + 1 + k' = ki + (k' + 1) by omega] using hrest k' (by omega) c hc hcq
  have hOuter : ∀ remBlk ki pL pH tL tH sc B,
      BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pL → BufCursorWOK 32 M nBinsLo (liftGrp G Pfn) XP pH →
      BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tL → BufCursorWOK 32 M nBinsT (liftGrp G Tfn) XT tH →
      SplCacheQGrpOK mm.grp G (laneOfGrp G) sc →
      sweepDirectOuter sw remBlk ki pL pH tL tH sc B = true →
      ∀ k, ki ≤ k → k < min nKnots (ki + 256 * remBlk) →
        ∀ c < 924, clsQ c = G.q → KnotOK c (mm.first + k) := by
    intro remBlk; induction remBlk with
    | zero => intro ki _ _ _ _ _ _ _ _ _ _ _ _ k h1 h2; rw [Nat.mul_zero, Nat.add_zero] at h2; omega
    | succ remBlk ih =>
      intro ki pL pH tL tH sc B hpL hpH htL htH hsc hok k hk1 hk2 c hc hcq
      unfold sweepDirectOuter at hok; rw [hsw] at hok; dsimp only at hok
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      simp only [hNA, hNS, hNMin] at hok
      by_cases hdone : nKnots ≤ ki
      · omega
      · have hbf : Nat.ble nKnots ki = false := by
          cases h : Nat.ble nKnots ki with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hdone
        rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok; rw [← hsw] at hok
        set len := min 256 (nKnots - ki)
        cases hin : sweepDirectInner sw len ki pL pH tL tH sc B with
        | none => rw [hin] at hok; cases hok
        | some res =>
          rcases res with ⟨pL', pH', tL', tH', sc', B'⟩; rw [hin] at hok
          obtain ⟨hpL', hpH', htL', htH', hsc', hseg⟩ := hInner len ki pL pH tL tH sc B pL' pH' tL' tH' sc' B'
            (by dsimp [len]; omega) hpL hpH htL htH hsc hin
          by_cases hlt : k < ki + len
          · simpa [show ki + (k - ki) = k by omega] using hseg (k - ki) (by omega) c hc hcq
          · exact ih (ki + len) pL' pH' tL' tH' sc' B' hpL' hpH' htL' htH' hsc' hok k (by omega)
              (by dsimp [len] at hlt ⊢; omega) c hc hcq
  intro M' XP' XT' p0 t0 nBlks hok c hc hcq i hiF hiL
  obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := hcls_meta c hc hcq
  rw [hcF] at hiF; rw [hcL] at hiL
  have hcov : nKnots ≤ 256 * nBlks := by
    dsimp [nBlks, nKnots]; rw [Nat.shiftRight_eq_div_pow, show (2 ^ 8 : ℕ) = 256 by decide]
    have := nat_lt_succ_div_mul (mm.last - mm.first) 256 (by decide); omega
  have hres := hOuter nBlks 0 p0 p0 t0 t0 ⟨999999, 0, 0⟩ B0
    bufCursorWOK_init bufCursorWOK_init bufCursorWOK_init bufCursorWOK_init (Or.inl rfl) hok
    (i - mm.first) (Nat.zero_le _) (by rw [Nat.zero_add, Nat.min_eq_left hcov]; dsimp [nKnots]; omega) c hc hcq
  simpa [show mm.first + (i - mm.first) = i by omega] using hres

/-! ### Part 6C: `buildHloRcm32`, `accumChunkP`, `sweepDirectFinal`, `checkModRcmDirectMulti` -/

private theorem binRoughCountRange_hlo_eq {rl b0 nLo t j : ℕ} {G : GrpDesc} (ht : t < nLo) :
    binRoughCountRange 0 splitSlot (2 ^ rl) b0 G t j =
      roughCountIn (Finset.range (splitMax + 1)) b0 G (logBin (2 ^ rl)) t j := by
  rw [binRoughCountRange_eq_roughCountIn ht]; unfold roughCountIn; apply congrArg Finset.card
  rw [Finset.filter_filter]
  have h1 := filter_ico_splitSlot_eq_range
    (fun u => cutoff < u.minFac ∧ logBin (2 ^ rl) u = b0 + t ∧ u % G.q = grpRes G j) (fun _ h => h.1)
  rw [← h1]; ext u; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hu, _, hr, hb, hm⟩ => ⟨hu, hr, hb, hm⟩, fun ⟨hu, hr, hb, hm⟩ => ⟨hu, ⟨by omega, by omega⟩, hr, hb, hm⟩⟩

theorem rcm_cnt_le255 {R bOff : ℕ} {G : GrpDesc} {U : Finset ℕ}
    (hR : 0 < R) (hq1 : 1 ≤ G.q)
    (hK : 33 * 179306496 ≤ 32 * R * cap255Of G.q)
    (hU : ∀ u ∈ U, ∃ s < 57 * blockLen, val6 0 s = u) (t j : ℕ) :
    roughCountIn U bOff G (logBin R) t j ≤ 255 := by
  unfold roughCountIn
  have hsub : (U.filter fun u => cutoff < u.minFac ∧ logBin R u = bOff + t ∧ u % G.q = grpRes G j) ⊆
      (U.filter fun u => logBin R u = bOff + t ∧ u % G.q = grpRes G j) :=
    fun u hu => by obtain ⟨h1, _, h2, h3⟩ := Finset.mem_filter.mp hu; exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
  have hU_pos : ∀ u ∈ U, 1 ≤ u := fun u hu => by obtain ⟨s, _, rfl⟩ := hU u hu; unfold val6; omega
  exact (Finset.card_le_card hsub).trans (bin_card_bound_val6_255 hR hq1
    (fun u hu => by obtain ⟨s, _, rfl⟩ := hU u hu; exact val6_mod6 s) hU_pos
    (fun u hu => by obtain ⟨s, hs, rfl⟩ := hU u hu; unfold blockLen at hs; unfold val6; omega)
    (validBinFn64_logBin hU_pos).to32 hK (bOff + t) (grpRes G j))

noncomputable def buildHloRcm32 (mm : ModMeta) (rp : RcmPrimeParams) (rough57 : ℕ) : Option ℕ :=
  match mm.nTilesLo with
  | 0 => none
  | _ + 1 =>
    let sp := stepPair mm.rl; let p0 := powLHFast sp.1 sp.2 mm.b0
    let e0 := Nat.add (Nat.shiftRight p0.1 128) 1; let cL0 := mulLo128 p0.1 sp.1; let cH0 := mulHi128 p0.2 sp.2
    if Nat.blt p0.2 (Nat.shiftLeft e0 128) && Nat.ble cL0 cH0 then
      let ctx := mkRcmCtx mm.G mm.rl rp.dLane rp.kMain rp.remCnt rp.nRep mm.d_M 0 splitSlot mm.dlog
      match buildRcmRange ctx rough57 mm.nTilesLo 12 e0 cL0 cH0 with
      | none => none
      | some (Hlo16, _, _, _) => some (expand16to32Range (mkExp16to32Ctx (grpM mm.G) mm.d_M) mm.nTilesLo 12 Hlo16)
    else none

theorem buildHloRcm32_sound {mm : ModMeta} {rp : RcmPrimeParams} {rough57 Hlo32 : ℕ}
    (hm : modMetaOK mm = true) (hb0_pos : 1 ≤ mm.b0)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ mm.rl * cap255Of mm.G.q)
    (hd6 : 6 ≤ rp.dLane) (hd7 : rp.dLane ≤ 7) (hkMain : 0 < rp.kMain)
    (hrem : rp.dLane * rp.kMain + rp.remCnt = 2 * mm.G.q)
    (hrep : (2 ^ rp.dLane - 2) * (2 * mm.G.q) + 2 * mm.G.q ≤ 2 * mm.G.q * 2 ^ rp.nRep)
    (h8w : 8 * grpM mm.G ≤ rp.dLane * (2 * mm.G.q))
    (hwBin_le : rp.dLane * (2 * mm.G.q) ≤ 32 * grpM mm.G)
    (hstepH : (mkTile320 (stepPair mm.rl).1 (stepPair mm.rl).2).2.2.2 < 2 ^ 130)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hok : buildHloRcm32 mm rp rough57 = some Hlo32) :
    Hlo32 = packW (64 * grpM mm.G) (512 * mm.nTilesLo) (fun t =>
      packW 32 (grpM mm.G) (liftGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl))) t)) ∧
    (∀ t < 512 * mm.nTilesLo, ∀ j < mm.G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl)) t j ≤ 1) := by
  obtain ⟨hq3, _, _, hrl18, hdM, hnTilesLo, _, _, _, h1, _, _,
    _, _, _, _, _, _, _, _, _, _, _, h3b25, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  have hle1 : ∀ t < 512 * mm.nTilesLo, ∀ j < mm.G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl)) t j ≤ 1 := fun t _ j _ => by
    unfold roughCountIn; set S_u := (Finset.range splitSlot).image (val6 0)
    have hsub : ((Finset.range (splitMax + 1)).filter fun u =>
        cutoff < u.minFac ∧ logBin (2 ^ mm.rl) u = mm.b0 + t ∧ u % mm.G.q = grpRes mm.G j) ⊆
        S_u.filter fun u => logBin (2 ^ mm.rl) u = mm.b0 + t ∧ u % mm.G.q = grpRes mm.G j := by
      intro u hu; obtain ⟨hur, hr, hb, hm'⟩ := Finset.mem_filter.mp hu; obtain ⟨s, rfl⟩ := rough_is_val6 hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (splitSlot_lt_of_le_splitMax (Nat.lt_succ_iff.mp (Finset.mem_range.mp hur))), rfl⟩, hb, hm'⟩
    exact (Finset.card_le_card hsub).trans (bin_card_bound_of_valid (R := 2 ^ mm.rl) (q := mm.G.q) (M := splitMax) (K := 1) (S := S_u)
      (by positivity) (by omega)
      (fun u hu => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact val6_odd s)
      (fun u hu => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; unfold val6; omega)
      (fun u hu => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu; have := Finset.mem_range.mp hs
                      exact le_trans (by unfold val6; omega : val6 0 s ≤ val6 0 (splitSlot - 1)) splitSlot_spec.1)
      (validBinFn64_logBin (fun u hu => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; unfold val6; omega)).to32
      (by simpa [Nat.mul_one] using h1) (mm.b0 + t) (grpRes mm.G j))
  unfold buildHloRcm32 at hok
  have hnt_ne : mm.nTilesLo ≠ 0 := fun h0 => by rw [h0] at hok; cases hok
  obtain ⟨nT', hnT'⟩ := Nat.exists_eq_succ_of_ne_zero hnt_ne
  rw [hnT'] at hok; dsimp only at hok; rw [← hnT'] at hok
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [hNA, hNR, hSL] at hok
  split at hok; swap; · cases hok
  rename_i hcond; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
  have hinit := rcm_init_bounds hrl18 (by omega) (by omega : mm.b0 < 2 ^ 32) hcond.1
  set ctx := mkRcmCtx mm.G mm.rl rp.dLane rp.kMain rp.remCnt rp.nRep mm.d_M 0 splitSlot mm.dlog
  cases hbr : buildRcmRange ctx rough57 mm.nTilesLo 12
      ((powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 mm.b0).1 >>> 128 + 1)
      (mulLo128 (powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 mm.b0).1 (stepPair mm.rl).1)
      (mulHi128 (powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 mm.b0).2 (stepPair mm.rl).2) with
  | none => rw [hbr] at hok; cases hok
  | some res =>
    rcases res with ⟨Hlo16, eEnd, cL', cH'⟩; rw [hbr] at hok; injection hok with hHlo_eq
    have hrcm := buildRcmRange_sound (sMin := 0) (sCap := splitSlot)
      hrl18 hK255 hd6 hd7 hkMain hrem hrep hdM h8w hwBin_le (Nat.zero_le _) (by unfold splitSlot blockLen; decide)
      hstepH hvd hrough 12 mm.nTilesLo mm.b0 _ _ _ Hlo16 eEnd cL' cH'
      hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2 hcond.2 hbr
    have hHlo16 : Hlo16 = packW (32 * grpM mm.G) (512 * mm.nTilesLo) (fun t =>
        packW 16 (grpM mm.G) (liftGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl))) t)) := by
      rw [hrcm.1]; unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      unfold liftGrp; split_ifs; exact binRoughCountRange_hlo_eq (Finset.mem_range.mp ht); rfl
    refine ⟨?_, hle1⟩
    rw [← hHlo_eq, hHlo16]
    exact expand16to32Range_eq (grpM_pos hG) hdM 12 mm.nTilesLo _ hnTilesLo (fun t ht k _ => by
      unfold liftGrp; split_ifs with hcan; have := hle1 t ht _ (grpKIdx_grpJOfK hG hcan).2; omega; decide)

noncomputable def accumChunkP (mm : ModMeta) (fmLo : FoldGrpMasks) (Hlo32 maskLoP P_acc Hc16 bC nTilesC : ℕ) : ℕ :=
  let M := grpM mm.G
  let S := Nat.mul 64 M
  let nBinsLo := Nat.shiftLeft 1 mm.D_lo
  let maskAll := allBitsRaw (Nat.mul nBinsLo S)
  forceNat (expand16to32Range (mkExp16to32Ctx M mm.d_M) nTilesC 12 Hc16) fun Hc32 =>
  forceNat (Nat.land (Nat.mul Hlo32 Hc32) maskAll) fun Pc_trunc =>
  forceNat (Nat.add (Nat.land Pc_trunc maskLoP) (Nat.land (Nat.shiftRight Pc_trunc (Nat.mul 32 M)) maskLoP)) fun Pc_raw =>
  forceNat (foldGrp fmLo Pc_raw) fun Pc =>
  let sh := Nat.sub bC mm.b0
  Nat.land (Nat.add P_acc (Nat.shiftLeft (Nat.mul 2 Pc) (Nat.mul sh S))) maskAll

theorem accumChunkP_eq {mm : ModMeta} {Hlo32 P_acc Hc16 bC nTilesC : ℕ}
    {fLo fAcc fC : ℕ → ℕ → ℕ}
    (hG : GrpOK mm.G) (hdM : grpM mm.G ≤ 2 ^ mm.d_M) (hnTilesC : nTilesC ≤ 2 ^ 12)
    (hHlo : Hlo32 = packW (64 * grpM mm.G) (512 * mm.nTilesLo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G fLo t)))
    (hPacc : P_acc = packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G fAcc t)))
    (hHc : Hc16 = packW (32 * grpM mm.G) (512 * nTilesC) (fun t => packW 16 (grpM mm.G) (liftGrp mm.G fC t)))
    (hfC255 : ∀ t < 512 * nTilesC, ∀ j < mm.G.phi, fC t j ≤ 255)
    (hfPc_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, conv2DGrp mm.G fLo fC (512 * mm.nTilesLo) (512 * nTilesC) t j < 2 ^ 31)
    (hfOut_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi,
      fAcc t j + (if bC - mm.b0 ≤ t then 2 * conv2DGrp mm.G fLo fC (512 * mm.nTilesLo) (512 * nTilesC) (t - (bC - mm.b0)) j else 0) < 2 ^ 32) :
    accumChunkP mm (mkFoldGrpMasks mm.G mm.D_lo) Hlo32 (repK mm.D_lo (allBitsRaw (32 * grpM mm.G)) (64 * grpM mm.G)) P_acc Hc16 bC nTilesC =
      packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G (fun t j =>
        fAcc t j + if bC - mm.b0 ≤ t then 2 * conv2DGrp mm.G fLo fC (512 * mm.nTilesLo) (512 * nTilesC) (t - (bC - mm.b0)) j else 0) t)) := by
  set M := grpM mm.G; set fPc := conv2DGrp mm.G fLo fC (512 * mm.nTilesLo) (512 * nTilesC); set sh := bC - mm.b0
  unfold accumChunkP; dsimp only
  have hsh1 : Nat.shiftLeft 1 mm.D_lo = 2 ^ mm.D_lo := by change 1 <<< mm.D_lo = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hHc32 : expand16to32Range (mkExp16to32Ctx M mm.d_M) nTilesC 12 Hc16 =
      packW (64 * M) (512 * nTilesC) (fun t => packW 32 M (liftGrp mm.G fC t)) := by
    rw [hHc]; exact expand16to32Range_eq (grpM_pos hG) hdM 12 nTilesC _ hnTilesC (fun t ht k _ => by
      unfold liftGrp; split_ifs with hcan; have := hfC255 t ht _ (grpKIdx_grpJOfK hG hcan).2; omega; decide)
  rw [hsh1, forceNat_congr_eq hHc32]
  set Pc_pk := packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp mm.G fPc t))
  have hPc_eq : foldGrp (mkFoldGrpMasks mm.G mm.D_lo)
      (((Hlo32 * packW (64 * M) (512 * nTilesC) (fun t => packW 32 M (liftGrp mm.G fC t)) &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))) &&&
        repK mm.D_lo (allBitsRaw (32 * M)) (64 * M)) +
      (((Hlo32 * packW (64 * M) (512 * nTilesC) (fun t => packW 32 M (liftGrp mm.G fC t)) &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))) >>> (32 * M)) &&&
        repK mm.D_lo (allBitsRaw (32 * M)) (64 * M))) = Pc_pk := by
    rw [hHlo, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq]
    exact kronMulFoldGrp_eq (G := mm.G) (D := mm.D_lo) (nA := 512 * mm.nTilesLo) (nB := 512 * nTilesC)
      (f := fLo) (g := fC) hG (fun t ht j hj => lt_trans (hfPc_lt t ht j hj) (by decide))
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl; have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [hNA, hNS, hNM, hNR, hNL, hSL]
  change forceNat _ (fun Pc_trunc => forceNat _ (fun Pc_raw => forceNat _ (fun Pc => (P_acc + ((2 * Pc) <<< (sh * (64 * M)))) &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))))) = _
  rw [forceNat_eq, forceNat_eq, forceNat_congr_eq hPc_eq, hPacc, two_mul_packW]
  set fOut : ℕ → ℕ → ℕ := fun t j => fAcc t j + if sh ≤ t then 2 * fPc (t - sh) j else 0
  have hstep : ∀ t < 2 ^ mm.D_lo, packW 32 M (liftGrp mm.G fAcc t) + (if sh ≤ t then packW 32 M (fun k => 2 * liftGrp mm.G fPc (t - sh) k) else 0) =
      packW 32 M (liftGrp mm.G fOut t) := fun t _ => by
    split_ifs with hsh
    · rw [packW_add]; unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      dsimp [fOut]; unfold liftGrp; split_ifs <;> simp [hsh]
    · rw [Nat.add_zero]; unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      dsimp [fOut]; unfold liftGrp; split_ifs <;> simp [hsh]
  have hltS : ∀ t < 2 ^ mm.D_lo, packW 32 M (liftGrp mm.G fAcc t) + (if sh ≤ t then packW 32 M (fun k => 2 * liftGrp mm.G fPc (t - sh) k) else 0) < 2 ^ (64 * M) := fun t ht => by
    rw [hstep t ht]
    exact (packW_lt (w := 32) (L := M) (fun k _ => by
      unfold liftGrp; split_ifs with hcan; exact hfOut_lt t ht _ (grpKIdx_grpJOfK hG hcan).2; decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [packW_add_shift_trunc hltS]
  unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) (hstep t (Finset.mem_range.mp ht))

structure DirectChunk where
  bC : ℕ
  nC : ℕ
  binC : ℕ → ℕ
  U : Finset ℕ

noncomputable def directPall (mm : ModMeta) (binLo : ℕ → ℕ) (chunks : List DirectChunk) (t j : ℕ) : ℕ :=
  let fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo
  conv2DGrp mm.G fLo fLo (512 * mm.nTilesLo) (512 * mm.nTilesLo) t j +
  (chunks.map fun ch =>
    if ch.bC - mm.b0 ≤ t then
      2 * conv2DGrp mm.G fLo (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC (t - (ch.bC - mm.b0)) j
    else 0).sum

theorem directPall_cons (mm : ModMeta) (binLo : ℕ → ℕ) (ch : DirectChunk) (rest : List DirectChunk) (t j : ℕ) :
    directPall mm binLo (ch :: rest) t j =
      directPall mm binLo rest t j +
        if ch.bC - mm.b0 ≤ t then
          2 * conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo)
            (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC (t - (ch.bC - mm.b0)) j
        else 0 := by
  unfold directPall; simp only [List.map_cons, List.sum_cons]; omega

noncomputable def sweepDirectFinal (mm : ModMeta) (Hlo32 P_lo P_all : ℕ) : Bool :=
  let M := grpM mm.G
  let R := Nat.shiftLeft 1 mm.rl
  let S := Nat.mul 64 M
  let nBinsLo := Nat.shiftLeft 1 mm.D_lo
  let nBinsT := Nat.shiftLeft 1 mm.D_t3
  let mTop15 := repK mm.D_lo (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 15)) 32)
    (allBitsRaw (Nat.mul 32 M))) S
  if Nat.beq (Nat.land P_lo mTop15) 0 then
    forceNat (Nat.land (Nat.mul P_lo Hlo32) (allBitsRaw (Nat.mul nBinsT S))) fun T_trunc =>
    forceNat (repK mm.D_t3 (allBitsRaw (Nat.mul 32 M)) S) fun maskLoT =>
    forceNat (Nat.add (Nat.land T_trunc maskLoT) (Nat.land (Nat.shiftRight T_trunc (Nat.mul 32 M)) maskLoT)) fun T_raw =>
    forceNat (foldGrp (mkFoldGrpMasks mm.G mm.D_t3) T_raw) fun T_3 =>
    let nKnots := Nat.add (Nat.sub mm.last mm.first) 1
    let nBlks := Nat.add (Nat.shiftRight (Nat.sub mm.last mm.first) 8) 1
    let D_val := Nat.mul 6 (Nat.mul R mm.G.phi)
    let S_step := Nat.mul (Nat.mul 6 R) mm.step
    let ones64 := Nat.land (repK mm.d_M 1 64) (allBitsRaw S)
    let canonGuard63 := packW 64 M (fun k => if grpIsCanon mm.G k then Nat.shiftLeft 1 63 else 0)
    let sw : DirectSweepCtx :=
      ⟨mantissaPacked, mm.G, M, mm.rl, R, mm.b0, nBinsLo, nBinsT, mm.first, mm.step, nKnots,
       mm.band, mm.sh, allBitsRaw mm.sh, D_val, S_step, S,
       allBitsRaw S, allBitsRaw (Nat.mul 64 S), allBitsRaw (Nat.mul 4096 S),
       Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 38)) 64) (allBitsRaw S),
       Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 62)) 64) (allBitsRaw S),
       Nat.land (repK mm.d_M (Nat.shiftLeft 1 63) 64) (allBitsRaw S), canonGuard63, ones64,
       Nat.land (repK mm.d_M (allBitsRaw 32) 64) (allBitsRaw S),
       Nat.land (repK mm.d_M (allBitsRaw 54) 64) (allBitsRaw S),
       Nat.land (repK mm.d_M (allBitsRaw 60) 64) (allBitsRaw S),
       grpSpline mm.grp, grpLen mm.grp, mkLaneMapGrp mm.G (laneOfGrp mm.G),
       mkLaneSpread 32 0 S M mm.d_M⟩
    let p0 : BufCursorW := ⟨0, 0, 0, 0, 0, 0, 0, P_all⟩
    let t0 : BufCursorW := ⟨0, 0, 0, 0, 0, 0, 0, T_3⟩
    let lim0 := Nat.mul (Nat.mul 16 (Nat.sub (Nat.mul mm.first mm.step) mm.step)) (Nat.mul D_val D_val)
    let B0 := Nat.add (Nat.sqrt lim0) 1
    sweepDirectOuter sw nBlks 0 p0 p0 t0 t0 ⟨999999, 0, 0⟩ B0
  else false

set_option maxHeartbeats 1200000 in
theorem sweepDirectFinal_sound {mm : ModMeta} {binLo : ℕ → ℕ} {Hlo32 P_lo P_all : ℕ}
    {chunks : List DirectChunk}
    (hm : modMetaOK mm = true) (hb0_pos : 1 ≤ mm.b0)
    (h2nLo : 2 * (512 * mm.nTilesLo) ≤ 2 ^ mm.D_lo) (h3nLo : 3 * (512 * mm.nTilesLo) ≤ 2 ^ mm.D_t3)
    (hclip_all : (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) < 2 * mm.b0 + 2 ^ mm.D_lo)
    (hVLo : ValidBinFn64 (2 ^ mm.rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + 512 * mm.nTilesLo)
    (hHlo : Hlo32 = packW (64 * grpM mm.G) (512 * mm.nTilesLo) (fun t =>
      packW 32 (grpM mm.G) (liftGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) t)))
    (hHlo_le1 : ∀ t < 512 * mm.nTilesLo, ∀ j < mm.G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo t j ≤ 1)
    (hPlo : P_lo = packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t =>
      packW 32 (grpM mm.G) (liftGrp mm.G (conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo)
        (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (512 * mm.nTilesLo) (512 * mm.nTilesLo)) t)))
    (hPall : P_all = packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G (directPall mm binLo chunks) t)))
    (hfPall_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, directPall mm binLo chunks t j < 2 ^ 32)
    (hch_ok : ∀ ch ∈ chunks, mm.b0 ≤ ch.bC ∧ (∀ u ∈ ch.U, splitMax < u) ∧
      ValidBinFn (2 ^ mm.rl) (ch.U.filter fun u => cutoff < u.minFac) ch.binC ∧
      (∀ u ∈ ch.U, cutoff < u.minFac → ch.bC ≤ ch.binC u ∧ ch.binC u < ch.bC + ch.nC))
    (hdisj : (chunks.map DirectChunk.U).Pairwise Disjoint)
    (hcover : ∀ u, cutoff < u.minFac → splitMax < u → u ≤ pairMax → ∃ ch ∈ chunks, u ∈ ch.U)
    (hok : sweepDirectFinal mm Hlo32 P_lo P_all = true) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  obtain ⟨_, _, hrl12, hrl18, hdM, _, _, _, hLoDt3, _, _, _,
    _, _, _, hlast_up, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl; set nLo := 512 * mm.nTilesLo
  have hM0 : 0 < M := grpM_pos hG
  set fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo
  set fP_lo := conv2DGrp G fLo fLo nLo nLo
  have hsum_fLo : ∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range phi, fLo t j ≤ splitSlot :=
    sum_roughCountIn_hlo_le (b0 := mm.b0) (G := G) (nLo := nLo) (binLo := binLo) hvd
  have hfPlo_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, fP_lo t j < 2 ^ 32 := fun t _ j hj => by
    have h1' := conv2DGrp_le_mul_sum (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (B := 1) (t := t) (j := j) hG hj hHlo_le1
    exact lt_of_le_of_lt (le_trans h1' (by simpa [phi] using hsum_fLo)) (by unfold splitSlot; decide)
  unfold sweepDirectFinal at hok; dsimp only at hok
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
  simp only [hsh1, hNA, hNS, hNM, hNR, hNL] at hok
  split at hok; swap; · cases hok
  rename_i htop15; rw [Nat.beq_eq] at htop15
  have hPlt15M : ∀ t < 2 ^ mm.D_lo, ∀ k < M, liftGrp G fP_lo t k < 2 ^ 15 := by
    rw [hPlo, allBitsRaw_eq] at htop15
    exact packW32_topMask_zero hM0 hdM (by decide) (fun t ht k _ => by
      unfold liftGrp; split_ifs with hcan; exact hfPlo_lt t ht _ (grpKIdx_grpJOfK hG hcan).2; decide) htop15
  have hPlt15 : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, fP_lo t j < 2 ^ 15 := fun t ht j hj => by
    have := hPlt15M t ht (grpKIdx G j) (grpKIdx_lt hG hj); rwa [liftGrp_grpKIdx hG fP_lo hj] at this
  have hTlt32' : ∀ t < 2 ^ mm.D_t3, ∀ j < phi, conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo t j < 2 ^ 32 := fun t _ j hj => by
    have h1' := conv2DGrp_le_mul_sum (G := G) (f := fP_lo) (g := fLo) (nA := 2 ^ mm.D_lo) (nB := nLo) (B := 2 ^ 15) (t := t) (j := j) hG hj
      (fun t1 ht1 j1 hj1 => le_of_lt (hPlt15 t1 ht1 j1 hj1))
    have h2' : 2 ^ 15 * splitSlot < 2 ^ 32 := by unfold splitSlot; decide
    exact lt_of_le_of_lt (le_trans h1' (Nat.mul_le_mul_left _ hsum_fLo)) h2'
  have hfLo0 : ∀ t, nLo ≤ t → ∀ j < phi, fLo t j = 0 := fun t ht j _ => by
    dsimp [fLo]; unfold roughCountIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu; rintro ⟨hr, hb, _⟩; have := (hbLo u hu hr).2; omega
  set fT_ext := conv2DGrp G (conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)) fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)
  have hT_eq : ∀ t j, conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo t j = fT_ext t j := fun t j => by
    have hfP_ext : ∀ t1 j1, fP_lo t1 j1 = conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3) t1 j1 := fun t1 j1 =>
      conv2DGrp_extend hLoDt3 hLoDt3 hfLo0 hfLo0
    have hfP0 : ∀ t1, 2 * nLo ≤ t1 → ∀ j1 < phi, fP_lo t1 j1 = 0 := fun t1 ht1 j1 _ =>
      conv2DGrp_zero_of_ge (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (by omega)
    have hconv_eq : conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo t j = conv2DGrp G fP_lo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3) t j := by
      by_cases hle : 2 ^ mm.D_lo ≤ 2 ^ mm.D_t3
      · exact conv2DGrp_extend (f := fP_lo) (g := fLo) hle hLoDt3 (fun t1 ht1 j1 hj1 => hfP0 t1 (by omega) j1 hj1) hfLo0
      · exact (conv2DGrp_extend (f := fP_lo) (g := fLo) le_rfl hLoDt3 (fun t1 ht1 j1 hj1 => hfP0 t1 (by omega) j1 hj1) hfLo0).trans
          (conv2DGrp_extend (f := fP_lo) (g := fLo) (by omega : 2 ^ mm.D_t3 ≤ 2 ^ mm.D_lo) le_rfl
            (fun t1 ht1 j1 hj1 => hfP0 t1 (by omega) j1 hj1) (fun t2 ht2 j2 hj2 => hfLo0 t2 (by omega) j2 hj2)).symm
    rw [hconv_eq]; dsimp [fT_ext]; unfold conv2DGrp
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
      split_ifs <;> [exact congrArg (· * fLo t2 j2) (hfP_ext t1 j1); rfl]
    · rfl
  have hTlt32 : ∀ t < 2 ^ mm.D_t3, ∀ j < phi, fT_ext t j < 2 ^ 32 := fun t ht j hj => by rw [← hT_eq]; exact hTlt32' t ht j hj
  set T_3_pk := packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G fT_ext t))
  have hT3_eq : foldGrp (mkFoldGrpMasks G mm.D_t3)
      (((P_lo * Hlo32 &&& allBitsRaw (2 ^ mm.D_t3 * (64 * M))) &&& repK mm.D_t3 (allBitsRaw (32 * M)) (64 * M)) +
      (((P_lo * Hlo32 &&& allBitsRaw (2 ^ mm.D_t3 * (64 * M))) >>> (32 * M)) &&& repK mm.D_t3 (allBitsRaw (32 * M)) (64 * M))) = T_3_pk := by
    rw [hPlo, hHlo, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq]
    have hkr := kronMulFoldGrp_eq (G := G) (D := mm.D_t3) (nA := 2 ^ mm.D_lo) (nB := nLo) (f := fP_lo) (g := fLo) hG hTlt32'
    have heq_pk : packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G (conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo) t)) = T_3_pk := by
      unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      unfold liftGrp; split_ifs; exact hT_eq t _; rfl
    exact hkr.trans heq_pk
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_congr_eq hT3_eq, hPall] at hok
  have hrep' : ∀ v, v < 2 ^ 64 → (repK mm.d_M v 64 &&& allBitsRaw (64 * M)) = packW 64 M (fun _ => v) := fun v hv => by
    rw [allBitsRaw_eq]; exact repK_and_allBits64_eq hdM hv
  rw [show allBitsRaw 32 = 2 ^ 32 - 1 by rw [allBitsRaw_eq, allBits_eq],
      show allBitsRaw 54 = 2 ^ 54 - 1 by rw [allBitsRaw_eq, allBits_eq],
      show allBitsRaw 60 = 2 ^ 60 - 1 by rw [allBitsRaw_eq, allBits_eq]] at hok
  rw [hrep' 1 (by decide), hrep' (2 ^ 64 - 2 ^ 38) (by decide), hrep' (2 ^ 64 - 2 ^ 62) (by decide),
    hrep' (2 ^ 63) (by decide), hrep' (2 ^ 32 - 1) (by decide),
    hrep' (2 ^ 54 - 1) (by decide), hrep' (2 ^ 60 - 1) (by decide),
    allBitsRaw_eq, allBitsRaw_eq, allBitsRaw_eq, allBitsRaw_eq] at hok
  have hP_b : ∀ (N lN_lo lN_hi cPL cPH j : ℕ), 1 ≤ N → N ≤ mm.last * mm.step → j < phi →
      (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) → (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ) →
      (cPL = 0 ∨ 16 * (2 * mm.b0 + (cPL - 1)) + 33 ≤ lN_lo >>> (44 - mm.rl)) →
      cPH = (if lN_hi >>> (48 - mm.rl) < 2 * mm.b0 then 0 else min (lN_hi >>> (48 - mm.rl) - 2 * mm.b0 + 1) (2 ^ mm.D_lo)) →
      (((∑ t ∈ Finset.range cPL, t * directPall mm binLo chunks t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo chunks t j) : ℕ) : ℝ) ≤
        (R : ℝ) * (∑ p ∈ roughPairs G.q N (grpRes G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ∧
      (R : ℝ) * (∑ p ∈ roughPairs G.q N (grpRes G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        (((∑ t ∈ Finset.range cPH, t * directPall mm binLo chunks t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo chunks t j) +
          (((∑ t ∈ Finset.range cPH, directPall mm binLo chunks t j) + 15) >>> 4) : ℕ) : ℝ) := by
    intro N lN_lo lN_hi cPL cPH j hN1 hN_le hj hlg1 hlg2 hcPL hcPH
    have hN_up : N ≤ upper := le_trans hN_le (by rw [Nat.mul_comm]; exact hlast_up)
    have hflM := (fastLog_bounds (le_trans hN1 hN_le)).2
    have hdecomp := roughPairs_chunk_decomp (q := G.q) (N := N) (a := grpRes G j) hN_up (Us := chunks.map DirectChunk.U)
      (fun U hU u hu => by obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hU; exact (hch_ok ch hch).2.1 u hu)
      hdisj (fun u hru hsp hpm => by obtain ⟨ch, hch, hu⟩ := hcover u hru hsp hpm; exact ⟨ch.U, List.mem_map.mpr ⟨ch, hch, rfl⟩, hu⟩)
    have hind : ∀ (cs : List DirectChunk), (∀ ch ∈ cs, ch ∈ chunks) →
        (((∑ t ∈ Finset.range cPL, t * directPall mm binLo cs t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo cs t j) : ℕ) : ℝ) ≤
          (R : ℝ) * ((∑ p ∈ chunkPairs G.q N (grpRes G j) (Finset.range (splitMax + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
            2 * ((cs.map DirectChunk.U).map fun U => ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum) ∧
        (R : ℝ) * ((∑ p ∈ chunkPairs G.q N (grpRes G j) (Finset.range (splitMax + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
            2 * ((cs.map DirectChunk.U).map fun U => ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum) ≤
          (((∑ t ∈ Finset.range cPH, t * directPall mm binLo cs t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo cs t j) : ℕ) : ℝ) +
          ((∑ t ∈ Finset.range cPH, directPall mm binLo cs t j : ℕ) : ℝ) / 16 := by
      intro cs; induction cs with
      | nil =>
        intro _
        have hnil : ∀ t, directPall mm binLo [] t j = fP_lo t j := fun t => by unfold directPall; simp [fP_lo, fLo, nLo, G]
        simp_rw [hnil]; simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
        have hbd := chunkPairSum_real_bounds (U := Finset.range (splitMax + 1)) (binLo := binLo) (binC := binLo)
          (rl := mm.rl) (b0 := mm.b0) (bMin := mm.b0) (G := G) (j := j) (N := N)
          (lN_lo := lN_lo) (lN_hi := lN_hi) (cL := cPL) (cH := cPH) (nLo := nLo) (nC := nLo)
          hrl12 hrl18 hN1 hvd hj hVLo hVLo.to32 hbLo hbLo ⟨hlg1, hlg2⟩
          (by rwa [show mm.b0 + mm.b0 = 2 * mm.b0 by omega])
          (fun u hu v hv hru hrv huv => by
            have hu1 := rough_ge_563 hru; have hv1 := rough_ge_563 hrv
            have hleN := pair_valid_lt_lNhi hrl18 (Finset.mem_filter.mpr ⟨hu, hru⟩) (Finset.mem_filter.mpr ⟨hv, hrv⟩) (by omega) (by omega) huv hVLo hVLo.to32 hlg2
            have hleM := pair_valid_lt_lNhi hrl18 (Finset.mem_filter.mpr ⟨hu, hru⟩) (Finset.mem_filter.mpr ⟨hv, hrv⟩) (by omega) (by omega) (le_trans huv hN_le) hVLo hVLo.to32 hflM
            have hbu := (hbLo u hu hru).1; have hbv := (hbLo v hv hrv).1
            rw [hcPH]; split_ifs <;> omega)
        dsimp only at hbd; rw [show mm.b0 + mm.b0 = 2 * mm.b0 by omega] at hbd; exact hbd
      | cons ch rest ih =>
        intro hmem
        obtain ⟨ihL, ihH⟩ := ih (fun c hc => hmem c (List.mem_cons_of_mem _ hc))
        obtain ⟨hb0_ch, _, hVC, hbC⟩ := hch_ok ch (hmem ch List.mem_cons_self)
        set fPc := conv2DGrp G fLo (roughCountIn ch.U ch.bC G ch.binC) nLo ch.nC
        set sh := ch.bC - mm.b0
        have hbd := chunkPairSum_real_bounds (U := ch.U) (binLo := binLo) (binC := ch.binC)
          (rl := mm.rl) (b0 := mm.b0) (bMin := ch.bC) (G := G) (j := j) (N := N)
          (lN_lo := lN_lo) (lN_hi := lN_hi) (cL := cPL - sh) (cH := cPH - sh) (nLo := nLo) (nC := ch.nC)
          hrl12 hrl18 hN1 hvd hj hVLo hVC hbLo hbC ⟨hlg1, hlg2⟩
          (by by_cases hcs : cPL ≤ sh
              · left; omega
              · right; rcases hcPL with h0 | hle
                · omega
                · rwa [show mm.b0 + ch.bC + (cPL - sh - 1) = 2 * mm.b0 + (cPL - 1) by omega])
          (fun u hu v hv hru hrv huv => by
            have hu1 := rough_ge_563 hru; have hv1 := rough_ge_563 hrv
            have hleN := pair_valid_lt_lNhi hrl18 (Finset.mem_filter.mpr ⟨hu, hru⟩) (Finset.mem_filter.mpr ⟨hv, hrv⟩) (by omega) (by omega) huv hVLo hVC hlg2
            have hleM := pair_valid_lt_lNhi hrl18 (Finset.mem_filter.mpr ⟨hu, hru⟩) (Finset.mem_filter.mpr ⟨hv, hrv⟩) (by omega) (by omega) (le_trans huv hN_le) hVLo hVC hflM
            have hbu := (hbLo u hu hru).1; have hbv := (hbC v hv hrv).1
            rw [hcPH]; split_ifs <;> omega)
        dsimp only at hbd
        have hcnt_cons : ∀ c, (∑ t ∈ Finset.range c, directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range c, directPall mm binLo rest t j) + 2 * (∑ t ∈ Finset.range (c - sh), fPc t j) := fun c => by
          simp_rw [directPall_cons]; rw [Finset.sum_add_distrib]; exact congrArg (_ + ·) (sum_shift_split (c := c) (sh := sh) (f := fun t => fPc t j)).1
        have hwsum_cons : ∀ c, (∑ t ∈ Finset.range c, t * directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range c, t * directPall mm binLo rest t j) +
            2 * ((∑ t ∈ Finset.range (c - sh), t * fPc t j) + sh * (∑ t ∈ Finset.range (c - sh), fPc t j)) := fun c => by
          have hmul : ∀ t, t * directPall mm binLo (ch :: rest) t j =
              t * directPall mm binLo rest t j + t * (if sh ≤ t then 2 * fPc (t - sh) j else 0) :=
            fun t => by rw [directPall_cons, Nat.mul_add]
          simp_rw [hmul]; rw [Finset.sum_add_distrib]
          exact congrArg (_ + ·) (sum_shift_split (c := c) (sh := sh) (f := fun t => fPc t j)).2
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hbd1 : (((∑ t ∈ Finset.range (cPL - sh), t * fPc t j) + (mm.b0 + ch.bC) * (∑ t ∈ Finset.range (cPL - sh), fPc t j) : ℕ) : ℝ) ≤
            (R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := hbd.1
        have hbd2 : (R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤
            (((∑ t ∈ Finset.range (cPH - sh), t * fPc t j) + (mm.b0 + ch.bC + 2) * (∑ t ∈ Finset.range (cPH - sh), fPc t j) : ℕ) : ℝ) +
            ((∑ t ∈ Finset.range (cPH - sh), fPc t j : ℕ) : ℝ) / 16 := hbd.2
        constructor
        · have heqL : (∑ t ∈ Finset.range cPL, t * directPall mm binLo (ch :: rest) t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo (ch :: rest) t j) =
              ((∑ t ∈ Finset.range cPL, t * directPall mm binLo rest t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo rest t j)) +
              2 * ((∑ t ∈ Finset.range (cPL - sh), t * fPc t j) + (mm.b0 + ch.bC) * (∑ t ∈ Finset.range (cPL - sh), fPc t j)) := by
            rw [hwsum_cons cPL, hcnt_cons cPL, show mm.b0 + ch.bC = 2 * mm.b0 + sh by omega]; ring
          have hR2 : (R : ℝ) * (2 * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
              2 * ((R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) := by ring
          rw [heqL]; push_cast at ihL hbd1 ⊢; linarith [ihL, hbd1, hR2]
        · have heqH : (∑ t ∈ Finset.range cPH, t * directPall mm binLo (ch :: rest) t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo (ch :: rest) t j) =
              ((∑ t ∈ Finset.range cPH, t * directPall mm binLo rest t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo rest t j)) +
              2 * ((∑ t ∈ Finset.range (cPH - sh), t * fPc t j) + (mm.b0 + ch.bC + 2) * (∑ t ∈ Finset.range (cPH - sh), fPc t j)) := by
            rw [hwsum_cons cPH, hcnt_cons cPH, show mm.b0 + ch.bC + 2 = (2 * mm.b0 + 2) + sh by omega]; ring
          have hR2 : (R : ℝ) * (2 * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
              2 * ((R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) ch.U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) := by ring
          rw [heqH, hcnt_cons cPH]; push_cast at ihH hbd2 ⊢; linarith [ihH, hbd2, hR2]
    obtain ⟨hL, hH⟩ := hind chunks (fun _ h => h)
    rw [← hdecomp] at hL hH
    refine ⟨hL, ?_⟩
    set cntH := ∑ t ∈ Finset.range cPH, directPall mm binLo chunks t j
    have hceil : (cntH : ℝ) / 16 ≤ (((cntH + 15) >>> 4 : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, show (2 ^ 4 : ℕ) = 16 by decide]
      have hle : (cntH : ℝ) ≤ (((cntH + 15) / 16 : ℕ) : ℝ) * 16 := by exact_mod_cast (show cntH ≤ (cntH + 15) / 16 * 16 by omega)
      linarith
    have hcast : (((∑ t ∈ Finset.range cPH, t * directPall mm binLo chunks t j) + (2 * mm.b0 + 2) * cntH + ((cntH + 15) >>> 4) : ℕ) : ℝ) =
        (((∑ t ∈ Finset.range cPH, t * directPall mm binLo chunks t j) + (2 * mm.b0 + 2) * cntH : ℕ) : ℝ) +
        (((cntH + 15) >>> 4 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; linarith
  exact sweepDirectOuter_sound (mm := mm) (binLo := binLo) (Pfn := directPall mm binLo chunks) (Tfn := fT_ext)
    hm hb0_pos h3nLo hVLo hbLo hP_b rfl hfPall_lt hTlt32 rfl hok

noncomputable def accumRcmGo (mm : ModMeta) (rp : RcmPrimeParams) (fmLo : FoldGrpMasks) (rough57 Hlo32 maskLoP : ℕ) :
    List (ℕ × ℕ) → ℕ → Option ℕ
  | [], P_acc => some P_acc
  | (bStart, nTiles) :: rest, P_acc =>
    let sp := stepPair mm.rl; let p0 := powLHFast sp.1 sp.2 bStart
    let e0 := Nat.add (Nat.shiftRight p0.1 128) 1; let cL0 := mulLo128 p0.1 sp.1; let cH0 := mulHi128 p0.2 sp.2
    if Nat.ble mm.b0 bStart && Nat.blt bStart (Nat.shiftLeft 1 32) && Nat.blt 0 nTiles &&
       Nat.ble nTiles (Nat.shiftLeft 1 12) && Nat.blt p0.2 (Nat.shiftLeft e0 128) && Nat.ble cL0 cH0 then
      let ctx := mkRcmCtx mm.G mm.rl rp.dLane rp.kMain rp.remCnt rp.nRep mm.d_M splitSlot (Nat.mul 57 blockLen) mm.dlog
      match buildRcmRange ctx rough57 nTiles 12 e0 cL0 cH0 with
      | none => none
      | some (Hc16, _, _, _) =>
        forceNat (accumChunkP mm fmLo Hlo32 maskLoP P_acc Hc16 bStart nTiles) fun P_next =>
          accumRcmGo mm rp fmLo rough57 Hlo32 maskLoP rest P_next
    else none

def rcmPairContig : ℕ → List (ℕ × ℕ) → Bool
  | curB, [] => Nat.blt 0 curB
  | curB, (bStart, nTiles) :: rest => Nat.beq bStart curB && rcmPairContig (Nat.add bStart (Nat.mul 512 nTiles)) rest

def rcmPairEnd : ℕ → List (ℕ × ℕ) → ℕ
  | curB, [] => curB
  | _, (bStart, nTiles) :: rest => rcmPairEnd (Nat.add bStart (Nat.mul 512 nTiles)) rest

noncomputable def checkModRcmDirectMulti (mm : ModMeta) (rp : RcmPrimeParams) (rough57 : ℕ)
    (bFirst : ℕ) (chunks : List (ℕ × ℕ)) : Bool :=
  let M := grpM mm.G; let R := Nat.shiftLeft 1 mm.rl; let S := Nat.mul 64 M
  let nLo := Nat.mul 512 mm.nTilesLo; let nBinsLo := Nat.shiftLeft 1 mm.D_lo; let nBinsT := Nat.shiftLeft 1 mm.D_t3
  let sp := stepPair mm.rl; let tile := mkTile320 sp.1 sp.2
  if modMetaOK mm && Nat.ble 1 mm.b0 &&
     Nat.ble (Nat.mul 33 179306496) (Nat.mul (Nat.mul 32 R) (cap255Of mm.G.q)) &&
     Nat.ble 6 rp.dLane && Nat.ble rp.dLane 7 && Nat.blt 0 rp.kMain &&
     Nat.beq (Nat.add (Nat.mul rp.dLane rp.kMain) rp.remCnt) (Nat.mul 2 mm.G.q) &&
     Nat.ble (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft 1 rp.dLane) 2) (Nat.mul 2 mm.G.q)) (Nat.mul 2 mm.G.q))
       (Nat.mul (Nat.mul 2 mm.G.q) (Nat.shiftLeft 1 rp.nRep)) &&
     Nat.ble (Nat.mul 8 M) (Nat.mul rp.dLane (Nat.mul 2 mm.G.q)) &&
     Nat.ble (Nat.mul rp.dLane (Nat.mul 2 mm.G.q)) (Nat.mul 32 M) &&
     Nat.blt tile.2.2.2 (Nat.shiftLeft 1 130) &&
     Nat.ble bFirst (Nat.shiftRight (fastLog (Nat.add splitMax 1)).1 (Nat.sub 48 mm.rl)) &&
     rcmPairContig bFirst chunks &&
     Nat.blt (Nat.shiftRight (fastLog pairMax).2 (Nat.sub 48 mm.rl)) (rcmPairEnd bFirst chunks) &&
     Nat.ble chunks.length 64 &&
     Nat.ble (Nat.mul 2 nLo) nBinsLo && Nat.ble (Nat.mul 3 nLo) nBinsT &&
     Nat.blt (Nat.shiftRight (fastLog (Nat.mul mm.last mm.step)).2 (Nat.sub 48 mm.rl)) (Nat.add (Nat.mul 2 mm.b0) nBinsLo) then
    match buildHloRcm32 mm rp rough57 with
    | none => false
    | some Hlo32 =>
      let fmLo := mkFoldGrpMasks mm.G mm.D_lo
      forceNat (Nat.land (Nat.mul Hlo32 Hlo32) (allBitsRaw (Nat.mul nBinsLo S))) fun Plo_trunc =>
      forceNat (repK mm.D_lo (allBitsRaw (Nat.mul 32 M)) S) fun maskLoP =>
      forceNat (Nat.add (Nat.land Plo_trunc maskLoP) (Nat.land (Nat.shiftRight Plo_trunc (Nat.mul 32 M)) maskLoP)) fun P_lo_raw =>
      forceNat (foldGrp fmLo P_lo_raw) fun P_lo =>
      match accumRcmGo mm rp fmLo rough57 Hlo32 maskLoP chunks P_lo with
      | none => false
      | some P_all => sweepDirectFinal mm Hlo32 P_lo P_all
  else false

theorem rcmPairContig_props {R : ℕ} : ∀ (curB : ℕ) (cs : List (ℕ × ℕ)),
    rcmPairContig curB cs = true →
    (cs.map (fun p => rcmU2 R p.1 p.2)).Pairwise Disjoint ∧ (∀ p ∈ cs, curB ≤ p.1) ∧
    (∀ u ∈ (Finset.Ico splitSlot (57 * blockLen)).image (val6 0),
      curB ≤ logBin R u → logBin R u < rcmPairEnd curB cs → ∃ p ∈ cs, u ∈ rcmU2 R p.1 p.2) := by
  intro curB cs; induction cs generalizing curB with
  | nil => intro _; exact ⟨List.Pairwise.nil, (fun _ h => by cases h), (fun _ _ h1 h2 => absurd h2 (not_lt.mpr h1))⟩
  | cons p rest ih =>
    rcases p with ⟨bStart, nTiles⟩
    intro h; unfold rcmPairContig at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hdisj, hge, hcov⟩ := ih (bStart + 512 * nTiles) h.2
    refine ⟨List.pairwise_cons.mpr ⟨?_, hdisj⟩, ?_, ?_⟩
    · intro U hU; obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hU; have hge' := hge p' hp'
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have := (Finset.mem_filter.mp hu1).2.2; have := (Finset.mem_filter.mp hu2).2.1; omega
    · intro p' hp'; rcases List.mem_cons.mp hp' with rfl | hm <;> [omega; (have := hge p' hm; omega)]
    · intro u hu h1 h2
      by_cases hlt : logBin R u < bStart + 512 * nTiles
      · exact ⟨(bStart, nTiles), List.mem_cons_self, Finset.mem_filter.mpr ⟨hu, by omega, hlt⟩⟩
      · obtain ⟨p', hp', hu'⟩ := hcov u hu (by omega) h2; exact ⟨p', List.mem_cons_of_mem _ hp', hu'⟩

theorem accumRcmGo_sound {mm : ModMeta} {rp : RcmPrimeParams} {rough57 Hlo32 : ℕ}
    (hm : modMetaOK mm = true) (hb0_pos : 1 ≤ mm.b0)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ mm.rl * cap255Of mm.G.q)
    (hd6 : 6 ≤ rp.dLane) (hd7 : rp.dLane ≤ 7) (hkMain : 0 < rp.kMain)
    (hrem : rp.dLane * rp.kMain + rp.remCnt = 2 * mm.G.q)
    (hrep : (2 ^ rp.dLane - 2) * (2 * mm.G.q) + 2 * mm.G.q ≤ 2 * mm.G.q * 2 ^ rp.nRep)
    (h8w : 8 * grpM mm.G ≤ rp.dLane * (2 * mm.G.q))
    (hwBin_le : rp.dLane * (2 * mm.G.q) ≤ 32 * grpM mm.G)
    (hstepH : (mkTile320 (stepPair mm.rl).1 (stepPair mm.rl).2).2.2.2 < 2 ^ 130)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hHlo : Hlo32 = packW (64 * grpM mm.G) (512 * mm.nTilesLo) (fun t =>
      packW 32 (grpM mm.G) (liftGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl))) t)))
    (hsum_fLo : ∑ t ∈ Finset.range (512 * mm.nTilesLo), ∑ j ∈ Finset.range mm.G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G (logBin (2 ^ mm.rl)) t j ≤ splitSlot) :
    ∀ (cs : List (ℕ × ℕ)) (acc : List DirectChunk) (P_acc P_out : ℕ),
      acc.length + cs.length ≤ 64 →
      P_acc = packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G (directPall mm (logBin (2 ^ mm.rl)) acc) t)) →
      (∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, directPall mm (logBin (2 ^ mm.rl)) acc t j ≤ splitSlot + acc.length * (2 * 255 * splitSlot)) →
      accumRcmGo mm rp (mkFoldGrpMasks mm.G mm.D_lo) rough57 Hlo32 (repK mm.D_lo (allBitsRaw (32 * grpM mm.G)) (64 * grpM mm.G)) cs P_acc = some P_out →
      let outChunks := cs.reverse.map (fun p => ⟨p.1, 512 * p.2, logBin (2 ^ mm.rl), rcmU2 (2 ^ mm.rl) p.1 p.2⟩) ++ acc
      P_out = packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G (directPall mm (logBin (2 ^ mm.rl)) outChunks) t)) ∧
      (∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, directPall mm (logBin (2 ^ mm.rl)) outChunks t j < 2 ^ 32) ∧
      (∀ p ∈ cs, mm.b0 ≤ p.1) := by
  obtain ⟨hq3, _, _, hrl18, hdM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl; set nLo := 512 * mm.nTilesLo
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  intro cs; induction cs with
  | nil =>
    intro acc P_acc P_out hlen hPacc hbd hok
    unfold accumRcmGo at hok; injection hok with hEq; subst hEq
    refine ⟨by simpa using hPacc, fun t ht j hj => ?_, fun _ h => by cases h⟩
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    have h1 := hbd t ht j hj; have h2 : splitSlot + 64 * (2 * 255 * splitSlot) < 2 ^ 32 := by unfold splitSlot; decide
    have h3 : acc.length * (2 * 255 * splitSlot) ≤ 64 * (2 * 255 * splitSlot) := Nat.mul_le_mul_right _ (by omega)
    omega
  | cons p rest ih =>
    rcases p with ⟨bStart, nTiles⟩
    intro acc P_acc P_out hlen hPacc hbd hok
    unfold accumRcmGo at hok; dsimp only at hok; simp only [hsh1, hNA, hNM, hNR, hSL] at hok
    split at hok; swap; · cases hok
    rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨hb0_le, hb32⟩, hn_pos⟩, hn_le⟩, hp0_lt⟩, hcLH⟩ := hc
    have hinit := rcm_init_bounds hrl18 (by omega) hb32 hp0_lt
    set ctx := mkRcmCtx G mm.rl rp.dLane rp.kMain rp.remCnt rp.nRep mm.d_M splitSlot (57 * blockLen) mm.dlog
    cases hbr : buildRcmRange ctx rough57 nTiles 12
        ((powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 bStart).1 >>> 128 + 1)
        (mulLo128 (powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 bStart).1 (stepPair mm.rl).1)
        (mulHi128 (powLHFast (stepPair mm.rl).1 (stepPair mm.rl).2 bStart).2 (stepPair mm.rl).2) with
    | none => rw [hbr] at hok; cases hok
    | some res =>
      rcases res with ⟨Hc16, eEnd, cL', cH'⟩; rw [hbr] at hok
      have hrcm := buildRcmRange_sound (sMin := splitSlot) (sCap := 57 * blockLen)
        hrl18 hK255 hd6 hd7 hkMain hrem hrep hdM h8w hwBin_le (by unfold splitSlot blockLen; decide) le_rfl
        hstepH hvd hrough 12 nTiles bStart _ _ _ Hc16 eEnd cL' cH'
        hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2 hcLH hbr
      set ch : DirectChunk := ⟨bStart, 512 * nTiles, logBin R, rcmU2 R bStart nTiles⟩
      set fC := roughCountIn ch.U bStart G (logBin R)
      have hHc_eq : Hc16 = packW (32 * M) (512 * nTiles) (fun t => packW 16 M (liftGrp G fC t)) := by
        rw [hrcm.1]; unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
        refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
        unfold liftGrp; split_ifs; exact binRoughCountRange_eq_roughCountIn (Finset.mem_range.mp ht); rfl
      have hfC255 : ∀ t < 512 * nTiles, ∀ j < phi, fC t j ≤ 255 := fun t _ j _ =>
        rcm_cnt_le255 (by positivity) (by omega) hK255
          (fun u hu => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1; exact ⟨s, (Finset.mem_Ico.mp hs).2, rfl⟩) t j
      have hfPc_bd : ∀ t, ∀ j < phi, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (logBin R)) fC nLo (512 * nTiles) t j ≤ 255 * splitSlot := fun t j hj => by
        rw [conv2DGrp_comm]
        exact le_trans (conv2DGrp_le_mul_sum (G := G) (B := 255) (t := t) (j := j) hG hj hfC255) (Nat.mul_le_mul_left _ hsum_fLo)
      have hbd_next : ∀ t < 2 ^ mm.D_lo, ∀ j < phi,
          directPall mm (logBin R) (ch :: acc) t j ≤ splitSlot + (ch :: acc).length * (2 * 255 * splitSlot) := fun t ht j hj => by
        rw [directPall_cons]; have h1 := hbd t ht j hj; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        split_ifs
        · have h1'' := hfPc_bd (t - (bStart - mm.b0)) j hj; dsimp only [ch, fC, nLo, G] at h1'' ⊢; omega
        · omega
      have hlt_next : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, directPall mm (logBin R) (ch :: acc) t j < 2 ^ 32 := fun t ht j hj => by
        have h1 := hbd_next t ht j hj; have h2 : splitSlot + 64 * (2 * 255 * splitSlot) < 2 ^ 32 := by unfold splitSlot; decide
        have h3 : (ch :: acc).length * (2 * 255 * splitSlot) ≤ 64 * (2 * 255 * splitSlot) := Nat.mul_le_mul_right _ (by simp at hlen ⊢; omega)
        omega
      have hPnext : accumChunkP mm (mkFoldGrpMasks G mm.D_lo) Hlo32 (repK mm.D_lo (allBitsRaw (32 * M)) (64 * M)) P_acc Hc16 bStart nTiles =
          packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G (directPall mm (logBin R) (ch :: acc)) t)) := by
        have hacc := accumChunkP_eq hG hdM hn_le hHlo hPacc hHc_eq hfC255
          (fun t _ j hj => lt_of_le_of_lt (hfPc_bd t j hj) (by unfold splitSlot; decide))
          (fun t ht j hj => by simpa [directPall_cons, ch] using hlt_next t ht j hj)
        rw [hacc]; unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
        refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
        unfold liftGrp; split_ifs; exact (directPall_cons mm (logBin R) ch acc t _).symm; rfl
      dsimp only at hok; rw [forceNat_congr_eq hPnext] at hok
      obtain ⟨h1, h2, h3⟩ := ih (ch :: acc) _ P_out (by simp at hlen ⊢; omega) rfl hbd_next hok
      have hrev : ((bStart, nTiles) :: rest).reverse.map (fun p => (⟨p.1, 512 * p.2, logBin R, rcmU2 R p.1 p.2⟩ : DirectChunk)) ++ acc =
          rest.reverse.map (fun p => (⟨p.1, 512 * p.2, logBin R, rcmU2 R p.1 p.2⟩ : DirectChunk)) ++ (ch :: acc) := by
        simp [ch]
      rw [hrev]
      exact ⟨h1, h2, fun p' hp' => by rcases List.mem_cons.mp hp' with rfl | hm' <;> [exact hb0_le; exact h3 p' hm']⟩

theorem checkModRcmDirectMulti_sound {mm : ModMeta} {rp : RcmPrimeParams} {rough57 bFirst : ℕ}
    {chunks : List (ℕ × ℕ)}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hok : checkModRcmDirectMulti mm rp rough57 bFirst chunks = true) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  unfold checkModRcmDirectMulti at hok; dsimp only at hok
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
  split at hok; swap; · cases hok
  rename_i hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, hsh1, hNA, hNS, hNM, hNR] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hb0_pos⟩, hK255⟩, hd6⟩, hd7⟩, hkMain⟩, hrem⟩, hrep⟩, h8w⟩, hwBin_le⟩, hstepH⟩,
    hbFirst_le⟩, hcontig⟩, hend_gt⟩, hclen⟩, h2nLo⟩, h3nLo⟩, hclip_all⟩ := hc
  obtain ⟨_, _, _, hrl18, hdM, _, _, _, _, _, hb0_le, hb0_hi, _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl; set nLo := 512 * mm.nTilesLo
  have hK255' : 33 * 179306496 ≤ 32 * 2 ^ mm.rl * cap255Of mm.G.q := hK255
  cases hHlo : buildHloRcm32 mm rp rough57 with
  | none => rw [hHlo] at hok; cases hok
  | some Hlo32 =>
    rw [hHlo] at hok; simp only [hsh1, hNA, hNS, hNM, hNR, hNL] at hok
    obtain ⟨hHlo_eq, hHlo_le1⟩ := buildHloRcm32_sound hm hb0_pos hK255' hd6 hd7 hkMain hrem hrep h8w hwBin_le hstepH hrough hHlo
    set fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (logBin R)
    have hsum_fLo : ∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range phi, fLo t j ≤ splitSlot :=
      sum_roughCountIn_hlo_le (b0 := mm.b0) (G := G) (nLo := nLo) (binLo := logBin R) hvd
    set fP_lo := conv2DGrp G fLo fLo nLo nLo
    have hfPlo_bd : ∀ t, ∀ j < phi, fP_lo t j ≤ splitSlot := fun t j hj =>
      le_trans (conv2DGrp_le_mul_sum (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (B := 1) (t := t) (j := j) hG hj hHlo_le1) (by simpa using hsum_fLo)
    set P_lo := packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G fP_lo t))
    have hPlo_eq : foldGrp (mkFoldGrpMasks G mm.D_lo)
        (((Hlo32 * Hlo32 &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))) &&& repK mm.D_lo (allBitsRaw (32 * M)) (64 * M)) +
        (((Hlo32 * Hlo32 &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))) >>> (32 * M)) &&& repK mm.D_lo (allBitsRaw (32 * M)) (64 * M))) = P_lo := by
      rw [hHlo_eq, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq]
      exact kronMulFoldGrp_eq (G := G) (D := mm.D_lo) (nA := nLo) (nB := nLo) (f := fLo) (g := fLo)
        hG (fun t _ j hj => lt_of_le_of_lt (hfPlo_bd t j hj) (by unfold splitSlot; decide))
    rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_congr_eq hPlo_eq] at hok
    cases hacc : accumRcmGo mm rp (mkFoldGrpMasks G mm.D_lo) rough57 Hlo32 (repK mm.D_lo (allBitsRaw (32 * M)) (64 * M)) chunks P_lo with
    | none => rw [hacc] at hok; cases hok
    | some P_all =>
      rw [hacc] at hok
      have hPlo_nil : P_lo = packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G (directPall mm (logBin R) []) t)) := by
        unfold directPall; simp only [List.map_nil, List.sum_nil, add_zero]; rfl
      obtain ⟨hPall_eq, hfPall_lt, hb0_cs⟩ := accumRcmGo_sound hm hb0_pos hK255'
        hd6 hd7 hkMain hrem hrep h8w hwBin_le hstepH hrough hHlo_eq hsum_fLo chunks [] P_lo P_all (by simpa using hclen)
        hPlo_nil (fun t _ j hj => by unfold directPall; simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.zero_mul]; exact hfPlo_bd t j hj) hacc
      set dcs := chunks.reverse.map (fun p => (⟨p.1, 512 * p.2, logBin R, rcmU2 R p.1 p.2⟩ : DirectChunk))
      simp only [List.append_nil] at hPall_eq hfPall_lt
      obtain ⟨hdisj, _, hcov⟩ := rcmPairContig_props (R := R) bFirst chunks hcontig
      have hdisj_rev : (dcs.map DirectChunk.U).Pairwise Disjoint := by
        have hmap : dcs.map DirectChunk.U = (chunks.map fun p => rcmU2 R p.1 p.2).reverse := by simp [dcs, List.map_reverse]
        rw [hmap, List.pairwise_reverse]; exact hdisj.imp (fun h => h.symm)
      exact sweepDirectFinal_sound (mm := mm) (binLo := logBin R) (Hlo32 := Hlo32) (P_lo := P_lo) (P_all := P_all) (chunks := dcs)
        hm hb0_pos h2nLo h3nLo hclip_all
        (validBinFn64_logBin (fun u hu => by have := rough_ge_563 (Finset.mem_filter.mp hu).2; omega))
        (fun u hu hr => logBin_hlo_bounds hrl18 hb0_le hb0_hi hu hr)
        hHlo_eq hHlo_le1 rfl hPall_eq hfPall_lt
        (fun ch hch => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hch; have hp' := List.mem_reverse.mp hp
          refine ⟨hb0_cs p hp', fun u hu => ?_, validBinFn64_logBin (fun u hu => ?_) |>.to32, fun u hu _ => (Finset.mem_filter.mp hu).2⟩
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
            exact lt_of_lt_of_le splitSlot_spec.2 (by unfold val6; have := (Finset.mem_Ico.mp hs).1; omega)
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1; unfold val6; omega)
        hdisj_rev
        (fun u hru hsp hpm => by
          obtain ⟨s, rfl⟩ := rough_is_val6 hru
          have hs1 := splitSlot_le_of_gt_splitMax hsp; have hs2 := slot_lt_57_of_le_pairMax hpm
          have hlb1 : bFirst ≤ logBin R (val6 0 s) := le_trans hbFirst_le (fastLog1_shr_le_logBin hrl18 (by unfold splitMax; decide) (by omega))
          have hlb2 : logBin R (val6 0 s) < rcmPairEnd bFirst chunks := lt_of_le_of_lt (logBin_le_fastLog2_shr hrl18 (by unfold val6; omega) hpm) hend_gt
          obtain ⟨p, hp, hu'⟩ := hcov (val6 0 s) (Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨hs1, hs2⟩, rfl⟩) hlb1 hlb2
          exact ⟨⟨p.1, 512 * p.2, logBin R, rcmU2 R p.1 p.2⟩, List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩, hu'⟩)
        hok

end TA31D
