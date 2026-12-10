import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine10

open scoped BigOperators

namespace TA31D

noncomputable def rcmFastOK (mm : ModMeta) (rp : RcmFastParams) : Bool :=
  let M := grpM mm.G
  let R := Nat.shiftLeft 1 mm.rl
  let P := Nat.mul 2 rp.qEff
  let sp := stepPair mm.rl
  let tile := mkTile320 sp.1 sp.2
  let wBin := Nat.max (Nat.mul rp.dLane P) (Nat.mul 8 M)
  modMetaOK mm && Nat.ble 1 mm.b0 &&
  Nat.ble 2 M && Nat.blt M 133 && grpKIdxLt128 mm.G &&
  Nat.ble (Nat.mul 33 179306496) (Nat.mul (Nat.mul 32 R) (cap255Of mm.G.q)) &&
  Nat.blt (Nat.add (Nat.div (Nat.mul 33 179306497) (Nat.mul 96 R)) 3)
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 rp.dLane) 2) P) &&
  Nat.ble 6 rp.dLane && Nat.ble rp.dLane 8 && Nat.blt 0 rp.kMain &&
  Nat.beq (Nat.add (Nat.mul rp.dLane rp.kMain) rp.remCnt) P &&
  Nat.ble (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft 1 rp.dLane) 2) P) P)
    (Nat.mul P (Nat.shiftLeft 1 rp.nRep)) &&
  Nat.ble wBin (Nat.mul 32 M) &&
  Nat.blt tile.2.2.2 (Nat.shiftLeft 1 130) &&
  validDlogEff mm.G rp.qEff rp.dlogP

theorem rcmFastOK_facts {mm : ModMeta} {rp : RcmFastParams} (h : rcmFastOK mm rp = true) :
    modMetaOK mm = true ∧ 1 ≤ mm.b0 ∧ 2 ≤ grpM mm.G ∧ grpM mm.G < 133 ∧ grpKIdxLt128 mm.G = true ∧
    33 * 179306496 ≤ 32 * 2 ^ mm.rl * cap255Of mm.G.q ∧
    33 * 179306497 / (96 * 2 ^ mm.rl) + 3 < (2 ^ rp.dLane - 2) * (2 * rp.qEff) ∧
    6 ≤ rp.dLane ∧ rp.dLane ≤ 8 ∧ 0 < rp.kMain ∧
    rp.dLane * rp.kMain + rp.remCnt = 2 * rp.qEff ∧
    (2 ^ rp.dLane - 2) * (2 * rp.qEff) + 2 * rp.qEff ≤ 2 * rp.qEff * 2 ^ rp.nRep ∧
    max (rp.dLane * (2 * rp.qEff)) (8 * grpM mm.G) ≤ 32 * grpM mm.G ∧
    (mkTile320 (stepPair mm.rl).1 (stepPair mm.rl).2).2.2.2 < 2 ^ 130 ∧
    validDlogEff mm.G rp.qEff rp.dlogP = true := by
  unfold rcmFastOK at h
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hND : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
  have hMX : ∀ a b, Nat.max a b = max a b := fun _ _ => rfl
  simp only [hsh1, hNA, hNS, hNM, hND, hMX, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

noncomputable def buildChunkHc16Fast (mm : ModMeta) (rp : RcmFastParams) (rough57 bStart nTiles : ℕ) : Option ℕ :=
  let sp := stepPair mm.rl
  let p0 := powLHFast sp.1 sp.2 bStart
  let e0 := Nat.add (Nat.shiftRight p0.1 128) 1
  let cL0 := mulLo128 p0.1 sp.1
  let cH0 := mulHi128 p0.2 sp.2
  let sCap := Nat.mul 57 blockLen
  let sLo := Nat.max splitSlot (minRaw (slotOfRaw e0) sCap)
  let pEnd := powLHFast sp.1 sp.2 (Nat.add bStart (Nat.mul 512 nTiles))
  let sHi := minRaw sCap (Nat.max splitSlot (minRaw (slotOfRaw (Nat.add (Nat.shiftRight pEnd.2 128) 2)) sCap))
  if Nat.ble mm.b0 bStart && Nat.blt bStart (Nat.shiftLeft 1 32) && Nat.blt 0 nTiles &&
     Nat.ble nTiles (Nat.shiftLeft 1 12) && Nat.blt p0.2 (Nat.shiftLeft e0 128) && Nat.ble cL0 cH0 &&
     Nat.ble sLo sHi then
    forceNat (Nat.land (Nat.shiftRight rough57 sLo) (allBitsRaw (Nat.sub sHi sLo))) fun rSlice =>
    forceRcmFastCtx (mkRcmFastCtx mm.G mm.rl mm.d_M splitSlot sCap rp) fun ctx =>
    match buildRangeFast ctx nTiles 12 bStart sLo sHi rSlice e0 cL0 cH0 with
    | none => none
    | some (Hc16, _, _, _) => some Hc16
  else none

theorem buildChunkHc16Fast_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 bStart nTiles Hc16 : ℕ}
    (hf : rcmFastOK mm rp = true)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hok : buildChunkHc16Fast mm rp rough57 bStart nTiles = some Hc16) :
    mm.b0 ≤ bStart ∧ 0 < nTiles ∧ nTiles ≤ 2 ^ 12 ∧
    Hc16 = packW (32 * grpM mm.G) (512 * nTiles) (fun t =>
      packW 16 (grpM mm.G) (liftGrp mm.G (roughCountIn (rcmU2 (2 ^ mm.rl) bStart nTiles) bStart mm.G (logBin (2 ^ mm.rl))) t)) ∧
    (∀ t < 512 * nTiles, ∀ j < mm.G.phi,
      roughCountIn (rcmU2 (2 ^ mm.rl) bStart nTiles) bStart mm.G (logBin (2 ^ mm.rl)) t j ≤ 255) := by
  obtain ⟨hm, hb0_pos, _, _, _, hK255, hSlots, hd6, hd8, hk0, hrem, hrep, hwBin_le, hstepH, hve⟩ := rcmFastOK_facts hf
  obtain ⟨hq3, _, hrl12, hrl18, hdM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  set G := mm.G; set M := grpM G; set R := 2 ^ mm.rl
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hSL : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  have hMX : ∀ a b, Nat.max a b = max a b := fun _ _ => rfl
  unfold buildChunkHc16Fast at hok; dsimp only at hok
  simp only [hsh1, hNA, hNS, hNM, hNR, hSL, hMX, forceNat_eq, forceRcmFastCtx_eq, slotOfRaw_eq, minRaw_eq] at hok
  split at hok; swap; · cases hok
  rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb0_le, hb32⟩, hn_pos⟩, hn_le⟩, hp0_lt⟩, hcLH⟩, hsLo_le⟩ := hc
  have hinit := rcm_init_bounds hrl18 (by omega) hb32 hp0_lt
  set sp := stepPair mm.rl; set p0 := powLHFast sp.1 sp.2 bStart
  set e0 := p0.1 >>> 128 + 1; set cL0 := mulLo128 p0.1 sp.1; set cH0 := mulHi128 p0.2 sp.2
  set sCap := 57 * blockLen
  set sLo := max splitSlot (min (slotOf e0) sCap)
  set pEnd := powLHFast sp.1 sp.2 (bStart + 512 * nTiles)
  set sHi := min sCap (max splitSlot (min (slotOf (pEnd.2 >>> 128 + 2)) sCap))
  have hsHi_le : sHi ≤ sCap := Nat.min_le_left _ _
  have hslice : ∀ i < sHi - sLo, (Nat.land (rough57 >>> sLo) (allBitsRaw (sHi - sLo))).testBit i = true ↔
      cutoff < (val6 0 (sLo + i)).minFac := fun i hi => by
    change ((rough57 >>> sLo) &&& allBitsRaw (sHi - sLo)).testBit i = true ↔ _
    rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
    exact hrough (sLo + i) (by omega)
  cases hbr : buildRangeFast (mkRcmFastCtx G mm.rl mm.d_M splitSlot sCap rp) nTiles 12 bStart sLo sHi
      (Nat.land (rough57 >>> sLo) (allBitsRaw (sHi - sLo))) e0 cL0 cH0 with
  | none => rw [hbr] at hok; cases hok
  | some res =>
    rcases res with ⟨out, eEnd, cL', cH'⟩; rw [hbr] at hok; injection hok with hEq; subst hEq
    have hbr_s := buildRangeFast_sound hrl12 hrl18 hK255 hSlots hd6 hd8 hk0 hrem hrep hdM hwBin_le
      (by unfold splitSlot blockLen; decide) le_rfl hstepH hvd hve 12 nTiles bStart sLo sHi _ e0 cL0 cH0 out eEnd cL' cH'
      hslice hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2 hcLH hbr
    refine ⟨hb0_le, hn_pos, hn_le, ?_, ?_⟩
    · rw [hbr_s.1]; unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      unfold liftGrp; split_ifs; exact binRoughCountRange_eq_roughCountIn (Finset.mem_range.mp ht); rfl
    · intro t _ j _
      exact rcm_cnt_le255 (by positivity) (by omega) hK255
        (fun u hu => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1; exact ⟨s, (Finset.mem_Ico.mp hs).2, rfl⟩) t j

/-! ### Part 8B: `ChunkSweepGrpCtx`, `sweepChunkGrpOuter_sound`, and `checkRcmChunkGrp_sound` -/

structure ChunkSweepGrpCtx where
  mTab : ℕ
  G : GrpDesc
  M : ℕ
  rl : ℕ
  R : ℕ
  bSum : ℕ
  nBinsP : ℕ
  first : ℕ
  step : ℕ
  nKnots : ℕ
  cs : ChunkSplData
  S : ℕ
  maskS : ℕ
  mask64S : ℕ
  mask4096S : ℕ
  mTop26_1 : ℕ
  mTop2_1 : ℕ
  guard63 : ℕ
  ones64 : ℕ
  m32_64 : ℕ
  m33_64 : ℕ
  m38_64 : ℕ
  m60_64 : ℕ
  sp32to64 : List (ℕ × ℕ × ℕ)

/-- Force `fastLogWith mTab p` into a single evaluated pair `(lo, hi)` (evaluating `mantissaFastWith` ONLY ONCE!). -/
noncomputable def forceFastLog (mTab p : ℕ) {α : Sort*} (f : ℕ → ℕ → α) : α :=
  forceNat p.log2 fun e =>
  let u := Nat.shiftLeft 1 e
  let pm := Nat.mul p 8192
  forceNat (Nat.shiftRight pm e) fun k =>
  let r := Nat.land pm (Nat.sub u 1)
  let z := Nat.div (Nat.shiftLeft r 48) (Nat.mul u k)
  forceNat (Nat.add (Nat.add (Nat.mul e 195103586505159) (mantissaFastWith mTab k)) z) fun m =>
    f (Nat.sub m logFudge) (Nat.add (Nat.add m (Nat.mul 17 e)) 18)

theorem forceFastLog_eq (mTab p : ℕ) {α : Sort*} (f : ℕ → ℕ → α) :
    forceFastLog mTab p f = f (fastLogWith mTab p).1 (fastLogWith mTab p).2 := by
  unfold forceFastLog fastLogWith; simp only [forceNat_eq]

noncomputable def sweepChunkGrpInner (sw : ChunkSweepGrpCtx) (cc : ChunkSplCache) :
    ℕ → ℕ → ℕ → BufCursorW → BufCursorW → Option (BufCursorW × BufCursorW)
  | 0, _, _, curL, curH => some (curL, curH)
  | rem + 1, ki, r, curL, curH =>
    let N := Nat.mul (Nat.add sw.first ki) sw.step
    forceFastLog sw.mTab N fun lg1 lg2 =>
    let K_hi := Nat.shiftRight lg2 (Nat.sub 48 sw.rl)
    let K16_lo := Nat.shiftRight lg1 (Nat.sub 44 sw.rl)
    let cL_raw := if Nat.blt K16_lo 33 then 0 else Nat.shiftRight (Nat.sub K16_lo 33) 4
    let cL := if Nat.blt cL_raw sw.bSum then 0 else Nat.min (Nat.add (Nat.sub cL_raw sw.bSum) 1) sw.nBinsP
    let cH := if Nat.blt K_hi sw.bSum then 0 else Nat.min (Nat.add (Nat.sub K_hi sw.bSum) 1) sw.nBinsP
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cL curL with
    | none => none
    | some curL' =>
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cH curH with
    | none => none
    | some curH' =>
    if Nat.beq (Nat.land curL'.cnt sw.m33_64) curL'.cnt &&
       Nat.beq (Nat.land curH'.cnt sw.m33_64) curH'.cnt then
      let pNL := Nat.add curL'.wsum (Nat.mul sw.bSum curL'.cnt)
      let cH_ceil := Nat.land (Nat.shiftRight (Nat.add curH'.cnt (Nat.mul 15 sw.ones64)) 4) sw.m60_64
      let pNH := Nat.add (Nat.add curH'.wsum (Nat.mul (Nat.add sw.bSum 2) curH'.cnt)) cH_ceil
      forceNat (Nat.shiftLeft (Nat.add cc.y0 (Nat.land (Nat.shiftRight (Nat.mul cc.dy r) sw.cs.shP) sw.m32_64)) sw.cs.shVal) fun splV =>
      if Nat.beq (Nat.land splV sw.m38_64) splV then
        forceNat (Nat.mul splV sw.R) fun splVR =>
        let rhsLo := Nat.add pNL (Nat.mul (Nat.mul cc.negLo sw.R) sw.ones64)
        let okLo := Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsLo) splVR) sw.guard63) sw.guard63
        let rhsHi := Nat.add splVR (Nat.mul (Nat.mul cc.posHi sw.R) sw.ones64)
        let okHi := Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsHi) pNH) sw.guard63) sw.guard63
        if okLo && okHi then
          sweepChunkGrpInner sw cc rem (Nat.add ki 1) (Nat.add r 1) curL' curH'
        else none
      else none
    else none

noncomputable def sweepChunkGrpOuter (sw : ChunkSweepGrpCtx) :
    ℕ → ℕ → BufCursorW → BufCursorW → ChunkSplCache → Bool
  | 0, _, _, _, _ => true
  | remSeg + 1, s, curL, curH, cc =>
    let segLen := Nat.shiftLeft 1 sw.cs.shP
    let k0 := Nat.mul s segLen
    if Nat.ble sw.nKnots k0 then true
    else
      let len := Nat.min segLen (Nat.sub sw.nKnots k0)
      if Nat.blt s sw.cs.s0 then
        let kLast := Nat.sub (Nat.add k0 len) 1
        let N := Nat.mul (Nat.add sw.first kLast) sw.step
        forceFastLog sw.mTab N fun _ lg2 =>
        let K_hi := Nat.shiftRight lg2 (Nat.sub 48 sw.rl)
        let cH := if Nat.blt K_hi sw.bSum then 0 else Nat.min (Nat.add (Nat.sub K_hi sw.bSum) 1) sw.nBinsP
        match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cH curH with
        | none => false
        | some curH' =>
          if Nat.beq curH'.cnt 0 then
            sweepChunkGrpOuter sw remSeg (Nat.add s 1) curL curH' cc
          else false
      else
        match refreshChunkSplGrp sw.G sw.cs (Nat.sub s sw.cs.s0) cc with
        | none => false
        | some cc' =>
          match sweepChunkGrpInner sw cc' len k0 0 curL curH with
          | none => false
          | some (curL', curH') =>
            sweepChunkGrpOuter sw remSeg (Nat.add s 1) curL' curH' cc'

private theorem chunkPairsM_eq_empty_of_sum_le_zero {M q N1 N2 a : ℕ} {U : Finset ℕ}
    (hN : N1 ≤ N2)
    (hle : ∑ p ∈ chunkPairsM M q N2 a U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 0) :
    chunkPairsM M q N1 a U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  have hmemL : p ∈ chunkPairsM M q N2 a U := chunkPairsM_mono_N hN hp
  obtain ⟨_, _, hr1, hr2, _, _⟩ := mem_chunkPairsM.mp hp
  have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2
  have h2R : (2 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast (show 2 ≤ p.1 * p.2 by nlinarith)
  have hlog_pos : (0 : ℝ) < Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := Real.log_pos (by linarith)
  have hsum_pos : (0 : ℝ) < ∑ q' ∈ chunkPairsM M q N2 a U, Real.log ((q'.1 : ℝ) * (q'.2 : ℝ)) :=
    lt_of_lt_of_le hlog_pos (Finset.single_le_sum (fun q' hq' => chunkPairsM_log_nonneg hq') hmemL)
  linarith

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem sweepChunkGrpOuter_sound_range {mm : ModMeta} {U : Finset ℕ} {binLo binC : ℕ → ℕ}
    {bMin nC DP sStart nSegs : ℕ} {cs : ChunkSplData} {Pfn : ℕ → ℕ → ℕ} {sw : ChunkSweepGrpCtx} {cur0 : BufCursorW}
    (hm : modMetaOK mm = true)
    (hDP : DP < 24) (hbSum25 : mm.b0 + bMin < 2 ^ 25) (hb0_pos : 1 ≤ mm.b0)
    (hcsP : cs.shP ≤ 10) (hcsV : cs.shVal ≤ 16) (hsP999 : (mm.last - mm.first) >>> cs.shP < 999999)
    (hsEnd : sStart + nSegs ≤ ((mm.last - mm.first) >>> cs.shP) + 1)
    (hVLo : ValidBinFn64 (2 ^ mm.rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + 512 * mm.nTilesLo)
    (hVC : ValidBinFn (2 ^ mm.rl) (U.filter fun u => cutoff < u.minFac) binC)
    (hbC : ∀ u ∈ U, cutoff < u.minFac → bMin ≤ binC u ∧ binC u < bMin + nC)
    (hPfn : Pfn = conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo)
      (roughCountIn U bMin mm.G binC) (512 * mm.nTilesLo) nC)
    (hPlt32 : ∀ t < 2 ^ DP, ∀ j < mm.G.phi, Pfn t j < 2 ^ 32)
    (hclip : 512 * mm.nTilesLo + nC ≤ 2 ^ DP ∨
      (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) < mm.b0 + bMin + 2 ^ DP)
    (hsw : sw = ⟨mantissaPacked, mm.G, grpM mm.G, mm.rl, 2 ^ mm.rl, mm.b0 + bMin, 2 ^ DP,
      mm.first, mm.step, mm.last - mm.first + 1, cs, 64 * grpM mm.G,
      allBits (64 * grpM mm.G), allBits (64 * (64 * grpM mm.G)), allBits (4096 * (64 * grpM mm.G)),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 38), packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 62),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 63), packW 64 (grpM mm.G) (fun _ => 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 32 - 1), packW 64 (grpM mm.G) (fun _ => 2 ^ 33 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 38 - 1), packW 64 (grpM mm.G) (fun _ => 2 ^ 60 - 1),
      mkLaneSpread 32 6 (64 * grpM mm.G) (grpM mm.G) mm.d_M⟩)
    (hcur0 : BufCursorW64OK (grpM mm.G) (2 ^ DP) (liftGrp mm.G Pfn)
      (packW (64 * grpM mm.G) (2 ^ DP) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G Pfn t))) cur0) :
    sweepChunkGrpOuter sw nSegs sStart cur0 cur0 ⟨999999, 0, 0, 0, 0⟩ = true →
    ∀ ki, sStart * 2 ^ cs.shP ≤ ki → ki < mm.last - mm.first + 1 → ki < (sStart + nSegs) * 2 ^ cs.shP →
      ∀ j < mm.G.phi,
        (chunkSplLo cs mm.G.phi ki j : ℝ) ≤ ∑ p ∈ chunkPairs mm.G.q ((mm.first + ki) * mm.step) (grpRes mm.G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
        ∑ p ∈ chunkPairs mm.G.q ((mm.first + ki) * mm.step) (grpRes mm.G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (chunkSplHi cs mm.G.phi ki j : ℝ) := by
  obtain ⟨_, _, hrl12, hrl18, hdM, _, _, _, _, _, _, _, hfirst0, hstep0, hfl, hlast_up, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl
  set bSum := mm.b0 + bMin; set nBinsP := 2 ^ DP; set nKnots := mm.last - mm.first + 1
  have hM0 : 0 < M := grpM_pos hG
  have hR0 : 0 < R := by positivity
  have hR_le : R ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hrl18
  have hnBins24 : nBinsP < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hDP
  have hLift32 : ∀ t < nBinsP, ∀ k < M, liftGrp G Pfn t k < 2 ^ 32 := fun t ht k _ => by
    unfold liftGrp; split_ifs with hc; exact hPlt32 t ht _ (grpKIdx_grpJOfK hG hc).2; decide
  set X := packW (64 * M) nBinsP (fun t => packW 32 M (liftGrp G Pfn t))
  have hclip_ki : ∀ ki < nKnots, ∀ u ∈ Finset.range (splitMax + 1), ∀ v ∈ U,
      cutoff < u.minFac → cutoff < v.minFac → u * v ≤ (mm.first + ki) * mm.step →
      let K_hi := (fastLog ((mm.first + ki) * mm.step)).2 >>> (48 - mm.rl)
      let cH := if K_hi < bSum then 0 else min (K_hi - bSum + 1) nBinsP
      binLo u + binC v < bSum + cH := by
    intro ki hki u hu v hv hru hrv huv
    have hN1 : 1 ≤ (mm.first + ki) * mm.step := Nat.mul_pos (by omega) hstep0
    have hN_le : (mm.first + ki) * mm.step ≤ mm.last * mm.step := Nat.mul_le_mul_right mm.step (by omega)
    have hlog := scaledLogSound (by omega : 0 < (mm.first + ki) * mm.step)
    rw [← fastLog_eq tableOK] at hlog
    have hu1 := rough_ge_563 hru; have hv1 := rough_ge_563 hrv
    have hV1 := (hVLo u (Finset.mem_filter.mpr ⟨hu, hru⟩)).1
    have hV2 := (hVC v (Finset.mem_filter.mpr ⟨hv, hrv⟩)).1
    refine eval_cH_bound hrl18 hN1 hlog hV1 hV2 (by omega) (by omega) huv ?_
    rcases hclip with hc1 | hc2
    · left; have h1 := (hbLo u hu hru).2; have h2 := (hbC v hv hrv).2; omega
    · left
      have hlogL := scaledLogSound (Nat.mul_pos (by omega) hstep0 : 0 < mm.last * mm.step)
      rw [← fastLog_eq tableOK] at hlogL
      have hlog_N : Real.log (((mm.first + ki) * mm.step : ℕ) : ℝ) ≤ Real.log ((mm.last * mm.step : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hN_le)
      have hlog_uv : Real.log ((u : ℝ) * (v : ℝ)) ≤ Real.log ((mm.last * mm.step : ℕ) : ℝ) :=
        le_trans (Real.log_le_log (by positivity) (by exact_mod_cast huv)) hlog_N
      have hsumR : ((binLo u + binC v : ℕ) : ℝ) ≤ (R : ℝ) * Real.log ((mm.last * mm.step : ℕ) : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity)] at hlog_uv
        have hmul := mul_le_mul_of_nonneg_left hlog_uv (by positivity : (0 : ℝ) ≤ R)
        rw [mul_add] at hmul; dsimp only [R] at hV1 hV2 hmul ⊢; push_cast at hV1 hV2 hmul ⊢; linarith
      have hls : (logScale : ℝ) = (R : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
        unfold logScale; dsimp [R]; push_cast; rw [← pow_add, show mm.rl + (48 - mm.rl) = 48 by omega]; norm_num
      have hdiv_gt : ((fastLog (mm.last * mm.step)).2 : ℝ) <
          ((((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul _ (2 ^ (48 - mm.rl)) (by positivity)
      rw [hls] at hlogL
      have hltR : ((binLo u + binC v : ℕ) : ℝ) < (((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1 := by
        have h2p : (0 : ℝ) < ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by positivity
        nlinarith
      have hltN : binLo u + binC v < (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) + 1 := by exact_mod_cast hltR
      omega
  have hInner : ∀ s (cc : ChunkSplCache), cs.s0 ≤ s → s - cs.s0 < 999999 → ChunkSplCacheGrpOK G cs cc → cc.a = s - cs.s0 →
      ∀ rem ki r curL curH curL' curH',
        ki = s * 2 ^ cs.shP + r → r + rem ≤ 2 ^ cs.shP → ki + rem ≤ nKnots →
        BufCursorW64OK M nBinsP (liftGrp G Pfn) X curL → BufCursorW64OK M nBinsP (liftGrp G Pfn) X curH →
        sweepChunkGrpInner sw cc rem ki r curL curH = some (curL', curH') →
        BufCursorW64OK M nBinsP (liftGrp G Pfn) X curL' ∧ BufCursorW64OK M nBinsP (liftGrp G Pfn) X curH' ∧
        ∀ k < rem, ∀ j < phi,
          (chunkSplLo cs phi (ki + k) j : ℝ) ≤ ∑ p ∈ chunkPairs G.q ((mm.first + (ki + k)) * mm.step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
          ∑ p ∈ chunkPairs G.q ((mm.first + (ki + k)) * mm.step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (chunkSplHi cs phi (ki + k) j : ℝ) := by
    intro s cc hs0 hs_lt hCC hcca rem
    have hCC' : cc.y0 = packW 64 M (liftGrp G (fun _ j => chunkY cs phi (s - cs.s0) j) 0) ∧
        cc.dy = packW 64 M (liftGrp G (fun _ j => chunkY cs phi (s - cs.s0 + 1) j - chunkY cs phi (s - cs.s0) j) 0) ∧
        cc.negLo = chunkNegLo cs (s - cs.s0) ∧ cc.posHi = chunkPosHi cs (s - cs.s0) ∧
        (∀ j < phi, chunkY cs phi (s - cs.s0) j ≤ chunkY cs phi (s - cs.s0 + 1) j) ∧
        (∀ j < phi, chunkY cs phi (s - cs.s0 + 1) j < 2 ^ 30) := by
      rcases hCC with h9 | hgood
      · exact absurd (hcca.symm.trans h9) (by omega)
      · rwa [hcca] at hgood
    induction rem with
    | zero =>
      intro ki r curL curH curL' curH' _ _ _ hL hH hok
      unfold sweepChunkGrpInner at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok; exact ⟨hL, hH, fun _ h => by omega⟩
    | succ rem ih =>
      intro ki r curL curH curL' curH' hki hrem hki_le hL hH hok
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      have hNShl : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
      unfold sweepChunkGrpInner at hok; rw [hsw] at hok; dsimp only at hok
      simp only [hNA, hNS, hNM, hNR, hNL, hNMin, hNShl, ite_natBlt, forceFastLog_eq, forceNat_eq] at hok
      set N := (mm.first + ki) * mm.step
      have hN1 : 1 ≤ N := Nat.mul_pos (by omega) hstep0
      have hlg_eq : fastLogWith mantissaPacked N = fastLog N := fastLogWith_eq N
      have hlog := scaledLogSound (by omega : 0 < N); rw [← fastLog_eq tableOK, ← hlg_eq] at hlog
      set lg := fastLogWith mantissaPacked N
      set K_hi := lg.2 >>> (48 - mm.rl); set K16_lo := lg.1 >>> (44 - mm.rl)
      set cL_raw := if K16_lo < 33 then 0 else (K16_lo - 33) >>> 4
      set cL := if cL_raw < bSum then 0 else min (cL_raw - bSum + 1) nBinsP
      set cH := if K_hi < bSum then 0 else min (K_hi - bSum + 1) nBinsP
      have hcL_le : cL ≤ nBinsP := by dsimp [cL]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      have hcH_le : cH ≤ nBinsP := by dsimp [cH]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
      cases hAL : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cL curL with
      | none => rw [hAL] at hok; cases hok
      | some cL1 =>
        rw [hAL] at hok; dsimp only at hok
        cases hAH : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
            (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
            (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cH curH with
        | none => rw [hAH] at hok; cases hok
        | some cH1 =>
          rw [hAH] at hok; dsimp only at hok
          obtain ⟨hpL, hOL⟩ := advanceCursorToW64_sound hM0 hdM hnBins24 hLift32 hcL_le hL hAL
          obtain ⟨hpH, hOH⟩ := advanceCursorToW64_sound hM0 hdM hnBins24 hLift32 hcH_le hH hAH
          cases hchkC : (Nat.beq (cL1.cnt &&& (packW 64 M fun _ => 2 ^ 33 - 1)) cL1.cnt &&
              Nat.beq (cH1.cnt &&& (packW 64 M fun _ => 2 ^ 33 - 1)) cH1.cnt) with
          | false => rw [hchkC] at hok; cases hok
          | true =>
            rw [hchkC] at hok; simp only [ite_true] at hok
            simp only [Bool.and_eq_true, Nat.beq_eq] at hchkC
            set fCntL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cL, liftGrp G Pfn t k
            set fWsumL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cL, t * liftGrp G Pfn t k
            set fCntH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cH, liftGrp G Pfn t k
            set fWsumH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cH, t * liftGrp G Pfn t k
            have hcL_eq : cL1.cnt = packW 64 M fCntL := by simpa [hpL] using hOL.2.1
            have hwL_eq : cL1.wsum = packW 64 M fWsumL := by simpa [hpL] using hOL.2.2.1
            have hcH_eq : cH1.cnt = packW 64 M fCntH := by simpa [hpH] using hOH.2.1
            have hwH_eq : cH1.wsum = packW 64 M fWsumH := by simpa [hpH] using hOH.2.2.1
            have hbcL : ∀ k < M, fCntL k < 2 ^ 33 := packW64_and_allBits_eq_self (by decide)
              (fun k hk => (by simpa [hpL] using hOL.2.2.2.1 k hk : fCntL k < 2 ^ 38).trans (by decide))
              (by rw [← hcL_eq]; exact hchkC.1)
            have hbcH : ∀ k < M, fCntH k < 2 ^ 33 := packW64_and_allBits_eq_self (by decide)
              (fun k hk => (by simpa [hpH] using hOH.2.2.2.1 k hk : fCntH k < 2 ^ 38).trans (by decide))
              (by rw [← hcH_eq]; exact hchkC.2)
            have hbwL : ∀ k < M, fWsumL k < 2 ^ 62 := fun k hk => by simpa [hpL] using hOL.2.2.2.2.1 k hk
            have hbwH : ∀ k < M, fWsumH k < 2 ^ 62 := fun k hk => by simpa [hpH] using hOH.2.2.2.2.1 k hk
            set fPNL : ℕ → ℕ := fun k => fWsumL k + bSum * fCntL k
            set fPNH : ℕ → ℕ := fun k => fWsumH k + (bSum + 2) * fCntH k + ((fCntH k + 15) >>> 4)
            set fSplV : ℕ → ℕ := liftGrp G (fun _ j => chunkSplVal cs phi ki j) 0
            have hpNL_eq : cL1.wsum + bSum * cL1.cnt = packW 64 M fPNL := by
              rw [hwL_eq, hcL_eq, Nat.mul_comm bSum, packW64_mul_const, packW_add]
              unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNL]; ring
            have hcH_ceil_eq : ((cH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1) =
                packW 64 M (fun k => (fCntH k + 15) >>> 4) := by
              rw [hcH_eq, packW64_const_mul_ones, packW_add]
              have hlt64 : ∀ k < M, fCntH k + 15 < 2 ^ (60 + 4) := fun k hk => by have := hbcH k hk; omega
              exact packW64_shiftRight_and_mask (by decide) hlt64
            have hpNH_eq : cH1.wsum + (bSum + 2) * cH1.cnt + (((cH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1) =
                packW 64 M fPNH := by
              rw [hwH_eq, hcH_ceil_eq, hcH_eq, Nat.mul_comm (bSum + 2), packW64_mul_const, packW_add, packW_add]
              unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNH]; ring
            have hr_lt : r < 2 ^ cs.shP := by omega
            have hki_s : ki >>> cs.shP = s := by
              rw [hki, Nat.shiftRight_eq_div_pow, Nat.mul_comm s, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
            have hki_r : ki &&& (2 ^ cs.shP - 1) = r := by
              rw [hki, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
            have hsplV_eq : (cc.y0 + (((cc.dy * r) >>> cs.shP) &&& packW 64 M (fun _ => 2 ^ 32 - 1))) <<< cs.shVal =
                packW 64 M fSplV := by
              have hdy_r : ((cc.dy * r) >>> cs.shP) &&& packW 64 M (fun _ => 2 ^ 32 - 1) =
                  packW 64 M (liftGrp G (fun _ j => ((chunkY cs phi (s - cs.s0 + 1) j - chunkY cs phi (s - cs.s0) j) * r) >>> cs.shP) 0) := by
                rw [hCC'.2.1, packW64_mul_const]
                have hlt32 : ∀ k < M, liftGrp G (fun _ j => chunkY cs phi (s - cs.s0 + 1) j - chunkY cs phi (s - cs.s0) j) 0 k * r < 2 ^ (32 + cs.shP) := fun k _ => by
                  unfold liftGrp; split_ifs with hc
                  · have h1 : chunkY cs phi (s - cs.s0 + 1) (grpJOfK G k) - chunkY cs phi (s - cs.s0) (grpJOfK G k) < 2 ^ 30 :=
                      lt_of_le_of_lt (Nat.sub_le _ _) (hCC'.2.2.2.2.2 _ (grpKIdx_grpJOfK hG hc).2)
                    calc (chunkY cs phi (s - cs.s0 + 1) (grpJOfK G k) - chunkY cs phi (s - cs.s0) (grpJOfK G k)) * r
                        < 2 ^ 30 * 2 ^ cs.shP := Nat.mul_lt_mul'' h1 hr_lt
                      _ = 2 ^ (30 + cs.shP) := (pow_add 2 30 cs.shP).symm
                      _ ≤ 2 ^ (32 + cs.shP) := Nat.pow_le_pow_right (by decide) (by omega)
                  · simp
                rw [packW64_shiftRight_and_mask (by omega) hlt32]
                unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
                unfold liftGrp; split_ifs with hc <;> simp [hc]
              rw [hCC'.1, hdy_r, packW_add, Nat.shiftLeft_eq, packW64_mul_const]
              unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
              dsimp [fSplV]; unfold liftGrp; split_ifs with hc
              · simp only [chunkSplVal, hc, ite_true, hki_s, hki_r, show ¬ (s < cs.s0) by omega, ite_false, Nat.shiftLeft_eq]
              · simp [hc]
            have hsplV_lt64 : ∀ k < M, fSplV k < 2 ^ 64 := fun k _ => by
              dsimp [fSplV]; unfold liftGrp; split_ifs with hc
              · simp only [chunkSplVal, hki_s, hki_r, show ¬ (s < cs.s0) by omega, ite_false, Nat.shiftLeft_eq]
                have hy0 : chunkY cs phi (s - cs.s0) (grpJOfK G k) < 2 ^ 30 :=
                  lt_of_le_of_lt (hCC'.2.2.2.2.1 _ (grpKIdx_grpJOfK hG hc).2) (hCC'.2.2.2.2.2 _ (grpKIdx_grpJOfK hG hc).2)
                have hdy : ((chunkY cs phi (s - cs.s0 + 1) (grpJOfK G k) - chunkY cs phi (s - cs.s0) (grpJOfK G k)) * r) >>> cs.shP < 2 ^ 30 := by
                  have h1 : (chunkY cs phi (s - cs.s0 + 1) (grpJOfK G k) - chunkY cs phi (s - cs.s0) (grpJOfK G k)) * r < 2 ^ 30 * 2 ^ cs.shP :=
                    Nat.mul_lt_mul'' (lt_of_le_of_lt (Nat.sub_le _ _) (hCC'.2.2.2.2.2 _ (grpKIdx_grpJOfK hG hc).2)) hr_lt
                  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm (2 ^ 30)] at h1)
                have hsh16 : 2 ^ cs.shVal ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hcsV
                have hsum : chunkY cs phi (s - cs.s0) (grpJOfK G k) + ((chunkY cs phi (s - cs.s0 + 1) (grpJOfK G k) - chunkY cs phi (s - cs.s0) (grpJOfK G k)) * r) >>> cs.shP < 2 ^ 31 := by omega
                exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hsum hsh16 (by positivity)) (by decide)
              · decide
            cases hchkS : Nat.beq (((cc.y0 + (((cc.dy * r) >>> cs.shP) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< cs.shVal) &&&
                packW 64 M fun _ => 2 ^ 38 - 1) ((cc.y0 + (((cc.dy * r) >>> cs.shP) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< cs.shVal) with
            | false => rw [hchkS] at hok; cases hok
            | true =>
              rw [hchkS] at hok; simp only [ite_true] at hok
              have hsplV38 : ∀ k < M, fSplV k < 2 ^ 38 :=
                packW64_and_allBits_eq_self (by decide) hsplV_lt64 (by rw [← hsplV_eq]; exact Nat.beq_eq.mp hchkS)
              have hneg20 : cc.negLo < 2 ^ 20 := by
                rw [hCC'.2.2.1]; unfold chunkNegLo; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
              have hpos20 : cc.posHi < 2 ^ 20 := by
                rw [hCC'.2.2.2.1]; unfold chunkPosHi; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
              have hsplVR_eq : ((cc.y0 + (((cc.dy * r) >>> cs.shP) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< cs.shVal) * R =
                  packW 64 M (fun k => fSplV k * R) := by rw [hsplV_eq, packW64_mul_const]
              have hrhsLo_eq : (cL1.wsum + bSum * cL1.cnt) + cc.negLo * R * packW 64 M (fun _ => 1) =
                  packW 64 M (fun k => fPNL k + cc.negLo * R) := by rw [hpNL_eq, packW64_const_mul_ones, packW_add]
              have hrhsHi_eq : ((cc.y0 + (((cc.dy * r) >>> cs.shP) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< cs.shVal) * R +
                  cc.posHi * R * packW 64 M (fun _ => 1) =
                  packW 64 M (fun k => fSplV k * R + cc.posHi * R) := by rw [hsplVR_eq, packW64_const_mul_ones, packW_add]
              have hsplVR63 : ∀ k < M, fSplV k * R < 2 ^ 63 := fun k hk => by
                have := hsplV38 k hk; calc fSplV k * R < 2 ^ 38 * 2 ^ 18 := Nat.mul_lt_mul_of_lt_of_le this hR_le (by positivity)
                  _ < 2 ^ 63 := by decide
              have hrhsLo63 : ∀ k < M, fPNL k + cc.negLo * R < 2 ^ 63 := fun k hk => by
                have h1 := hbwL k hk; have h2 := hbcL k hk
                have h3 : bSum * fCntL k < 2 ^ 25 * 2 ^ 33 := Nat.mul_lt_mul'' hbSum25 h2
                have h4 : cc.negLo * R < 2 ^ 20 * 2 ^ 18 := Nat.mul_lt_mul_of_lt_of_le hneg20 hR_le (by positivity)
                dsimp [fPNL]; omega
              have hrhsHi63 : ∀ k < M, fSplV k * R + cc.posHi * R < 2 ^ 63 := fun k hk => by
                have h2 : cc.posHi * R < 2 ^ 20 * 2 ^ 18 := Nat.mul_lt_mul_of_lt_of_le hpos20 hR_le (by positivity)
                have h4 : fSplV k * R < 2 ^ 38 * 2 ^ 18 := Nat.mul_lt_mul_of_lt_of_le (hsplV38 k hk) hR_le (by positivity)
                omega
              have hpNH63 : ∀ k < M, fPNH k < 2 ^ 63 := fun k hk => by
                have h1 := hbwH k hk; have h2 := hbcH k hk
                have h3 : (bSum + 2) * fCntH k < (2 ^ 25 + 2) * 2 ^ 33 := Nat.mul_lt_mul'' (by omega) h2
                have h4 : (fCntH k + 15) >>> 4 < 2 ^ 33 := by rw [Nat.shiftRight_eq_div_pow]; omega
                dsimp [fPNH]; omega
              split at hok; swap; · cases hok
              rename_i hokBoth
              simp only [Bool.and_eq_true, Nat.beq_eq] at hokBoth
              obtain ⟨hokLo, hokHi⟩ := hokBoth
              rw [hrhsLo_eq, hsplVR_eq, packW_add] at hokLo
              rw [hrhsHi_eq, hpNH_eq, packW_add] at hokHi
              have hleLo := packW64_guard_sub_bit hrhsLo63 hsplVR63 hokLo
              have hleHi := packW64_guard_sub_bit hrhsHi63 hpNH63 hokHi
              rw [← hsw] at hok
              obtain ⟨hL', hH', hrest⟩ := ih (ki + 1) (r + 1) cL1 cH1 curL' curH' (by omega) (by omega) (by omega) hOL hOH hok
              refine ⟨hL', hH', fun k hk j hj => ?_⟩
              cases k with
              | zero =>
                rw [Nat.add_zero]
                have hkj := grpKIdx_lt hG hj
                have hcL_ok := eval_cL_ok' (K16_lo := K16_lo) (bSum := bSum) (nBinsP := nBinsP) (by omega)
                have hbd := chunkPairSum_real_bounds (U := U) (binLo := binLo) (binC := binC) (rl := mm.rl) (b0 := mm.b0) (bMin := bMin)
                  (j := j) (N := N) (lN_lo := lg.1) (lN_hi := lg.2) (cL := cL) (cH := cH) (nLo := 512 * mm.nTilesLo) (nC := nC) (G := G)
                  hrl12 hrl18 hN1 hvd hj hVLo hVC hbLo hbC hlog hcL_ok
                  (fun u hu v hv hru hrv huv => by
                    have := hclip_ki ki (by omega) u hu v hv hru hrv huv
                    simpa [hlg_eq, lg, K_hi, cH, bSum, nBinsP] using this)
                have hcan : ∀ t, liftGrp G Pfn t (grpKIdx G j) = Pfn t j := fun t => by
                  unfold liftGrp; rw [if_pos (grpIsCanon_grpKIdx hG hj), grpJOfK_grpKIdx hG hj]
                have hfPNL_j : fPNL (grpKIdx G j) = (∑ t ∈ Finset.range cL, t * Pfn t j) + bSum * (∑ t ∈ Finset.range cL, Pfn t j) := by
                  dsimp [fPNL, fWsumL, fCntL]; simp only [hcan]
                have hfPNH_j : fPNH (grpKIdx G j) = (∑ t ∈ Finset.range cH, t * Pfn t j) + (bSum + 2) * (∑ t ∈ Finset.range cH, Pfn t j) +
                    (((∑ t ∈ Finset.range cH, Pfn t j) + 15) >>> 4) := by
                  dsimp [fPNH, fWsumH, fCntH]; simp only [hcan]
                have hspl_j : fSplV (grpKIdx G j) = chunkSplVal cs phi ki j := by
                  dsimp [fSplV]; unfold liftGrp; rw [if_pos (grpIsCanon_grpKIdx hG hj), grpJOfK_grpKIdx hG hj]
                have hLo_j := hleLo (grpKIdx G j) hkj
                have hHi_j := hleHi (grpKIdx G j) hkj
                rw [hfPNL_j, hspl_j] at hLo_j; rw [hfPNH_j, hspl_j] at hHi_j
                have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
                have hceil : (((∑ t ∈ Finset.range cH, Pfn t j) : ℕ) : ℝ) / 16 ≤
                    ((((∑ t ∈ Finset.range cH, Pfn t j) + 15) >>> 4 : ℕ) : ℝ) := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have hdiv : ∑ t ∈ Finset.range cH, Pfn t j ≤ 16 * (((∑ t ∈ Finset.range cH, Pfn t j) + 15) / 16) := by omega
                  have hdivR : ((∑ t ∈ Finset.range cH, Pfn t j : ℕ) : ℝ) ≤ 16 * ((((∑ t ∈ Finset.range cH, Pfn t j) + 15) / 16 : ℕ) : ℝ) := by exact_mod_cast hdiv
                  linarith
                rw [hPfn] at hLo_j hHi_j hceil
                constructor
                · unfold chunkSplLo; simp only [hki_s, show ¬ (s < cs.s0) by omega, ite_false]
                  have hsubR : ((chunkSplVal cs phi ki j - chunkNegLo cs (s - cs.s0) : ℕ) : ℝ) * (R : ℝ) ≤
                      ((∑ t ∈ Finset.range cL, t * conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j +
                        bSum * ∑ t ∈ Finset.range cL, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j : ℕ) : ℝ) := by
                    by_cases hsub : chunkNegLo cs (s - cs.s0) ≤ chunkSplVal cs phi ki j
                    · have h1 : (chunkSplVal cs phi ki j - chunkNegLo cs (s - cs.s0)) * R ≤
                          (∑ t ∈ Finset.range cL, t * conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j) +
                          bSum * (∑ t ∈ Finset.range cL, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j) := by
                        rw [Nat.sub_mul]; rw [hCC'.2.2.1] at hLo_j; omega
                      exact_mod_cast h1
                    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; positivity
                  have hbd1 : ((∑ t ∈ Finset.range cL, t * conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j +
                        bSum * ∑ t ∈ Finset.range cL, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j : ℕ) : ℝ) ≤
                      (∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) * (R : ℝ) := by
                    have h := hbd.1; dsimp [R, bSum] at h ⊢; rw [mul_comm (R : ℝ)] at h; exact h
                  exact le_of_mul_le_mul_right (le_trans hsubR hbd1) hR_pos
                · unfold chunkSplHi; simp only [hki_s, show ¬ (s < cs.s0) by omega, ite_false]
                  have hHiR : ((∑ t ∈ Finset.range cH, t * conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j +
                        (bSum + 2) * ∑ t ∈ Finset.range cH, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j : ℕ) : ℝ) +
                        ((∑ t ∈ Finset.range cH, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j : ℕ) : ℝ) / 16 ≤
                      ((chunkSplVal cs phi ki j + chunkPosHi cs (s - cs.s0) : ℕ) : ℝ) * (R : ℝ) := by
                    have h1 : ((∑ t ∈ Finset.range cH, t * conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j +
                          (bSum + 2) * ∑ t ∈ Finset.range cH, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j +
                          (((∑ t ∈ Finset.range cH, conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn U bMin G binC) (512 * mm.nTilesLo) nC t j) + 15) >>> 4) : ℕ) : ℝ) ≤
                        ((chunkSplVal cs phi ki j * R + chunkPosHi cs (s - cs.s0) * R : ℕ) : ℝ) := by
                      rw [hCC'.2.2.2.1] at hHi_j; exact_mod_cast hHi_j
                    have hdist : ((chunkSplVal cs phi ki j + chunkPosHi cs (s - cs.s0) : ℕ) : ℝ) * (R : ℝ) =
                        ((chunkSplVal cs phi ki j * R + chunkPosHi cs (s - cs.s0) * R : ℕ) : ℝ) := by push_cast; ring
                    rw [hdist]; push_cast at h1 hceil ⊢; linarith
                  have hbd2 : (R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤
                      ((chunkSplVal cs phi ki j + chunkPosHi cs (s - cs.s0) : ℕ) : ℝ) * (R : ℝ) :=
                    le_trans (by have h := hbd.2; dsimp [R, bSum] at h ⊢; exact h) hHiR
                  exact le_of_mul_le_mul_right (by rwa [mul_comm] at hbd2) hR_pos
              | succ k' =>
                simpa [show ki + 1 + k' = ki + (k' + 1) by omega] using hrest k' (by omega) j hj
  have hOuter : ∀ remSeg s curL curH cc,
      s + remSeg ≤ ((mm.last - mm.first) >>> cs.shP) + 1 →
      BufCursorW64OK M nBinsP (liftGrp G Pfn) X curL →
      BufCursorW64OK M nBinsP (liftGrp G Pfn) X curH →
      ChunkSplCacheGrpOK G cs cc →
      sweepChunkGrpOuter sw remSeg s curL curH cc = true →
      ∀ ki, s * 2 ^ cs.shP ≤ ki → ki < nKnots → ki < (s + remSeg) * 2 ^ cs.shP → ∀ j < phi,
        (chunkSplLo cs phi ki j : ℝ) ≤ ∑ p ∈ chunkPairs G.q ((mm.first + ki) * mm.step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
        ∑ p ∈ chunkPairs G.q ((mm.first + ki) * mm.step) (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (chunkSplHi cs phi ki j : ℝ) := by
    intro remSeg; induction remSeg with
    | zero =>
      intro s _ _ _ _ _ _ _ _ ki hge _ hlt2; rw [Nat.add_zero] at hlt2; omega
    | succ remSeg ih =>
      intro s curL curH cc hs hL hH hCC hok ki hge hlt hlt2 j hj
      have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      unfold sweepChunkGrpOuter at hok; rw [hsw] at hok; dsimp only at hok
      simp only [hsh1, hNA, hNS, hNM, hNR, hNMin, ite_natBlt, forceFastLog_eq, forceNat_eq] at hok
      by_cases hk0 : nKnots ≤ s * 2 ^ cs.shP
      · omega
      · have hbf : Nat.ble nKnots (s * 2 ^ cs.shP) = false := by
          cases h : Nat.ble nKnots (s * 2 ^ cs.shP) with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hk0
        rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
        set len := min (2 ^ cs.shP) (nKnots - s * 2 ^ cs.shP)
        have hlen_pos : 0 < len := by dsimp [len]; have : 0 < 2 ^ cs.shP := Nat.two_pow_pos _; omega
        by_cases hs0 : s < cs.s0
        · rw [if_pos hs0] at hok
          set kLast := s * 2 ^ cs.shP + len - 1
          set NLast := (mm.first + kLast) * mm.step
          have hlgL : fastLogWith mantissaPacked NLast = fastLog NLast := fastLogWith_eq NLast
          set K_hiL := (fastLogWith mantissaPacked NLast).2 >>> (48 - mm.rl)
          set cHL := if K_hiL < bSum then 0 else min (K_hiL - bSum + 1) nBinsP
          have hcHL_le : cHL ≤ nBinsP := by dsimp [cHL]; split_ifs; exact Nat.zero_le _; exact Nat.min_le_right _ _
          cases hAH : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
              (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
              (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cHL curH with
          | none => rw [hAH] at hok; cases hok
          | some cH1 =>
            rw [hAH] at hok; dsimp only at hok
            cases hcz : Nat.beq cH1.cnt 0 with
            | false => rw [hcz] at hok; cases hok
            | true =>
              rw [hcz] at hok; simp only [ite_true] at hok; rw [← hsw] at hok
              obtain ⟨hpH, hOH⟩ := advanceCursorToW64_sound hM0 hdM hnBins24 hLift32 hcHL_le hH hAH
              by_cases hseg : ki < (s + 1) * 2 ^ cs.shP
              · have hmul : (s + 1) * 2 ^ cs.shP = s * 2 ^ cs.shP + 2 ^ cs.shP := by ring
                have hki_le_last : ki ≤ kLast := by dsimp [kLast, len]; omega
                have hki_s : ki >>> cs.shP = s := by
                  rw [Nat.shiftRight_eq_div_pow]
                  exact (Nat.div_eq_iff (Nat.two_pow_pos _)).mpr ⟨by omega, by omega⟩
                have hcnt0 : cH1.cnt = 0 := Nat.beq_eq.mp hcz
                have hsum0 : ∑ t ∈ Finset.range cHL, Pfn t j = 0 := by
                  have hpk0 : packW 64 M (fun k => ∑ t ∈ Finset.range cHL, liftGrp G Pfn t k) = 0 := by
                    have := hOH.2.1; rw [hpH, hcnt0] at this; exact this.symm
                  have hkj := grpKIdx_lt hG hj
                  have hlt : ∀ k < M, (∑ t ∈ Finset.range cHL, liftGrp G Pfn t k) < 2 ^ 64 := fun k hk =>
                    (by simpa [hpH] using hOH.2.2.2.1 k hk : (∑ t ∈ Finset.range cHL, liftGrp G Pfn t k) < 2 ^ 38).trans (by decide)
                  have hg := packW_get (w := 64) (L := M) hkj hlt
                  rw [hpk0] at hg; simp only [Nat.zero_shiftRight, Nat.zero_and] at hg
                  have hcan : ∀ t, liftGrp G Pfn t (grpKIdx G j) = Pfn t j := fun t => by
                    unfold liftGrp; rw [if_pos (grpIsCanon_grpKIdx hG hj), grpJOfK_grpKIdx hG hj]
                  simpa [hcan] using hg.symm
                have hEmpty : chunkPairs G.q ((mm.first + ki) * mm.step) (grpRes G j) U = ∅ := by
                  have hN1L : 1 ≤ NLast := Nat.mul_pos (by omega) hstep0
                  have hlogL := scaledLogSound (by omega : 0 < NLast); rw [← fastLog_eq tableOK, ← hlgL] at hlogL
                  have hbd := chunkPairSum_real_bounds (U := U) (binLo := binLo) (binC := binC) (rl := mm.rl) (b0 := mm.b0) (bMin := bMin)
                    (j := j) (N := NLast) (lN_lo := (fastLogWith mantissaPacked NLast).1) (lN_hi := (fastLogWith mantissaPacked NLast).2)
                    (cL := 0) (cH := cHL) (nLo := 512 * mm.nTilesLo) (nC := nC) (G := G)
                    hrl12 hrl18 hN1L hvd hj hVLo hVC hbLo hbC hlogL (Or.inl rfl)
                    (fun u hu v hv hru hrv huv => by
                      have := hclip_ki kLast (by dsimp [kLast, len]; omega) u hu v hv hru hrv huv
                      simpa [hlgL, K_hiL, cHL, bSum, nBinsP] using this)
                  have hP_all0 : ∀ t < cHL, Pfn t j = 0 := fun t ht => Finset.sum_eq_zero_iff.mp hsum0 t (Finset.mem_range.mpr ht)
                  have hw0 : ∑ t ∈ Finset.range cHL, t * Pfn t j = 0 :=
                    Finset.sum_eq_zero fun t ht => by rw [hP_all0 t (Finset.mem_range.mp ht), Nat.mul_zero]
                  have hbd2 := hbd.2; rw [← hPfn, hsum0, hw0] at hbd2; simp only [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, zero_div, add_zero] at hbd2
                  have hR_pos : (0 : ℝ) < ((2 ^ mm.rl : ℕ) : ℝ) := by positivity
                  have hsum_le0 : ∑ p ∈ chunkPairs G.q NLast (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 0 :=
                    nonpos_of_mul_nonpos_right hbd2 hR_pos
                  unfold chunkPairs at hsum_le0 ⊢
                  exact chunkPairsM_eq_empty_of_sum_le_zero (Nat.mul_le_mul_right mm.step (by omega)) hsum_le0
                rw [hEmpty, Finset.sum_empty]
                unfold chunkSplLo chunkSplHi; simp [hki_s, hs0]
              · exact ih (s + 1) curL cH1 cc (by omega) hL hOH hCC hok ki (by omega) hlt (by rwa [show s + 1 + remSeg = s + (remSeg + 1) by omega]) j hj
        · rw [if_neg hs0] at hok
          cases href : refreshChunkSplGrp G cs (s - cs.s0) cc with
          | none => rw [href] at hok; cases hok
          | some cc' =>
            rw [href] at hok; dsimp only at hok; rw [← hsw] at hok
            obtain ⟨hCC', hcca'⟩ := refreshChunkSplGrp_sound hG (by omega) hCC href
            cases hin : sweepChunkGrpInner sw cc' len (s * 2 ^ cs.shP) 0 curL curH with
            | none => rw [hin] at hok; cases hok
            | some p =>
              rcases p with ⟨cL', cH'⟩; rw [hin] at hok; dsimp only at hok
              obtain ⟨hL', hH', hseg_ok⟩ := hInner s cc' (by omega) (by omega) hCC' hcca' len (s * 2 ^ cs.shP) 0 curL curH cL' cH'
                (by omega) (by dsimp [len]; omega) (by dsimp [len]; omega) hL hH hin
              by_cases hseg : ki < (s + 1) * 2 ^ cs.shP
              · have hmul : (s + 1) * 2 ^ cs.shP = s * 2 ^ cs.shP + 2 ^ cs.shP := by ring
                simpa [show s * 2 ^ cs.shP + (ki - s * 2 ^ cs.shP) = ki by omega] using hseg_ok (ki - s * 2 ^ cs.shP) (by dsimp [len]; omega) j hj
              · exact ih (s + 1) cL' cH' cc' (by omega) hL' hH' hCC' hok ki (by omega) hlt (by rwa [show s + 1 + remSeg = s + (remSeg + 1) by omega]) j hj
  intro hok ki hge hlt hlt2 j hj
  have hCC0 : ChunkSplCacheGrpOK G cs ⟨999999, 0, 0, 0, 0⟩ := Or.inl rfl
  exact hOuter nSegs sStart _ _ _ hsEnd hcur0 hcur0 hCC0 hok ki hge hlt hlt2 j hj

noncomputable def mkFoldMask32Go (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let acc' := if p k then Nat.add acc (Nat.shiftLeft 0xffffffff (Nat.mul 32 k)) else acc
    mkFoldMask32Go p n (Nat.add k 1) acc'

theorem mkFoldMask32Go_eq (p : ℕ → Bool) :
    ∀ n k acc, mkFoldMask32Go p n k acc =
      acc + ∑ i ∈ Finset.range n, (if p (k + i) = true then 0xffffffff else 0) * (2 ^ 32) ^ (k + i)
  | 0, k, acc => by simp [mkFoldMask32Go]
  | n + 1, k, acc => by
    unfold mkFoldMask32Go; rw [mkFoldMask32Go_eq, Finset.sum_range_succ', Nat.add_zero]
    have hsum : (∑ i ∈ Finset.range n, (if p (Nat.add k 1 + i) = true then 0xffffffff else 0) * (2 ^ 32) ^ (Nat.add k 1 + i)) =
        ∑ i ∈ Finset.range n, (if p (k + (i + 1)) = true then 0xffffffff else 0) * (2 ^ 32) ^ (k + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show Nat.add k 1 + i = k + (i + 1) by change k + 1 + i = _; omega]
    rw [hsum]
    by_cases h : p k = true
    · simp only [h, ite_true]
      change acc + (0xffffffff <<< (32 * k)) + _ = _
      rw [Nat.shiftLeft_eq, ← pow_mul]; ring
    · simp only [h, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero]

private theorem packW_allOnes32 : ∀ M, packW 32 M (fun _ => 0xffffffff) = 2 ^ (32 * M) - 1
  | 0 => by simp [packW]
  | M + 1 => by
    unfold packW; rw [Finset.sum_range_succ]; change packW 32 M (fun _ => 0xffffffff) + _ = _
    rw [packW_allOnes32 M, show (0xffffffff : ℕ) = 2 ^ 32 - 1 by decide, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
    have h1 : 1 ≤ 2 ^ (32 * M) := Nat.one_le_two_pow
    have h2 : 2 ^ (32 * M) ≤ 2 ^ 32 * 2 ^ (32 * M) := Nat.le_mul_of_pos_left _ (by decide)
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (32 * M)) (2 ^ 32)]; omega

noncomputable def mkFoldGrpMasksFast (G : GrpDesc) (D maskLo : ℕ) : FoldGrpMasks :=
  let s1 := grpStr1 G
  let s2 := grpStr2 G
  let M := grpM G
  let S := Nat.mul 64 M
  let do1 := Nat.blt 1 G.m1
  let do2 := Nat.blt 1 G.m2
  forceNat (if do1 then repK D (mkFoldMask32Go (fun k => Nat.blt (Nat.mod k s1) G.m1) M 0 0) S else 0) fun m1Lo =>
  forceNat (if do1 then Nat.sub maskLo m1Lo else 0) fun m1Hi =>
  forceNat (if do2 then repK D (mkFoldMask32Go (fun k => Nat.blt (Nat.mod (Nat.div k s1) s2) G.m2) M 0 0) S else 0) fun m2Lo =>
  forceNat (if do2 then Nat.sub maskLo m2Lo else 0) fun m2Hi =>
    { do1, sh1 := Nat.mul 32 G.m1, m1Lo, m1Hi,
      do2, sh2 := Nat.mul 32 (Nat.mul s1 G.m2), m2Lo, m2Hi }

theorem mkFoldGrpMasksFast_eq {G : GrpDesc} (hM0 : 0 < grpM G) (D : ℕ) :
    mkFoldGrpMasksFast G D (repK D (allBitsRaw (32 * grpM G)) (64 * grpM G)) = mkFoldGrpMasks G D := by
  set M := grpM G; set S := 64 * M
  have hS0 : 0 < S := by dsimp [S]; omega
  have h2lt : 2 ^ (32 * M) - 1 < 2 ^ S := by
    have hle : 2 ^ (32 * M) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega)
    have h1 : 1 ≤ 2 ^ (32 * M) := Nat.one_le_two_pow; omega
  have hsub_rep : ∀ (p : ℕ → Bool),
      Nat.sub (repK D (allBitsRaw (32 * M)) S) (repK D (mkFoldMask32Go p M 0 0) S) =
        repK D (packW 32 M (fun k => if p k = true then 0 else 0xffffffff)) S ∧
      mkFoldMask32Go p M 0 0 = packW 32 M (fun k => if p k = true then 0xffffffff else 0) := fun p => by
    have hlo : mkFoldMask32Go p M 0 0 = packW 32 M (fun k => if p k = true then 0xffffffff else 0) := by
      rw [mkFoldMask32Go_eq, Nat.zero_add]; unfold packW; simp
    refine ⟨?_, hlo⟩
    have hsum : packW 32 M (fun k => if p k = true then 0xffffffff else 0) +
        packW 32 M (fun k => if p k = true then 0 else 0xffffffff) = 2 ^ (32 * M) - 1 := by
      rw [packW_add, ← packW_allOnes32 M]; unfold packW; refine Finset.sum_congr rfl fun k _ => by by_cases h : p k = true <;> simp [h]
    have hlt_lo : packW 32 M (fun k => if p k = true then 0xffffffff else 0) < 2 ^ S := by omega
    have hlt_hi : packW 32 M (fun k => if p k = true then 0 else 0xffffffff) < 2 ^ S := by omega
    rw [hlo, allBitsRaw_eq, allBits_eq, repK_eq_packW hS0 h2lt, repK_eq_packW hS0 hlt_lo, repK_eq_packW hS0 hlt_hi]
    have hrep_sum : packW S (2 ^ D) (fun _ => packW 32 M (fun k => if p k = true then 0xffffffff else 0)) +
        packW S (2 ^ D) (fun _ => packW 32 M (fun k => if p k = true then 0 else 0xffffffff)) =
        packW S (2 ^ D) (fun _ => 2 ^ (32 * M) - 1) := by
      rw [packW_add]; simp only [hsum]
    rw [show ∀ a b, Nat.sub a b = a - b from fun _ _ => rfl, ← hrep_sum, Nat.add_sub_cancel_left]
  unfold mkFoldGrpMasksFast mkFoldGrpMasks
  simp only [forceNat_eq]
  obtain ⟨h1s, h1e⟩ := hsub_rep (fun k => Nat.blt (Nat.mod k (grpStr1 G)) G.m1)
  obtain ⟨h2s, h2e⟩ := hsub_rep (fun k => Nat.blt (Nat.mod (Nat.div k (grpStr1 G)) (grpStr2 G)) G.m2)
  change FoldGrpMasks.mk _ _ _ _ _ _ _ _ = FoldGrpMasks.mk _ _ _ _ _ _ _ _
  congr 1
  · split_ifs; exact congrArg (fun v => repK D v S) h1e; rfl
  · split_ifs; exact h1s; rfl
  · split_ifs; exact congrArg (fun v => repK D v S) h2e; rfl
  · split_ifs; exact h2s; rfl

noncomputable def runChunkSweepGrpRange (mm : ModMeta) (Hlo32 Hc16 bC nTilesC DP : ℕ) (cs : ChunkSplData) (sStart nSegs : ℕ) : Bool :=
  let M := grpM mm.G; let R := Nat.shiftLeft 1 mm.rl; let S := Nat.mul 64 M
  let nBinsP := Nat.shiftLeft 1 DP
  forceExpCtx (mkExp16to32Ctx M mm.d_M) fun expCtx =>
  forceNat (expand16to32Range expCtx nTilesC 12 Hc16) fun Hc32 =>
  forceNat (Nat.land (Nat.mul Hlo32 Hc32) (allBitsRaw (Nat.mul nBinsP S))) fun P_trunc =>
  forceNat (repK DP (allBitsRaw (Nat.mul 32 M)) S) fun maskLo =>
  forceNat (Nat.add (Nat.land P_trunc maskLo) (Nat.land (Nat.shiftRight P_trunc (Nat.mul 32 M)) maskLo)) fun P_raw =>
  forceFoldGrpMasks (mkFoldGrpMasksFast mm.G DP maskLo) fun fm =>
  forceNat (foldGrp fm P_raw) fun P_c =>
  let nKnots := Nat.add (Nat.sub mm.last mm.first) 1
  forceNat (allBitsRaw S) fun mS =>
  forceNat (allBitsRaw (Nat.mul 64 S)) fun m64S =>
  forceNat (allBitsRaw (Nat.mul 4096 S)) fun m4096S =>
  forceNat (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 38)) 64) mS) fun mT26 =>
  forceNat (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 62)) 64) mS) fun mT2 =>
  forceNat (Nat.land (repK mm.d_M (Nat.shiftLeft 1 63) 64) mS) fun g63 =>
  forceNat (Nat.land (repK mm.d_M 1 64) mS) fun ones64 =>
  forceNat (Nat.land (repK mm.d_M (allBitsRaw 32) 64) mS) fun m32 =>
  forceNat (Nat.land (repK mm.d_M (allBitsRaw 33) 64) mS) fun m33 =>
  forceNat (Nat.land (repK mm.d_M (allBitsRaw 38) 64) mS) fun m38 =>
  forceNat (Nat.land (repK mm.d_M (allBitsRaw 60) 64) mS) fun m60 =>
  forceList3P (mkLaneSpread 32 6 S M mm.d_M) fun sp64 =>
  let sw : ChunkSweepGrpCtx :=
    ⟨mantissaPacked, mm.G, M, mm.rl, R, Nat.add mm.b0 bC, nBinsP, mm.first, mm.step, nKnots, cs, S,
     mS, m64S, m4096S, mT26, mT2, g63, ones64, m32, m33, m38, m60, sp64⟩
  let kStart := Nat.add mm.first (Nat.mul sStart (Nat.shiftLeft 1 cs.shP))
  forceNat (calcSkipBlk kStart mm.step mm.rl (Nat.add mm.b0 bC) nBinsP 33) fun nBlk =>
  optBindBool (fastInitCursorOpt S M mm.d_M mT26 mT2 nBlk P_c) fun cur0 =>
    sweepChunkGrpOuter sw nSegs sStart cur0 cur0 ⟨999999, 0, 0, 0, 0⟩

noncomputable def checkRcmChunkGrpRange (mm : ModMeta) (rp : RcmFastParams) (rough57 bC nTilesC DP : ℕ) (cs : ChunkSplData) (sStart nSegs : ℕ) : Bool :=
  let nLo := Nat.mul 512 mm.nTilesLo; let nC := Nat.mul 512 nTilesC; let nBinsP := Nat.shiftLeft 1 DP
  let totSegs := Nat.add (Nat.shiftRight (Nat.sub mm.last mm.first) cs.shP) 1
  if rcmFastOK mm rp && Nat.blt DP 24 && Nat.blt (Nat.add mm.b0 bC) (Nat.shiftLeft 1 25) &&
     Nat.ble cs.shP 10 && Nat.ble cs.shVal 16 &&
     Nat.blt (Nat.shiftRight (Nat.sub mm.last mm.first) cs.shP) 999999 &&
     Nat.ble (Nat.add sStart nSegs) totSegs &&
     (Nat.ble (Nat.add nLo nC) nBinsP ||
      Nat.blt (Nat.shiftRight (fastLog (Nat.mul mm.last mm.step)).2 (Nat.sub 48 mm.rl)) (Nat.add (Nat.add mm.b0 bC) nBinsP)) then
    forceNat (buildHlo32StrideGrp mm rough57) fun Hlo32 =>
    match buildChunkHc16Fast mm rp rough57 bC nTilesC with
    | none => false
    | some Hc16 => runChunkSweepGrpRange mm Hlo32 Hc16 bC nTilesC DP cs sStart nSegs
  else false

noncomputable def checkRcmChunkGrp (mm : ModMeta) (rp : RcmFastParams) (rough57 bC nTilesC DP : ℕ) (cs : ChunkSplData) : Bool :=
  checkRcmChunkGrpRange mm rp rough57 bC nTilesC DP cs 0 (Nat.add (Nat.shiftRight (Nat.sub mm.last mm.first) cs.shP) 1)

theorem forceNat_apply {α : Type _} (x y : ℕ) (f : ℕ → α) (h : x = y) : forceNat x f = f y := by
  rw [forceNat_eq, h]

set_option maxHeartbeats 1600000 in
theorem checkRcmChunkGrpRange_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 bC nTilesC DP sStart nSegs : ℕ} {cs : ChunkSplData}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hok : checkRcmChunkGrpRange mm rp rough57 bC nTilesC DP cs sStart nSegs = true) :
    ∀ ki, sStart * 2 ^ cs.shP ≤ ki → ki < mm.last - mm.first + 1 → ki < (sStart + nSegs) * 2 ^ cs.shP →
      ∀ j < mm.G.phi,
        (chunkSplLo cs mm.G.phi ki j : ℝ) ≤ ∑ p ∈ chunkPairs mm.G.q ((mm.first + ki) * mm.step) (grpRes mm.G j) (rcmU2 (2 ^ mm.rl) bC nTilesC), Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
        ∑ p ∈ chunkPairs mm.G.q ((mm.first + ki) * mm.step) (grpRes mm.G j) (rcmU2 (2 ^ mm.rl) bC nTilesC), Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (chunkSplHi cs mm.G.phi ki j : ℝ) := by
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
  unfold checkRcmChunkGrpRange at hok; dsimp only at hok
  simp only [hsh1, hNA, hNS, hNM, hNR, hNL, forceNat_eq] at hok
  split at hok; swap; · cases hok
  rename_i hpre
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hDP⟩, hbSum25⟩, hcsP⟩, hcsV⟩, hsP999⟩, hsEnd⟩, hclip⟩ := hpre
  obtain ⟨hm, hb0_pos, hM2, hM133, hk128, _, _, _, _, _, _, _, _, _, _⟩ := rcmFastOK_facts hf
  obtain ⟨_, _, _, hrl18, hdM, hnTilesLo, _, _, _, _, hb0_le, hb0_hi, _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl
  have hM0 : 0 < M := grpM_pos hG
  have hHlo := buildHlo32StrideGrp_sound hm hrough hM2 hM133 hk128 hnTilesLo
  cases hbc : buildChunkHc16Fast mm rp rough57 bC nTilesC with
  | none => rw [hbc] at hok; cases hok
  | some Hc16 =>
    rw [hbc] at hok
    obtain ⟨_, _, hnTilesC, hHc16, hC255⟩ := buildChunkHc16Fast_sound hf hrough hbc
    set U := rcmU2 R bC nTilesC
    set fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride mm.rl)
    set fC := roughCountIn U bC G (logBin R)
    have hVLo : ValidBinFn64 R ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) (binHloStride mm.rl) :=
      binHloStride_valid64 hrl18
    have hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binHloStride mm.rl u ∧ binHloStride mm.rl u < mm.b0 + 512 * mm.nTilesLo :=
      fun u hu hru => binHloStride_bounds hrl18 hb0_le hb0_hi hu hru
    have hVC : ValidBinFn R (U.filter fun u => cutoff < u.minFac) (logBin R) :=
      (validBinFn64_logBin (fun u hu => by
        have := (Finset.mem_filter.mp hu).2; have := rough_ge_563 this; omega)).to32
    have hbC : ∀ u ∈ U, cutoff < u.minFac → bC ≤ logBin R u ∧ logBin R u < bC + 512 * nTilesC :=
      fun u hu _ => (Finset.mem_filter.mp hu).2
    have hsum_fLo : ∑ t ∈ Finset.range (512 * mm.nTilesLo), ∑ j ∈ Finset.range phi, fLo t j ≤ splitSlot :=
      sum_roughCountIn_hlo_le (b0 := mm.b0) (G := G) (nLo := 512 * mm.nTilesLo) (binLo := binHloStride mm.rl) hvd
    have hPlt32 : ∀ t < 2 ^ DP, ∀ j < phi, conv2DGrp G fLo fC (512 * mm.nTilesLo) (512 * nTilesC) t j < 2 ^ 32 := fun t _ j hj => by
      rw [conv2DGrp_comm]
      exact lt_of_le_of_lt (le_trans (conv2DGrp_le_mul_sum (G := G) (B := 255) (t := t) (j := j) hG hj hC255) (Nat.mul_le_mul_left _ hsum_fLo)) (by unfold splitSlot; decide)
    unfold runChunkSweepGrpRange at hok; dsimp only at hok
    simp only [hsh1, hNA, hNS, hNM, hNR, hNL] at hok
    have hHc32 : expand16to32Range (mkExp16to32Ctx M mm.d_M) nTilesC 12 Hc16 =
        packW (64 * M) (512 * nTilesC) (fun t => packW 32 M (liftGrp G fC t)) := by
      rw [hHc16]; exact expand16to32Range_eq hM0 hdM 12 nTilesC (liftGrp G fC) hnTilesC (fun t ht k _ => by
        unfold liftGrp; split_ifs with hc; exact lt_of_le_of_lt (hC255 t ht _ (grpKIdx_grpJOfK hG hc).2) (by decide); decide)
    set P_c_val := packW (64 * M) (2 ^ DP) (fun t => packW 32 M (liftGrp G (conv2DGrp G fLo fC (512 * mm.nTilesLo) (512 * nTilesC)) t))
    have hPc_eq : foldGrp (mkFoldGrpMasksFast G DP (repK DP (allBitsRaw (32 * M)) (64 * M)))
        (((buildHlo32StrideGrp mm rough57 * expand16to32Range (mkExp16to32Ctx M mm.d_M) nTilesC 12 Hc16 &&& allBitsRaw (2 ^ DP * (64 * M))) &&&
          repK DP (allBitsRaw (32 * M)) (64 * M)) +
         (((buildHlo32StrideGrp mm rough57 * expand16to32Range (mkExp16to32Ctx M mm.d_M) nTilesC 12 Hc16 &&& allBitsRaw (2 ^ DP * (64 * M))) >>> (32 * M)) &&&
          repK DP (allBitsRaw (32 * M)) (64 * M))) = P_c_val := by
      rw [mkFoldGrpMasksFast_eq hM0, hHlo.1, hHc32, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq]
      exact kronMulFoldGrp_eq hG hPlt32
    rw [forceExpCtx_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceFoldGrpMasks_eq,
        forceNat_apply _ P_c_val _ hPc_eq] at hok
    have hm32r : repK mm.d_M (allBitsRaw 32) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 32 - 1) := by
      rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
    have hm33r : repK mm.d_M (allBitsRaw 33) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 33 - 1) := by
      rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
    have hm38r : repK mm.d_M (allBitsRaw 38) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 38 - 1) := by
      rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
    have hm60r : repK mm.d_M (allBitsRaw 60) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 60 - 1) := by
      rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
    rw [forceNat_apply _ _ _ (allBitsRaw_eq (64 * M)),
        forceNat_apply _ _ _ (allBitsRaw_eq (64 * (64 * M))),
        forceNat_apply _ _ _ (allBitsRaw_eq (4096 * (64 * M))),
        forceNat_apply _ _ _ (repK_and_allBits64_eq hdM (by decide : 2 ^ 64 - 2 ^ 38 < 2 ^ 64)),
        forceNat_apply _ _ _ (repK_and_allBits64_eq hdM (by decide : 2 ^ 64 - 2 ^ 62 < 2 ^ 64)),
        forceNat_apply _ _ _ (repK_and_allBits64_eq hdM (by decide : 2 ^ 63 < 2 ^ 64)),
        forceNat_apply _ _ _ (repK_and_allBits64_eq hdM (by decide : 1 < 2 ^ 64)),
        forceNat_apply _ _ _ hm32r, forceNat_apply _ _ _ hm33r,
        forceNat_apply _ _ _ hm38r, forceNat_apply _ _ _ hm60r,
        forceList3P_eq, forceNat_eq] at hok
    obtain ⟨cur0, hfi, hok⟩ := optBindBool_eq_true hok
    have hLiftP32 : ∀ t < 2 ^ DP, ∀ k < M, liftGrp G (conv2DGrp G fLo fC (512 * mm.nTilesLo) (512 * nTilesC)) t k < 2 ^ 32 := fun t ht k _ => by
      unfold liftGrp; split_ifs with hc; exact hPlt32 t ht _ (grpKIdx_grpJOfK hG hc).2; decide
    have hcur0 := bufCursorWOK_to_64
      (fastInitCursorOpt_ok hM0 hdM (Nat.pow_lt_pow_right (by decide) hDP)
        (calcSkipBlk_mul_le (mm.first + sStart * 2 ^ cs.shP) mm.step mm.rl (mm.b0 + bC) (2 ^ DP) 33) hLiftP32 hfi)
      (fastInitCursorOpt_miniLeft hfi)
    exact sweepChunkGrpOuter_sound_range (Pfn := conv2DGrp G fLo fC (512 * mm.nTilesLo) (512 * nTilesC))
      hm hDP hbSum25 hb0_pos hcsP hcsV hsP999 hsEnd hVLo hbLo hVC hbC rfl hPlt32 hclip
      rfl hcur0 hok

theorem checkRcmChunkGrp_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 bC nTilesC DP : ℕ} {cs : ChunkSplData}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hok : checkRcmChunkGrp mm rp rough57 bC nTilesC DP cs = true) :
    ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) cs (rcmU2 (2 ^ mm.rl) bC nTilesC) := by
  intro ki hki j hj
  have hdiv := nat_lt_succ_div_mul (mm.last - mm.first) (2 ^ cs.shP) (Nat.two_pow_pos _)
  rw [← Nat.shiftRight_eq_div_pow] at hdiv
  exact checkRcmChunkGrpRange_sound hrough hok ki (by simp) hki (by simp; omega) j hj

theorem chunkSplOKGrp_of_two {mm : ModMeta} {rp : RcmFastParams} {rough57 bC nTilesC DP sMid : ℕ} {cs : ChunkSplData}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (h1 : checkRcmChunkGrpRange mm rp rough57 bC nTilesC DP cs 0 sMid = true)
    (h2 : checkRcmChunkGrpRange mm rp rough57 bC nTilesC DP cs sMid (((mm.last - mm.first) >>> cs.shP) + 1 - sMid) = true)
    (hle : sMid ≤ ((mm.last - mm.first) >>> cs.shP) + 1) :
    ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) cs (rcmU2 (2 ^ mm.rl) bC nTilesC) := by
  intro ki hki j hj
  by_cases hlt : ki < sMid * 2 ^ cs.shP
  · exact checkRcmChunkGrpRange_sound hrough h1 ki (by simp) hki (by simpa using hlt) j hj
  · have hdiv := nat_lt_succ_div_mul (mm.last - mm.first) (2 ^ cs.shP) (Nat.two_pow_pos _)
    rw [← Nat.shiftRight_eq_div_pow] at hdiv
    exact checkRcmChunkGrpRange_sound hrough h2 ki (by omega) hki
      (by rw [show sMid + (((mm.last - mm.first) >>> cs.shP) + 1 - sMid) = ((mm.last - mm.first) >>> cs.shP) + 1 by omega]; omega) j hj


end TA31D
