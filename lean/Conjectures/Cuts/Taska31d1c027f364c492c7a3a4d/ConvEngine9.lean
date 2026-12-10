import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine8

open scoped BigOperators

namespace TA31D

/-! ### Part 8C: Hybrid Final Verification (`HybridSweepGrpCtx`, `checkRcmFinalHybridGrp_sound`) -/

structure HybridSweepGrpCtx where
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
  shP : ℕ
  shVal : ℕ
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
  m38_64 : ℕ
  m54_64 : ℕ
  m60_64 : ℕ
  spl : ℕ
  splL : ℕ
  laneMap : List (ℕ × ℕ)
  sp32to64 : List (ℕ × ℕ × ℕ)

noncomputable def sweepHybridGrpInner (sw : HybridSweepGrpCtx) (act : List ChunkSplCache) (totNegLo totPosHi : ℕ) :
    ℕ → ℕ → ℕ → BufCursorW → BufCursorW → BufCursorW → BufCursorW → SplCacheQ → ℕ →
      Option (BufCursorW × BufCursorW × BufCursorW × BufCursorW × SplCacheQ × ℕ)
  | 0, _, _, pL, pH, tL, tH, sc, B => some (pL, pH, tL, tH, sc, B)
  | rem + 1, ki, rP, pL, pH, tL, tH, sc, B =>
    forceNat (Nat.mul (Nat.add sw.first ki) sw.step) fun N =>
    forceFastLog sw.mTab N fun lg1 lg2 =>
    let K_hi := Nat.shiftRight lg2 (Nat.sub 48 sw.rl)
    let K16_lo := Nat.shiftRight lg1 (Nat.sub 44 sw.rl)
    let cPL_raw := if Nat.blt K16_lo 33 then 0 else Nat.shiftRight (Nat.sub K16_lo 33) 4
    let cTL_raw := if Nat.blt K16_lo 49 then 0 else Nat.shiftRight (Nat.sub K16_lo 49) 4
    let b2 := Nat.mul 2 sw.b0
    let b3 := Nat.mul 3 sw.b0
    let cPL := if Nat.blt cPL_raw b2 then 0 else Nat.min (Nat.add (Nat.sub cPL_raw b2) 1) sw.nBinsLo
    let cPH := if Nat.blt K_hi b2 then 0 else Nat.min (Nat.add (Nat.sub K_hi b2) 1) sw.nBinsLo
    let cTL := if Nat.blt cTL_raw b3 then 0 else Nat.min (Nat.add (Nat.sub cTL_raw b3) 1) sw.nBinsT
    let cTH := if Nat.blt K_hi b3 then 0 else Nat.min (Nat.add (Nat.sub K_hi b3) 1) sw.nBinsT
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cPL pL with
    | none => none
    | some pL1 =>
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cPH pH with
    | none => none
    | some pH1 =>
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cTL tL with
    | none => none
    | some tL1 =>
    match advanceCursorToW64 sw.S sw.maskS sw.mask64S sw.mask4096S sw.mTop26_1 sw.mTop2_1 sw.sp32to64 cTH tH with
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
      forceNat (Nat.mul (Nat.mul 16 (Nat.sub N sw.step)) (Nat.mul sw.D_val sw.D_val)) fun lim =>
      forceNat (Nat.shiftRight (Nat.add B (Nat.div lim B)) 1) fun B1 =>
      forceNat (if Nat.blt lim (Nat.mul B1 B1) then Nat.div lim B1 else B1) fun B' =>
      if Nat.ble (Nat.mul B' B') lim && Nat.blt B' (Nat.shiftLeft 1 50) then
        let pNL := Nat.add pL1.wsum (Nat.mul b2 pL1.cnt)
        let pNH := Nat.add (Nat.add pH1.wsum (Nat.mul (Nat.add b2 2) pH1.cnt))
          (Nat.land (Nat.shiftRight (Nat.add pH1.cnt (Nat.mul 15 sw.ones64)) 4) sw.m60_64)
        let tNL := Nat.add tL1.wsum (Nat.mul b3 tL1.cnt)
        let tNH := Nat.add (Nat.add tH1.wsum (Nat.mul (Nat.add b3 3) tH1.cnt))
          (Nat.land (Nat.shiftRight (Nat.add tH1.cnt (Nat.mul 15 sw.ones64)) 4) sw.m60_64)
        forceNat (evalActiveSplSum sw.shP sw.shVal sw.m32_64 rP act 0) fun totSplV =>
        if Nat.beq (Nat.land totSplV sw.m38_64) totSplV then
          let pLoEff := Nat.add pNL (Nat.mul (Nat.mul 2 sw.R) totSplV)
          let pHiEff := Nat.add pNH (Nat.mul (Nat.mul 2 sw.R) (Nat.add totSplV (Nat.mul totPosHi sw.ones64)))
          let phi := sw.G.phi
          let S_main := Nat.mul (Nat.mul 6 sw.R) N
          let cU_lhs := Nat.add (Nat.add (Nat.mul (Nat.add sw.band smallCap) sw.D_val) sw.S_step) (Nat.mul sw.D_val totNegLo)
          let cU_rhs := Nat.add S_main B'
          let cL_lhs := Nat.add (Nat.add S_main sw.S_step) (Nat.mul sw.band sw.D_val)
          let lhsU := Nat.add (Nat.add (Nat.mul ctrV sw.D_val) (Nat.mul (Nat.mul 2 phi) tNH)) (Nat.mul cU_lhs sw.ones64)
          let rhsU := Nat.add (Nat.mul (Nat.mul 3 phi) pLoEff) (Nat.mul cU_rhs sw.ones64)
          let lhsL := Nat.add (Nat.mul (Nat.mul 3 phi) pHiEff) (Nat.mul cL_lhs sw.ones64)
          let rhsL := Nat.add (Nat.add (Nat.mul ctrV sw.D_val) (Nat.mul (Nat.mul 2 phi) tNL)) (Nat.mul B' sw.ones64)
          if Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsU) lhsU) sw.canonGuard63) sw.canonGuard63 &&
             Nat.beq (Nat.land (Nat.sub (Nat.add sw.guard63 rhsL) lhsL) sw.canonGuard63) sw.canonGuard63 then
            sweepHybridGrpInner sw act totNegLo totPosHi rem (Nat.add ki 1) (Nat.add rP 1) pL1 pH1 tL1 tH1 sc1 B'
          else none
        else none
      else none
    else none

noncomputable def sweepHybridGrpOuter (sw : HybridSweepGrpCtx) :
    ℕ → ℕ → BufCursorW → BufCursorW → BufCursorW → BufCursorW → SplCacheQ → ℕ →
    List (ChunkSplData × ChunkSplCache) → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | remSeg + 1, s, pL, pH, tL, tH, sc, B, chunks =>
    let segLen := Nat.shiftLeft 1 sw.shP
    let k0 := Nat.mul s segLen
    if Nat.ble sw.nKnots k0 then true
    else
      let len := Nat.min segLen (Nat.sub sw.nKnots k0)
      match loadActiveChunksGrp sw.G s chunks [] 0 0 with
      | none => false
      | some (chunks', act, totNegLo, totPosHi) =>
        if Nat.blt totNegLo (Nat.shiftLeft 1 24) && Nat.blt totPosHi (Nat.shiftLeft 1 24) then
          match sweepHybridGrpInner sw act totNegLo totPosHi len k0 0 pL pH tL tH sc B with
          | none => false
          | some (pL', pH', tL', tH', sc', B') =>
            sweepHybridGrpOuter sw remSeg (Nat.add s 1) pL' pH' tL' tH' sc' B' chunks'
        else false

theorem chunkSplVal_lt_2_47 {cs : ChunkSplData} {phi ki j : ℕ}
    (hbY : cs.bY ≤ 30) (hshV : cs.shVal ≤ 16) :
    chunkSplVal cs phi ki j < 2 ^ 47 := by
  unfold chunkSplVal; dsimp only; split_ifs
  · decide
  · have hy : ∀ p, chunkY cs phi p j < 2 ^ 30 := fun p => by
      unfold chunkY; rw [Nat.and_two_pow_sub_one_eq_mod]
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hbY)
    have hr : ki &&& (2 ^ cs.shP - 1) < 2 ^ cs.shP := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
    have hdy : ((chunkY cs phi (ki >>> cs.shP - cs.s0 + 1) j - chunkY cs phi (ki >>> cs.shP - cs.s0) j) *
        (ki &&& (2 ^ cs.shP - 1))) >>> cs.shP < 2 ^ 30 := by
      rw [Nat.shiftRight_eq_div_pow]
      have h1 : (chunkY cs phi (ki >>> cs.shP - cs.s0 + 1) j - chunkY cs phi (ki >>> cs.shP - cs.s0) j) *
          (ki &&& (2 ^ cs.shP - 1)) < 2 ^ 30 * 2 ^ cs.shP :=
        Nat.mul_lt_mul'' (lt_of_le_of_lt (Nat.sub_le _ _) (hy _)) hr
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm (2 ^ 30)] at h1)
    have hsum : chunkY cs phi (ki >>> cs.shP - cs.s0) j +
        ((chunkY cs phi (ki >>> cs.shP - cs.s0 + 1) j - chunkY cs phi (ki >>> cs.shP - cs.s0) j) *
          (ki &&& (2 ^ cs.shP - 1))) >>> cs.shP < 2 ^ 31 := by
      have := hy (ki >>> cs.shP - cs.s0); omega
    rw [Nat.shiftLeft_eq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide) hshV) (by positivity)) (by decide)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 2048 in
theorem sweepHybridGrpOuter_sound_range {mm : ModMeta} {binLo : ℕ → ℕ}
    {Pfn Tfn : ℕ → ℕ → ℕ} {sw : HybridSweepGrpCtx} {shP shVal B0 sStart nSegs : ℕ}
    {splPairs : List (ChunkSplData × Finset ℕ)} {p0 t0 : BufCursorW}
    (hm : modMetaOK mm = true) (hb0_pos : 1 ≤ mm.b0)
    (h3nLo : 3 * (512 * mm.nTilesLo) ≤ 2 ^ mm.D_t3 ∨
      (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) < 3 * mm.b0 + 2 ^ mm.D_t3)
    (hshP : shP ≤ 10) (hshV : shVal ≤ 16) (hsP999 : (mm.last - mm.first) >>> shP < 999999)
    (hsEnd : sStart + nSegs ≤ ((mm.last - mm.first) >>> shP) + 1)
    (hspLen : splPairs.length < 64)
    (hVLo : ValidBinFn64 (2 ^ mm.rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + 512 * mm.nTilesLo)
    (hspl_meta : ∀ p ∈ splPairs, p.1.shP = shP ∧ p.1.shVal = shVal ∧ p.1.bY ≤ 30)
    (hP_b : ∀ (ki lN_lo lN_hi cPL cPH j : ℕ), ki < mm.last - mm.first + 1 → j < mm.G.phi →
      let N := (mm.first + ki) * mm.step
      (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) →
      (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ) →
      (cPL = 0 ∨ 16 * (2 * mm.b0 + (cPL - 1)) + 33 ≤ lN_lo >>> (44 - mm.rl)) →
      cPH = (if lN_hi >>> (48 - mm.rl) < 2 * mm.b0 then 0 else min (lN_hi >>> (48 - mm.rl) - 2 * mm.b0 + 1) (2 ^ mm.D_lo)) →
      let s := ki >>> shP
      let splSum := (splPairs.map fun p => chunkSplVal p.1 mm.G.phi ki j).sum
      let totNeg := (splPairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum
      let totPos := (splPairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum
      (((∑ t ∈ Finset.range cPL, t * Pfn t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, Pfn t j) + 2 * 2 ^ mm.rl * splSum : ℕ) : ℝ) -
        ((2 * 2 ^ mm.rl * totNeg : ℕ) : ℝ) ≤
        ((2 ^ mm.rl : ℕ) : ℝ) * (∑ p ∈ roughPairs mm.G.q N (grpRes mm.G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ∧
      ((2 ^ mm.rl : ℕ) : ℝ) * (∑ p ∈ roughPairs mm.G.q N (grpRes mm.G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        (((∑ t ∈ Finset.range cPH, t * Pfn t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, Pfn t j) +
          (((∑ t ∈ Finset.range cPH, Pfn t j) + 15) >>> 4) + 2 * 2 ^ mm.rl * (splSum + totPos) : ℕ) : ℝ))
    (hTfn : Tfn = conv2DGrp mm.G (conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo)
        (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (2 ^ mm.D_t3) (2 ^ mm.D_t3))
      (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (2 ^ mm.D_t3) (2 ^ mm.D_t3))
    (hPlt32 : ∀ t < 2 ^ mm.D_lo, ∀ j < mm.G.phi, Pfn t j < 2 ^ 32)
    (hTlt32 : ∀ t < 2 ^ mm.D_t3, ∀ j < mm.G.phi, Tfn t j < 2 ^ 32)
    (hsw : sw = ⟨mantissaPacked, mm.G, grpM mm.G, mm.rl, 2 ^ mm.rl, mm.b0, 2 ^ mm.D_lo, 2 ^ mm.D_t3,
      mm.first, mm.step, mm.last - mm.first + 1, mm.band, mm.sh, allBits mm.sh, shP, shVal,
      6 * (2 ^ mm.rl * mm.G.phi), 6 * 2 ^ mm.rl * mm.step, 64 * grpM mm.G,
      allBits (64 * grpM mm.G), allBits (64 * (64 * grpM mm.G)), allBits (4096 * (64 * grpM mm.G)),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 38), packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 62),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 63),
      packW 64 (grpM mm.G) (fun k => if grpIsCanon mm.G k then 2 ^ 63 else 0),
      packW 64 (grpM mm.G) (fun _ => 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 32 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 38 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 54 - 1),
      packW 64 (grpM mm.G) (fun _ => 2 ^ 60 - 1),
      grpSpline mm.grp, grpLen mm.grp, mkLaneMapGrp mm.G (laneOfGrp mm.G),
      mkLaneSpread 32 6 (64 * grpM mm.G) (grpM mm.G) mm.d_M⟩)
    (hp0 : BufCursorW64OK (grpM mm.G) (2 ^ mm.D_lo) (liftGrp mm.G Pfn)
      (packW (64 * grpM mm.G) (2 ^ mm.D_lo) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G Pfn t))) p0)
    (ht0 : BufCursorW64OK (grpM mm.G) (2 ^ mm.D_t3) (liftGrp mm.G Tfn)
      (packW (64 * grpM mm.G) (2 ^ mm.D_t3) (fun t => packW 32 (grpM mm.G) (liftGrp mm.G Tfn t))) t0) :
    let initChunks := splPairs.map fun p => (p.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache))
    sweepHybridGrpOuter sw nSegs sStart p0 p0 t0 t0 ⟨999999, 0, 0⟩ B0 initChunks = true →
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c →
      sStart * 2 ^ shP ≤ i - mm.first → i - mm.first < (sStart + nSegs) * 2 ^ shP → KnotOK c i := by
  obtain ⟨_, _, hrl12, hrl18, hdM, _, hDlo24, hDt324, hLoDt3, _, _, _,
    hfirst0, hstep0, hfl, hlast_up, hs999, hsh10, hDval23, h3phi2b, h2phi3b, hband20, hstep24, h3b25, hvd, hcls_meta⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl
  set nBinsLo := 2 ^ mm.D_lo; set nBinsT := 2 ^ mm.D_t3; set nKnots := mm.last - mm.first + 1
  set D_val := 6 * (R * phi); set S_step := 6 * R * mm.step
  have hM0 : 0 < M := grpM_pos hG
  have hphi0 : 0 < phi := grpPhi_pos hG
  have hR0 : 0 < R := by positivity
  have hR_le : R ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hrl18
  have hnLo24 : nBinsLo < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hDlo24
  have hnT24 : nBinsT < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hDt324
  have hLiftP32 : ∀ t < nBinsLo, ∀ k < M, liftGrp G Pfn t k < 2 ^ 32 := fun t ht k _ => by
    unfold liftGrp; split_ifs with hc; exact hPlt32 t ht _ (grpKIdx_grpJOfK hG hc).2; decide
  have hLiftT32 : ∀ t < nBinsT, ∀ k < M, liftGrp G Tfn t k < 2 ^ 32 := fun t ht k _ => by
    unfold liftGrp; split_ifs with hc; exact hTlt32 t ht _ (grpKIdx_grpJOfK hG hc).2; decide
  set XP := packW (64 * M) nBinsLo (fun t => packW 32 M (liftGrp G Pfn t))
  set XT := packW (64 * M) nBinsT (fun t => packW 32 M (liftGrp G Tfn t))
  have hSplLt64 : ∀ ki k, (splPairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi ki j) 0 k).sum < 2 ^ 64 := fun ki k => by
    have hsum_le : ∀ (l : List (ChunkSplData × Finset ℕ)), (∀ p ∈ l, p.1.bY ≤ 30 ∧ p.1.shVal ≤ 16) →
        (l.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi ki j) 0 k).sum ≤ l.length * 2 ^ 47 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hl a List.mem_cons_self
        have h1 : liftGrp G (fun _ j => chunkSplVal a.1 phi ki j) 0 k ≤ 2 ^ 47 := by
          unfold liftGrp; split_ifs; exact le_of_lt (chunkSplVal_lt_2_47 ha.1 ha.2); exact Nat.zero_le _
        have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)); omega
    have hle := hsum_le splPairs (fun p hp => ⟨(hspl_meta p hp).2.2, (hspl_meta p hp).2.1 ▸ hshV⟩)
    calc (splPairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi ki j) 0 k).sum
        ≤ splPairs.length * 2 ^ 47 := hle
      _ < 64 * 2 ^ 47 := Nat.mul_lt_mul_of_pos_right hspLen (by decide)
      _ < 2 ^ 64 := by decide
  have hInner : ∀ s act totNegLo totPosHi,
      totNegLo < 2 ^ 24 → totPosHi < 2 ^ 24 →
      totNegLo = (splPairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum →
      totPosHi = (splPairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum →
      (∀ r < 2 ^ shP, evalActiveSplSum shP shVal (packW 64 M (fun _ => 2 ^ 32 - 1)) r act 0 =
        packW 64 M (fun k => (splPairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi (s * 2 ^ shP + r) j) 0 k).sum)) →
      ∀ rem ki rP pL pH tL tH sc B pL' pH' tL' tH' sc' B_out,
        ki = s * 2 ^ shP + rP → rP + rem ≤ 2 ^ shP → ki + rem ≤ nKnots →
        BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pL → BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pH →
        BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tL → BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tH →
        SplCacheQGrpOK mm.grp G (laneOfGrp G) sc →
        sweepHybridGrpInner sw act totNegLo totPosHi rem ki rP pL pH tL tH sc B = some (pL', pH', tL', tH', sc', B_out) →
        BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pL' ∧ BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pH' ∧
        BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tL' ∧ BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tH' ∧
        SplCacheQGrpOK mm.grp G (laneOfGrp G) sc' ∧
        ∀ k < rem, ∀ c < 924, clsQ c = G.q → KnotOK c (mm.first + (ki + k)) := by
    intro s act totNegLo totPosHi hNeg24 hPos24 hNeg_eq hPos_eq hevAct rem
    induction rem with
    | zero =>
      intro ki rP pL pH tL tH sc B pL' pH' tL' tH' sc' B_out _ _ _ hpL hpH htL htH hsc hok
      unfold sweepHybridGrpInner at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hok
      exact ⟨hpL, hpH, htL, htH, hsc, fun _ h => by omega⟩
    | succ rem ih =>
      intro ki rP pL pH tL tH sc B pL' pH' tL' tH' sc' B_out hki hrP hki_le hpL hpH htL htH hsc hok
      have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hND : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
      have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      have hNShl : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
      unfold sweepHybridGrpInner at hok; rw [hsw] at hok; dsimp only at hok
      simp only [hsh1, hNA, hNS, hNM, hND, hNR, hNL, hNMin, hNShl, ite_natBlt, forceFastLog_eq, forceNat_eq] at hok
      set N := (mm.first + ki) * mm.step
      have hN1 : 1 ≤ N := Nat.mul_pos (by omega) hstep0
      have hN_le : N ≤ mm.last * mm.step := Nat.mul_le_mul_right mm.step (by omega)
      have hN_up : N ≤ upper := le_trans hN_le (by rw [Nat.mul_comm]; exact hlast_up)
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
      cases hAPL : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cPL pL with
      | none => rw [hAPL] at hok; cases hok
      | some pL1 =>
      rw [hAPL] at hok; dsimp only at hok
      cases hAPH : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cPH pH with
      | none => rw [hAPH] at hok; cases hok
      | some pH1 =>
      rw [hAPH] at hok; dsimp only at hok
      cases hATL : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cTL tL with
      | none => rw [hATL] at hok; cases hok
      | some tL1 =>
      rw [hATL] at hok; dsimp only at hok
      cases hATH : advanceCursorToW64 (64 * M) (allBits (64 * M)) (allBits (64 * (64 * M)))
          (allBits (4096 * (64 * M))) (packW 64 M fun _ => 2 ^ 64 - 2 ^ 38)
          (packW 64 M fun _ => 2 ^ 64 - 2 ^ 62) (mkLaneSpread 32 6 (64 * M) M mm.d_M) cTH tH with
      | none => rw [hATH] at hok; cases hok
      | some tH1 =>
      rw [hATH] at hok; dsimp only at hok
      obtain ⟨hpL_pos, hOPL⟩ := advanceCursorToW64_sound hM0 hdM hnLo24 hLiftP32 hcPL_le hpL hAPL
      obtain ⟨hpH_pos, hOPH⟩ := advanceCursorToW64_sound hM0 hdM hnLo24 hLiftP32 hcPH_le hpH hAPH
      obtain ⟨htL_pos, hOTL⟩ := advanceCursorToW64_sound hM0 hdM hnT24 hLiftT32 hcTL_le htL hATL
      obtain ⟨htH_pos, hOTH⟩ := advanceCursorToW64_sound hM0 hdM hnT24 hLiftT32 hcTH_le htH hATH
      split at hok; swap; · cases hok
      rename_i hchkCW
      simp only [Bool.and_eq_true, Nat.beq_eq] at hchkCW
      obtain ⟨⟨⟨⟨⟨⟨⟨hPLc, hPHc⟩, hTLc⟩, hTHc⟩, hPLw⟩, hPHw⟩, hTLw⟩, hTHw⟩ := hchkCW
      set sR := ki >>> mm.sh; set rR := ki &&& allBits mm.sh
      cases hRS : refreshSplQ (grpSpline mm.grp) (grpLen mm.grp) sR (mkLaneMapGrp G (laneOfGrp G)) sc with
      | none => rw [hRS] at hok; cases hok
      | some sc1 =>
      rw [hRS] at hok; dsimp only at hok
      have hsR_lt : sR < 999999 := by
        dsimp [sR]; rw [Nat.shiftRight_eq_div_pow]
        have h1 : ki / 2 ^ mm.sh ≤ (mm.last - mm.first) / 2 ^ mm.sh := Nat.div_le_div_right (by omega)
        rw [← Nat.shiftRight_eq_div_pow] at h1; omega
      have hrR_lt : rR < 2 ^ mm.sh := by dsimp [rR]; rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
      obtain ⟨hSC1, hSC1a⟩ := refreshSplQGrp_sound hG hsR_lt hsc hRS
      have hSC1' : sc1.y0 = packW 64 M (liftGrp G (fun _ j => (grpSpline mm.grp >>> (32 * (grpLen mm.grp * sR + laneOfGrp G j))) &&& 0xffffffff) 0) ∧
          sc1.dy = packW 64 M (liftGrp G (fun _ j => ((grpSpline mm.grp >>> (32 * (grpLen mm.grp * (sR + 1) + laneOfGrp G j))) &&& 0xffffffff) -
            ((grpSpline mm.grp >>> (32 * (grpLen mm.grp * sR + laneOfGrp G j))) &&& 0xffffffff)) 0) ∧
          (∀ j < phi, ((grpSpline mm.grp >>> (32 * (grpLen mm.grp * (sR + 1) + laneOfGrp G j))) &&& 0xffffffff) < 2 ^ 25) ∧
          (∀ j < phi, ((grpSpline mm.grp >>> (32 * (grpLen mm.grp * sR + laneOfGrp G j))) &&& 0xffffffff) ≤
            ((grpSpline mm.grp >>> (32 * (grpLen mm.grp * (sR + 1) + laneOfGrp G j))) &&& 0xffffffff)) := by
        rcases hSC1 with h9 | hgood
        · exact absurd (hSC1a.symm.trans h9) (by omega)
        · rwa [hSC1a] at hgood
      set lim := 16 * (N - mm.step) * (D_val * D_val)
      set B1 := (B + lim / B) >>> 1
      set B' := if lim < B1 * B1 then lim / B1 else B1
      split at hok; swap; · cases hok
      rename_i hBok
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hBok
      obtain ⟨hB2_le, hB50⟩ := hBok
      set fCntPL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPL, liftGrp G Pfn t k
      set fWPL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPL, t * liftGrp G Pfn t k
      set fCntPH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPH, liftGrp G Pfn t k
      set fWPH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cPH, t * liftGrp G Pfn t k
      set fCntTL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTL, liftGrp G Tfn t k
      set fWTL : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTL, t * liftGrp G Tfn t k
      set fCntTH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTH, liftGrp G Tfn t k
      set fWTH : ℕ → ℕ := fun k => ∑ t ∈ Finset.range cTH, t * liftGrp G Tfn t k
      have hpL_c : pL1.cnt = packW 64 M fCntPL := by simpa [hpL_pos] using hOPL.2.1
      have hpL_w : pL1.wsum = packW 64 M fWPL := by simpa [hpL_pos] using hOPL.2.2.1
      have hpH_c : pH1.cnt = packW 64 M fCntPH := by simpa [hpH_pos] using hOPH.2.1
      have hpH_w : pH1.wsum = packW 64 M fWPH := by simpa [hpH_pos] using hOPH.2.2.1
      have htL_c : tL1.cnt = packW 64 M fCntTL := by simpa [htL_pos] using hOTL.2.1
      have htL_w : tL1.wsum = packW 64 M fWTL := by simpa [htL_pos] using hOTL.2.2.1
      have htH_c : tH1.cnt = packW 64 M fCntTH := by simpa [htH_pos] using hOTH.2.1
      have htH_w : tH1.wsum = packW 64 M fWTH := by simpa [htH_pos] using hOTH.2.2.1
      have hbcPL : ∀ k < M, fCntPL k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [hpL_pos] using hOPL.2.2.2.1 k hk : fCntPL k < 2 ^ 38).trans (by decide)) (by rw [← hpL_c]; exact hPLc)
      have hbcPH : ∀ k < M, fCntPH k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [hpH_pos] using hOPH.2.2.2.1 k hk : fCntPH k < 2 ^ 38).trans (by decide)) (by rw [← hpH_c]; exact hPHc)
      have hbcTL : ∀ k < M, fCntTL k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [htL_pos] using hOTL.2.2.2.1 k hk : fCntTL k < 2 ^ 38).trans (by decide)) (by rw [← htL_c]; exact hTLc)
      have hbcTH : ∀ k < M, fCntTH k < 2 ^ 32 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [htH_pos] using hOTH.2.2.2.1 k hk : fCntTH k < 2 ^ 38).trans (by decide)) (by rw [← htH_c]; exact hTHc)
      have hbwPL : ∀ k < M, fWPL k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [hpL_pos] using hOPL.2.2.2.2.1 k hk : fWPL k < 2 ^ 62).trans (by decide)) (by rw [← hpL_w]; exact hPLw)
      have hbwPH : ∀ k < M, fWPH k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [hpH_pos] using hOPH.2.2.2.2.1 k hk : fWPH k < 2 ^ 62).trans (by decide)) (by rw [← hpH_w]; exact hPHw)
      have hbwTL : ∀ k < M, fWTL k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [htL_pos] using hOTL.2.2.2.2.1 k hk : fWTL k < 2 ^ 62).trans (by decide)) (by rw [← htL_w]; exact hTLw)
      have hbwTH : ∀ k < M, fWTH k < 2 ^ 54 := packW64_and_allBits_eq_self (by decide)
        (fun k hk => (by simpa [htH_pos] using hOTH.2.2.2.2.1 k hk : fWTH k < 2 ^ 62).trans (by decide)) (by rw [← htH_w]; exact hTHw)
      have hrP_lt : rP < 2 ^ shP := by omega
      have hki_sP : ki >>> shP = s := by
        rw [hki, Nat.shiftRight_eq_div_pow, Nat.mul_comm s, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hrP_lt, Nat.add_zero]
      set fTotSpl : ℕ → ℕ := fun k => (splPairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi ki j) 0 k).sum
      have htotSpl_eq : evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0 = packW 64 M fTotSpl := by
        simpa [hki, fTotSpl] using hevAct rP hrP_lt
      cases hchkSpl : Nat.beq (evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0 &&&
          packW 64 M fun _ => 2 ^ 38 - 1) (evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0) with
      | false => rw [hchkSpl] at hok; cases hok
      | true =>
        rw [hchkSpl] at hok; simp only [ite_true] at hok
        have htotSpl38 : ∀ k < M, fTotSpl k < 2 ^ 38 :=
          packW64_and_allBits_eq_self (by decide) (fun k _ => hSplLt64 ki k) (by rw [← htotSpl_eq]; exact Nat.beq_eq.mp hchkSpl)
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
        set fPLoEff : ℕ → ℕ := fun k => fPNL k + 2 * R * fTotSpl k
        set fPHiEff : ℕ → ℕ := fun k => fPNH k + 2 * R * (fTotSpl k + totPosHi)
        set S_main := 6 * R * N
        set cU_lhs := (mm.band + smallCap) * D_val + S_step + D_val * totNegLo
        set cU_rhs := S_main + B'
        set cL_lhs := S_main + S_step + mm.band * D_val
        set fLhsU : ℕ → ℕ := fun k => fCtr k * D_val + (2 * phi) * fTNH k + cU_lhs
        set fRhsU : ℕ → ℕ := fun k => (3 * phi) * fPLoEff k + cU_rhs
        set fLhsL : ℕ → ℕ := fun k => (3 * phi) * fPHiEff k + cL_lhs
        set fRhsL : ℕ → ℕ := fun k => fCtr k * D_val + (2 * phi) * fTNL k + B'
        have hpNL_eq : pL1.wsum + (2 * mm.b0) * pL1.cnt = packW 64 M fPNL := by
          rw [hpL_w, hpL_c, Nat.mul_comm (2 * mm.b0), packW64_mul_const, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNL]; ring
        have hpHc_eq : ((pH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1) =
            packW 64 M (fun k => (fCntPH k + 15) >>> 4) := by
          rw [hpH_c, packW64_const_mul_ones, packW_add]
          exact packW64_shiftRight_and_mask (sh := 4) (b := 60) (by decide) (fun k hk => by have := hbcPH k hk; omega)
        have hpNH_eq : pH1.wsum + (2 * mm.b0 + 2) * pH1.cnt + (((pH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1) =
            packW 64 M fPNH := by
          rw [hpH_w, hpHc_eq, hpH_c, Nat.mul_comm (2 * mm.b0 + 2), packW64_mul_const, packW_add, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPNH]; ring
        have htNL_eq : tL1.wsum + (3 * mm.b0) * tL1.cnt = packW 64 M fTNL := by
          rw [htL_w, htL_c, Nat.mul_comm (3 * mm.b0), packW64_mul_const, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fTNL]; ring
        have htHc_eq : ((tH1.cnt + 15 * packW 64 M (fun _ => 1)) >>> 4) &&& packW 64 M (fun _ => 2 ^ 60 - 1) =
            packW 64 M (fun k => (fCntTH k + 15) >>> 4) := by
          rw [htH_c, packW64_const_mul_ones, packW_add]
          exact packW64_shiftRight_and_mask (sh := 4) (b := 60) (by decide) (fun k hk => by have := hbcTH k hk; omega)
        have htNH_eq : tH1.wsum + (3 * mm.b0 + 3) * tH1.cnt + (((tH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1) =
            packW 64 M fTNH := by
          rw [htH_w, htHc_eq, htH_c, Nat.mul_comm (3 * mm.b0 + 3), packW64_mul_const, packW_add, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fTNH]; ring
        have hpLoEff_eq : (pL1.wsum + 2 * mm.b0 * pL1.cnt) + 2 * R * evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0 =
            packW 64 M fPLoEff := by
          rw [hpNL_eq, htotSpl_eq, Nat.mul_comm (2 * R), packW64_mul_const, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPLoEff]; ring
        have hpHiEff_eq : (pH1.wsum + (2 * mm.b0 + 2) * pH1.cnt + (((pH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1)) +
            2 * R * (evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0 + totPosHi * packW 64 M fun _ => 1) =
            packW 64 M fPHiEff := by
          rw [hpNH_eq, htotSpl_eq, packW64_const_mul_ones, packW_add, Nat.mul_comm (2 * R), packW64_mul_const, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fPHiEff]; ring
        have hphi105 : phi ≤ 105 := by
          obtain ⟨_, hq105, _, _, hinj, _, _⟩ := validDlog_facts hvd
          have hcard : (Finset.range phi).card ≤ (Finset.range G.q).card :=
            Finset.card_le_card_of_injOn (grpRes G)
              (fun j _ => Finset.mem_range.mpr (by unfold grpRes; exact Nat.mod_lt _ (by have := hG.1; omega)))
              (fun j1 hj1 j2 hj2 heq => hinj j1 (Finset.mem_range.mp hj1) j2 (Finset.mem_range.mp hj2) heq)
          simp only [Finset.card_range] at hcard; omega
        have hDval23' : D_val < 2 ^ 23 := by dsimp [D_val]; rw [← Nat.mul_assoc]; exact hDval23
        have hSmain : S_main < 2 ^ 59 := by
          calc 6 * R * N ≤ 6 * 2 ^ 18 * upper := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hR_le) hN_up
            _ < 2 ^ 59 := by unfold upper; decide
        have hSstep : S_step < 2 ^ 46 := by
          calc 6 * R * mm.step < 6 * 2 ^ 18 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_left hstep24 (by positivity) |>.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hR_le))
            _ < 2 ^ 46 := by decide
        have hLhsU63 : ∀ k < M, fLhsU k < 2 ^ 63 := fun k hk => by
          have h1 : fCtr k * D_val < 2 ^ 37 * 2 ^ 23 := Nat.mul_lt_mul'' (hctr_lt37 k hk) hDval23'
          have h2 : (2 * phi) * fTNH k < 2 ^ 62 := by
            have ha : (2 * phi) * fWTH k < 210 * 2 ^ 54 := Nat.mul_lt_mul_of_le_of_lt (by omega) (hbwTH k hk) (by positivity)
            have hb : (2 * phi) * ((3 * mm.b0 + 3) * fCntTH k) < 2 ^ 27 * 2 ^ 32 := by
              rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul'' h2phi3b (hbcTH k hk)
            have hc : (2 * phi) * ((fCntTH k + 15) >>> 4) < 210 * 2 ^ 32 := by
              have hsr : (fCntTH k + 15) >>> 4 < 2 ^ 32 := by have := hbcTH k hk; rw [Nat.shiftRight_eq_div_pow]; omega
              exact Nat.mul_lt_mul_of_le_of_lt (by omega) hsr (by positivity)
            dsimp [fTNH]; rw [Nat.mul_add, Nat.mul_add]; omega
          have h3 : (mm.band + smallCap) * D_val < (2 ^ 20 + 1000000) * 2 ^ 23 := by
            unfold smallCap; exact Nat.mul_lt_mul'' (by omega) hDval23'
          have h4 : D_val * totNegLo < 2 ^ 23 * 2 ^ 24 := Nat.mul_lt_mul'' hDval23' hNeg24
          dsimp [fLhsU, cU_lhs]; omega
        have hRhsU63 : ∀ k < M, fRhsU k < 2 ^ 63 := fun k hk => by
          have ha : (3 * phi) * fWPL k < 315 * 2 ^ 54 := Nat.mul_lt_mul_of_le_of_lt (by omega) (hbwPL k hk) (by positivity)
          have hb : (3 * phi) * ((2 * mm.b0) * fCntPL k) < 2 ^ 27 * 2 ^ 32 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul'' (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h3phi2b) (hbcPL k hk)
          have hc : (3 * phi) * (2 * R * fTotSpl k) = D_val * fTotSpl k := by dsimp [D_val]; ring
          have hd : D_val * fTotSpl k < 2 ^ 23 * 2 ^ 38 := Nat.mul_lt_mul'' hDval23' (htotSpl38 k hk)
          dsimp [fRhsU, fPLoEff, fPNL, cU_rhs]; rw [Nat.mul_add, Nat.mul_add, hc]; omega
        have hLhsL63 : ∀ k < M, fLhsL k < 2 ^ 63 := fun k hk => by
          have ha : (3 * phi) * fWPH k < 315 * 2 ^ 54 := Nat.mul_lt_mul_of_le_of_lt (by omega) (hbwPH k hk) (by positivity)
          have hb : (3 * phi) * ((2 * mm.b0 + 2) * fCntPH k) < 2 ^ 27 * 2 ^ 32 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul'' h3phi2b (hbcPH k hk)
          have hc : (3 * phi) * ((fCntPH k + 15) >>> 4) < 315 * 2 ^ 32 := by
            have hsr : (fCntPH k + 15) >>> 4 < 2 ^ 32 := by have := hbcPH k hk; rw [Nat.shiftRight_eq_div_pow]; omega
            exact Nat.mul_lt_mul_of_le_of_lt (by omega) hsr (by positivity)
          have hd : (3 * phi) * (2 * R * (fTotSpl k + totPosHi)) = D_val * (fTotSpl k + totPosHi) := by dsimp [D_val]; ring
          have he : D_val * (fTotSpl k + totPosHi) < 2 ^ 23 * (2 ^ 38 + 2 ^ 24) := Nat.mul_lt_mul'' hDval23' (by have := htotSpl38 k hk; omega)
          have hf : mm.band * D_val < 2 ^ 20 * 2 ^ 23 := Nat.mul_lt_mul'' hband20 hDval23'
          dsimp [fLhsL, fPHiEff, fPNH, cL_lhs]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, hd]; omega
        have hRhsL63 : ∀ k < M, fRhsL k < 2 ^ 63 := fun k hk => by
          have h1 : fCtr k * D_val < 2 ^ 37 * 2 ^ 23 := Nat.mul_lt_mul'' (hctr_lt37 k hk) hDval23'
          have ha : (2 * phi) * fWTL k < 210 * 2 ^ 54 := Nat.mul_lt_mul_of_le_of_lt (by omega) (hbwTL k hk) (by positivity)
          have hb : (2 * phi) * ((3 * mm.b0) * fCntTL k) < 2 ^ 27 * 2 ^ 32 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul'' (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h2phi3b) (hbcTL k hk)
          dsimp [fRhsL, fTNL]; rw [Nat.mul_add]; omega
        have hlhsU_eq : ((sc1.y0 + (((sc1.dy * rR) >>> mm.sh) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< 12) * D_val +
            (2 * phi) * (tH1.wsum + (3 * mm.b0 + 3) * tH1.cnt + (((tH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1)) +
            cU_lhs * packW 64 M (fun _ => 1) = packW 64 M fLhsU := by
          rw [hctrV_eq, htNH_eq, packW64_mul_const, Nat.mul_comm (2 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fLhsU]; ring
        have hrhsU_eq : (3 * phi) * ((pL1.wsum + 2 * mm.b0 * pL1.cnt) + 2 * R * evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0) +
            cU_rhs * packW 64 M (fun _ => 1) = packW 64 M fRhsU := by
          rw [hpLoEff_eq, Nat.mul_comm (3 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fRhsU]; ring
        have hlhsL_eq : (3 * phi) * ((pH1.wsum + (2 * mm.b0 + 2) * pH1.cnt + (((pH1.cnt + 15 * packW 64 M fun _ => 1) >>> 4) &&& packW 64 M fun _ => 2 ^ 60 - 1)) +
            2 * R * (evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) rP act 0 + totPosHi * packW 64 M fun _ => 1)) +
            cL_lhs * packW 64 M (fun _ => 1) = packW 64 M fLhsL := by
          rw [hpHiEff_eq, Nat.mul_comm (3 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fLhsL]; ring
        have hrhsL_eq : ((sc1.y0 + (((sc1.dy * rR) >>> mm.sh) &&& packW 64 M fun _ => 2 ^ 32 - 1)) <<< 12) * D_val +
            (2 * phi) * (tL1.wsum + 3 * mm.b0 * tL1.cnt) + B' * packW 64 M (fun _ => 1) = packW 64 M fRhsL := by
          rw [hctrV_eq, htNL_eq, packW64_mul_const, Nat.mul_comm (2 * phi), packW64_mul_const, packW64_const_mul_ones, packW_add, packW_add]
          unfold packW; refine Finset.sum_congr rfl fun k _ => by dsimp [fRhsL]; ring
        split at hok; swap; · cases hok
        rename_i hchkUL
        rw [← hsw] at hok
        simp only [Bool.and_eq_true, Nat.beq_eq] at hchkUL
        have hleU : ∀ j < phi, fLhsU (grpKIdx G j) ≤ fRhsU (grpKIdx G j) := by
          have h := hchkUL.1; rw [hrhsU_eq, hlhsU_eq, packW_add] at h
          exact packW64_guard_sub_bit_canon hG hRhsU63 hLhsU63 h
        have hleL : ∀ j < phi, fLhsL (grpKIdx G j) ≤ fRhsL (grpKIdx G j) := by
          have h := hchkUL.2; rw [hrhsL_eq, hlhsL_eq, packW_add] at h
          exact packW64_guard_sub_bit_canon hG hRhsL63 hLhsL63 h
        obtain ⟨hpL', hpH', htL', htH', hsc', hrest⟩ := ih (ki + 1) (rP + 1) pL1 pH1 tL1 tH1 sc1 B'
          pL' pH' tL' tH' sc' B_out (by omega) (by omega) (by omega) hOPL hOPH hOTL hOTH hSC1 hok
        refine ⟨hpL', hpH', htL', htH', hsc', fun k hk c hc hcq => ?_⟩
        cases k with
        | zero =>
          rw [Nat.add_zero]
          obtain ⟨hcphi, hcF, hcL, hcSt, hcBd, hcSh, hcGr, hcLn⟩ := hcls_meta c hc hcq
          have hA_b := clsA_bounds hc; rw [hcq] at hA_b
          obtain ⟨j, hj, hga⟩ := validDlog_surj hvd hA_b.1 hA_b.2
          have hln := hcLn j hj hga
          have hP_lane := hP_b ki lg.1 lg.2 cPL cPH j (by omega) hj hlog.1 hlog.2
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
                nlinarith only [hsumR, hlog.2, hdiv_gt, h2p]
              have hltN : binLo u + binLo v + binLo w < K_hi + 1 := by exact_mod_cast hltR
              dsimp [cTH]; split_ifs with hlt0
              · omega
              · by_cases hm' : K_hi - 3 * mm.b0 + 1 ≤ nBinsT
                · rw [Nat.min_eq_left hm']; omega
                · rw [Nat.min_eq_right (by omega)]
                  rcases h3nLo with h3a | h3b
                  · omega
                  · have hlogL := scaledLogSound (Nat.mul_pos (by omega) hstep0 : 0 < mm.last * mm.step)
                    rw [← fastLog_eq tableOK] at hlogL
                    have hlog_NL : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≤ Real.log ((mm.last * mm.step : ℕ) : ℝ) :=
                      Real.log_le_log (by positivity) (by exact_mod_cast le_trans huvw hN_le)
                    have hsumL : ((binLo u + binLo v + binLo w : ℕ) : ℝ) ≤ (R : ℝ) * Real.log ((mm.last * mm.step : ℕ) : ℝ) :=
                      le_trans hlt (mul_le_mul_of_nonneg_left hlog_NL (by positivity))
                    have hdivL : ((fastLog (mm.last * mm.step)).2 : ℝ) <
                        ((((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
                      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul _ (2 ^ (48 - mm.rl)) (by positivity)
                    rw [hls] at hlogL
                    have hltRL : ((binLo u + binLo v + binLo w : ℕ) : ℝ) < (((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1 := by
                      have h2p : (0 : ℝ) < ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by positivity
                      nlinarith only [hsumL, hlogL.2, hdivL, h2p]
                    have hltNL : binLo u + binLo v + binLo w < (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) + 1 := by exact_mod_cast hltRL
                    dsimp [nBinsT]; omega)
          have hTfn' : Tfn = conv2DGrp G (conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) nBinsT nBinsT) (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo) nBinsT nBinsT := hTfn
          dsimp only at hT_lane; rw [← hTfn'] at hT_lane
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
          have hEqSpl : fTotSpl (grpKIdx G j) = (splPairs.map fun p => chunkSplVal p.1 phi ki j).sum := by
            dsimp [fTotSpl]; congr 1; apply List.map_congr_left; intro p _
            exact liftGrp_grpKIdx hG (fun _ j0 => chunkSplVal p.1 phi ki j0) hj
          have hctr_eq : ctrVal c (mm.first + ki - clsFirst c) = fCtr (grpKIdx G j) := by
            rw [hcF, show mm.first + ki - mm.first = ki by omega]
            unfold ctrVal ctrOf; rw [hcGr, hcSh, hln]; dsimp only [fCtr]
            rw [liftGrp_grpKIdx hG (fun _ j0 => fy0 j0) hj, liftGrp_grpKIdx hG (fun _ j0 => fy1 j0 - fy0 j0) hj]
            dsimp only [fy0, fy1, sR, rR]
            rw [allBits_eq, show (1 <<< mm.sh) = 2 ^ mm.sh by rw [Nat.shiftLeft_eq, Nat.one_mul], Nat.shiftLeft_eq]
          have hN_eq : clsStep c * (mm.first + ki) = N := by rw [hcSt, Nat.mul_comm]
          set pLoNat := fPLoEff (grpKIdx G j) - 2 * R * totNegLo
          have hU_nat : ctrVal c (mm.first + ki - clsFirst c) * (6 * R * phi) + (2 * phi) * fTNH (grpKIdx G j) +
              ((clsBand c + smallCap) * (6 * R * phi) + 6 * R * clsStep c) ≤
              (3 * phi) * pLoNat + (6 * R * (clsStep c * (mm.first + ki)) + B') := by
            rw [hctr_eq, hN_eq, hcBd, hcSt]
            have h := hleU j hj; dsimp [fLhsU, fRhsU, cU_lhs, cU_rhs, S_main, S_step, D_val] at h
            have h6 : 6 * (R * phi) = 6 * R * phi := by ring
            have hD : 6 * R * phi * totNegLo = (3 * phi) * (2 * R * totNegLo) := by ring
            rw [h6] at h
            dsimp [pLoNat]
            by_cases hsub : 2 * R * totNegLo ≤ fPLoEff (grpKIdx G j)
            · rw [Nat.mul_sub]; omega
            · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
              have hlt : (3 * phi) * fPLoEff (grpKIdx G j) ≤ (3 * phi) * (2 * R * totNegLo) := Nat.mul_le_mul_left _ (by omega)
              omega
          have hL_nat : (3 * phi) * fPHiEff (grpKIdx G j) +
              (6 * R * (clsStep c * (mm.first + ki)) + 6 * R * clsStep c + clsBand c * (6 * R * phi)) ≤
              ctrVal c (mm.first + ki - clsFirst c) * (6 * R * phi) + (2 * phi) * fTNL (grpKIdx G j) + B' := by
            rw [hctr_eq, hN_eq, hcBd, hcSt]
            have h := hleL j hj; dsimp [fLhsL, fRhsL, cL_lhs, S_main, S_step, D_val] at h
            rw [show 6 * (R * phi) = 6 * R * phi by ring] at h; omega
          have hB_nat : B' * B' ≤ 16 * (clsStep c * (mm.first + ki) - clsStep c) * (6 * R * phi) * (6 * R * phi) := by
            rw [hN_eq, hcSt]; dsimp [lim, D_val] at hB2_le
            have : 16 * (N - mm.step) * (6 * (R * phi) * (6 * (R * phi))) =
                16 * (N - mm.step) * (6 * R * phi) * (6 * R * phi) := by ring
            omega
          have hpLo_real : (pLoNat : ℝ) ≤ (R : ℝ) * ∑ p ∈ roughPairs (clsQ c) (clsStep c * (mm.first + ki)) (clsA c), Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := by
            rw [hcq, hN_eq, ← hga]
            dsimp [pLoNat]
            by_cases hsub : 2 * R * totNegLo ≤ fPLoEff (grpKIdx G j)
            · rw [Nat.cast_sub hsub]
              have h1 := hP_lane.1
              rw [hki_sP, ← hNeg_eq] at h1
              dsimp [fPLoEff, fPNL]; rw [hEqPLw, hEqPLc, hEqSpl]; exact h1
            · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
              refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => ?_)
              have hp' := mem_roughPairs.mp hp
              have h1 := rough_ge_563 hp'.1; have h2 := rough_ge_563 hp'.2.1
              exact Real.log_nonneg (by exact_mod_cast Nat.mul_pos (by omega : 0 < p.1) (by omega : 0 < p.2))
          have hpHi_real : (R : ℝ) * ∑ p ∈ roughPairs (clsQ c) (clsStep c * (mm.first + ki)) (clsA c), Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (fPHiEff (grpKIdx G j) : ℝ) := by
            rw [hcq, hN_eq, ← hga]
            have h2 := hP_lane.2
            rw [hki_sP, ← hPos_eq] at h2
            dsimp [fPHiEff, fPNH]; rw [hEqPHw, hEqPHc, hEqSpl]; exact h2
          exact knotFit_lane_sound hc hR0 hcphi hphi0 (by rw [hcF]; omega)
            (by rw [hcL]; dsimp [nKnots] at hki_le; omega) (by rw [hN_eq]; exact hN_up)
            hB_nat hpLo_real hpHi_real
            (by rw [hcq, hN_eq, ← hga]; dsimp [fTNL]; rw [hEqTLw, hEqTLc]; exact hT_lane.1)
            (by rw [hcq, hN_eq, ← hga]; dsimp [fTNH]; rw [hEqTHw, hEqTHc]; exact hT_lane.2)
            hU_nat hL_nat
        | succ k' => simpa [show ki + 1 + k' = ki + (k' + 1) by omega] using hrest k' (by omega) c hc hcq
  have hOuter : ∀ remSeg s pL pH tL tH sc B (chunks : List (ChunkSplData × ChunkSplCache)),
      s + remSeg ≤ ((mm.last - mm.first) >>> shP) + 1 →
      chunks.map Prod.fst = splPairs.map Prod.fst →
      (∀ p ∈ chunks, p.1.shP = shP ∧ p.1.shVal = shVal ∧ ChunkSplCacheGrpOK G p.1 p.2) →
      BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pL → BufCursorW64OK M nBinsLo (liftGrp G Pfn) XP pH →
      BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tL → BufCursorW64OK M nBinsT (liftGrp G Tfn) XT tH →
      SplCacheQGrpOK mm.grp G (laneOfGrp G) sc →
      sweepHybridGrpOuter sw remSeg s pL pH tL tH sc B chunks = true →
      ∀ ki, s * 2 ^ shP ≤ ki → ki < nKnots → ki < (s + remSeg) * 2 ^ shP → ∀ c < 924, clsQ c = G.q → KnotOK c (mm.first + ki) := by
    intro remSeg; induction remSeg with
    | zero =>
      intro s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ki hge _ hlt2; rw [Nat.add_zero] at hlt2; omega
    | succ remSeg ih =>
      intro s pL pH tL tH sc B chunks hs hmap hchOK hpL hpH htL htH hsc hok ki hge hlt hlt2 c hc hcq
      have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNMin : ∀ a b, Nat.min a b = min a b := fun _ _ => rfl
      unfold sweepHybridGrpOuter at hok; rw [hsw] at hok; dsimp only at hok
      simp only [hsh1, hNA, hNS, hNM, hNMin, forceNat_eq] at hok
      by_cases hk0 : nKnots ≤ s * 2 ^ shP
      · omega
      · have hbf : Nat.ble nKnots (s * 2 ^ shP) = false := by
          cases h : Nat.ble nKnots (s * 2 ^ shP) with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hk0
        rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
        set len := min (2 ^ shP) (nKnots - s * 2 ^ shP)
        cases hla : loadActiveChunksGrp G s chunks [] 0 0 with
        | none => rw [hla] at hok; cases hok
        | some res =>
          rcases res with ⟨chunks', act, totNegLo, totPosHi⟩; rw [hla] at hok; dsimp only at hok
          split at hok; swap; · cases hok
          rename_i hnp24
          simp only [Bool.and_eq_true, Nat.blt_eq] at hnp24
          rw [← hsw] at hok
          cases hin : sweepHybridGrpInner sw act totNegLo totPosHi len (s * 2 ^ shP) 0 pL pH tL tH sc B with
          | none => rw [hin] at hok; cases hok
          | some res2 =>
            rcases res2 with ⟨pL', pH', tL', tH', sc', B'⟩; rw [hin] at hok; dsimp only at hok
            obtain ⟨hmap', hchOK', hnl, hph, hev⟩ := loadActiveChunksGrp_sound hG hshP (by omega) chunks [] 0 0 chunks' act totNegLo totPosHi
              hchOK (fun _ h => by cases h) hla
            have hnl' : totNegLo = (splPairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum := by
              rw [hnl, Nat.zero_add]; congr 1
              have h1 := congrArg (List.map (fun cs : ChunkSplData => if s < cs.s0 then 0 else chunkNegLo cs (s - cs.s0))) hmap
              simpa [List.map_map, Function.comp_def] using h1
            have hph' : totPosHi = (splPairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum := by
              rw [hph, Nat.zero_add]; congr 1
              have h1 := congrArg (List.map (fun cs : ChunkSplData => if s < cs.s0 then 0 else chunkPosHi cs (s - cs.s0))) hmap
              simpa [List.map_map, Function.comp_def] using h1
            have hev' : ∀ r < 2 ^ shP, evalActiveSplSum shP shVal (packW 64 M fun _ => 2 ^ 32 - 1) r act 0 =
                packW 64 M (fun k => (splPairs.map fun p => liftGrp G (fun _ j => chunkSplVal p.1 phi (s * 2 ^ shP + r) j) 0 k).sum) := fun r hr => by
              have h0 : (0 : ℕ) = packW 64 M (fun _ => 0) := by simp [packW]
              rw [h0, hev r hr (fun _ => 0)]; simp only [evalActiveSplSum, Nat.zero_add]
              unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
              have h1 := congrArg (List.map (fun cs : ChunkSplData => liftGrp G (fun _ j => chunkSplVal cs phi (s * 2 ^ shP + r) j) 0 k)) hmap
              simpa [List.map_map, Function.comp_def, phi] using congrArg List.sum h1
            obtain ⟨hpL', hpH', htL', htH', hsc', hseg_ok⟩ := hInner s act totNegLo totPosHi hnp24.1 hnp24.2 hnl' hph' hev'
              len (s * 2 ^ shP) 0 pL pH tL tH sc B pL' pH' tL' tH' sc' B' (by omega) (by dsimp [len]; omega) (by dsimp [len]; omega)
              hpL hpH htL htH hsc hin
            by_cases hseg : ki < (s + 1) * 2 ^ shP
            · have hmul : (s + 1) * 2 ^ shP = s * 2 ^ shP + 2 ^ shP := by ring
              simpa [show s * 2 ^ shP + (ki - s * 2 ^ shP) = ki by omega] using hseg_ok (ki - s * 2 ^ shP) (by dsimp [len]; omega) c hc hcq
            · exact ih (s + 1) pL' pH' tL' tH' sc' B' chunks' (by omega) (hmap'.trans hmap) hchOK' hpL' hpH' htL' htH' hsc' hok ki (by omega) hlt (by rwa [show s + 1 + remSeg = s + (remSeg + 1) by omega]) c hc hcq
  dsimp only; intro hok c hc hcq i hi1 hi2 hge_s hlt_s
  obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := hcls_meta c hc hcq
  have hsc0 : SplCacheQGrpOK mm.grp G (laneOfGrp G) ⟨999999, 0, 0⟩ := Or.inl rfl
  have hinit_map : (splPairs.map fun p => (p.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache))).map Prod.fst = splPairs.map Prod.fst := by
    simp [List.map_map]
  have hinit_ok : ∀ p ∈ splPairs.map (fun p => (p.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache))),
      p.1.shP = shP ∧ p.1.shVal = shVal ∧ ChunkSplCacheGrpOK G p.1 p.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hspl_meta q hq).1, (hspl_meta q hq).2.1, Or.inl rfl⟩
  have hki := hOuter nSegs sStart _ _ _ _ _ B0 _ hsEnd hinit_map hinit_ok hp0 hp0 ht0 ht0 hsc0 hok
    (i - mm.first) hge_s (by rw [hcF] at hi1; rw [hcL] at hi2; dsimp [nKnots]; omega) hlt_s c hc hcq
  rwa [show mm.first + (i - mm.first) = i by rw [hcF] at hi1; omega] at hki

private noncomputable def canonGuard63Go (G : GrpDesc) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let v := if grpIsCanon G k then Nat.shiftLeft 1 (Nat.add (Nat.mul 64 k) 63) else 0
    canonGuard63Go G k (Nat.add acc v)

theorem canonGuard63Go_eq (G : GrpDesc) :
    ∀ n acc, canonGuard63Go G n acc = acc + packW 64 n (fun k => if grpIsCanon G k then 2 ^ 63 else 0)
  | 0, acc => by simp [canonGuard63Go, packW]
  | n + 1, acc => by
    unfold canonGuard63Go; rw [canonGuard63Go_eq]
    simp only [packW, Finset.sum_range_succ]
    change acc + (if grpIsCanon G n = true then 1 <<< (64 * n + 63) else 0) + _ = acc + (_ + _)
    split_ifs
    · rw [Nat.shiftLeft_eq, Nat.one_mul, pow_add, ← pow_mul, Nat.mul_comm 64 n]; ring
    · simp

end TA31D
