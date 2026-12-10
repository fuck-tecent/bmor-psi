import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine9

namespace TA31D

private noncomputable def canonGuard63Go2 (G : GrpDesc) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let v := if grpIsCanon G k then Nat.shiftLeft 1 (Nat.add (Nat.mul 64 k) 63) else 0
    canonGuard63Go2 G k (Nat.add acc v)

private theorem canonGuard63Go2_eq (G : GrpDesc) :
    ∀ n acc, canonGuard63Go2 G n acc = acc + packW 64 n (fun k => if grpIsCanon G k then 2 ^ 63 else 0)
  | 0, acc => by simp [canonGuard63Go2, packW]
  | n + 1, acc => by
    unfold canonGuard63Go2; rw [canonGuard63Go2_eq]
    simp only [packW, Finset.sum_range_succ]
    change acc + (if grpIsCanon G n = true then 1 <<< (64 * n + 63) else 0) + _ = acc + (_ + _)
    split_ifs
    · rw [Nat.shiftLeft_eq, Nat.one_mul, pow_add, ← pow_mul, Nat.mul_comm 64 n]; ring
    · simp

private def pairOpt {α β : Type _} (x : Option α) (y : Option β) : Option (α × β) :=
  match x with | none => none | some a => match y with | none => none | some b => some (a, b)

private theorem pairOpt_eq_some {α β : Type _} {x : Option α} {y : Option β} {a : α} {b : β}
    (h : pairOpt x y = some (a, b)) : x = some a ∧ y = some b := by
  cases x <;> cases y <;> simp_all [pairOpt]

private noncomputable def accumChunkPFast (mm : ModMeta) (fmLo : FoldGrpMasks) (Hlo32 maskLoP P_acc Hc16 bC nTilesC : ℕ) : ℕ :=
  let M := grpM mm.G
  let S := Nat.mul 64 M
  let nBinsLo := Nat.shiftLeft 1 mm.D_lo
  forceNat (allBitsRaw (Nat.mul nBinsLo S)) fun maskAll =>
  forceExpCtx (mkExp16to32Ctx M mm.d_M) fun expCtx =>
  forceNat (expand16to32Range expCtx nTilesC 12 Hc16) fun Hc32 =>
  forceNat (Nat.land (Nat.mul Hlo32 Hc32) maskAll) fun Pc_trunc =>
  forceNat (Nat.add (Nat.land Pc_trunc maskLoP) (Nat.land (Nat.shiftRight Pc_trunc (Nat.mul 32 M)) maskLoP)) fun Pc_raw =>
  forceNat (foldGrp fmLo Pc_raw) fun Pc =>
  let sh := Nat.sub bC mm.b0
  Nat.land (Nat.add P_acc (Nat.shiftLeft (Nat.mul 2 Pc) (Nat.mul sh S))) maskAll

private theorem accumChunkPFast_eq (mm : ModMeta) (fmLo : FoldGrpMasks) (Hlo32 maskLoP P_acc Hc16 bC nTilesC : ℕ) :
    accumChunkPFast mm fmLo Hlo32 maskLoP P_acc Hc16 bC nTilesC =
      accumChunkP mm fmLo Hlo32 maskLoP P_acc Hc16 bC nTilesC := by
  unfold accumChunkPFast accumChunkP
  simp only [forceNat_eq, forceExpCtx_eq]

private noncomputable def buildHybridCursorsNoSplit (mm : ModMeta) (rp : RcmFastParams) (rough57 bDir nTilesDir mT26 mT2 nBlkP nBlkT : ℕ) :
    Option (BufCursorW × BufCursorW) :=
  let M := grpM mm.G; let S := Nat.mul 64 M
  let nBinsLo := Nat.shiftLeft 1 mm.D_lo; let nBinsT := Nat.shiftLeft 1 mm.D_t3
  forceNat (buildHlo32StrideGrp mm rough57) fun Hlo32 =>
  forceNat (Nat.land (Nat.mul Hlo32 Hlo32) (allBitsRaw (Nat.mul nBinsLo S))) fun Plo_trunc =>
  forceNat (repK mm.D_lo (allBitsRaw (Nat.mul 32 M)) S) fun maskLoP =>
  forceFoldGrpMasks (mkFoldGrpMasksFast mm.G mm.D_lo maskLoP) fun fmLo =>
  forceNat (Nat.add (Nat.land Plo_trunc maskLoP) (Nat.land (Nat.shiftRight Plo_trunc (Nat.mul 32 M)) maskLoP)) fun P_lo_raw =>
  forceNat (foldGrp fmLo P_lo_raw) fun P_lo =>
  let pAllOpt : Option ℕ :=
    if Nat.beq nTilesDir 0 then some P_lo
    else
      match buildChunkHc16Fast mm rp rough57 bDir nTilesDir with
      | none => none
      | some Hc16 => some (accumChunkPFast mm fmLo Hlo32 maskLoP P_lo Hc16 bDir nTilesDir)
  match pAllOpt with
  | none => none
  | some P_all_raw =>
    forceNat P_all_raw fun P_all =>
    forceNat (repK mm.D_lo (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 15)) 32)
      (allBitsRaw (Nat.mul 32 M))) S) fun mTop15 =>
    if Nat.beq (Nat.land P_lo mTop15) 0 then
      forceNat (Nat.land P_lo (allBitsRaw (Nat.mul nBinsT S))) fun Plo_cut =>
      forceNat (Nat.land (Nat.mul Plo_cut Hlo32) (allBitsRaw (Nat.mul nBinsT S))) fun T_trunc =>
      forceNat (repK mm.D_t3 (allBitsRaw (Nat.mul 32 M)) S) fun maskLoT =>
      forceNat (Nat.add (Nat.land T_trunc maskLoT) (Nat.land (Nat.shiftRight T_trunc (Nat.mul 32 M)) maskLoT)) fun T_raw =>
      forceFoldGrpMasks (mkFoldGrpMasksFast mm.G mm.D_t3 maskLoT) fun fmT =>
      forceNat (foldGrp fmT T_raw) fun T_3 =>
        pairOpt (fastInitCursorOpt S M mm.d_M mT26 mT2 nBlkP P_all)
          (fastInitCursorOpt S M mm.d_M mT26 mT2 nBlkT T_3)
    else none

set_option maxHeartbeats 1600000 in
private theorem buildHybridCursorsNoSplit_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 bDir nTilesDir nBlkP nBlkT : ℕ}
    {p0 t0 : BufCursorW}
    (hf : rcmFastOK mm rp = true)
    (h2nLo : 2 * (512 * mm.nTilesLo) ≤ 2 ^ mm.D_lo)
    (hnBlkP : 4096 * nBlkP ≤ 2 ^ mm.D_lo)
    (hnBlkT : 4096 * nBlkT ≤ 2 ^ mm.D_t3)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hres : buildHybridCursorsNoSplit mm rp rough57 bDir nTilesDir
      (packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 38))
      (packW 64 (grpM mm.G) (fun _ => 2 ^ 64 - 2 ^ 62))
      nBlkP nBlkT = some (p0, t0)) :
    let G := mm.G; let M := grpM G; let phi := G.phi; let R := 2 ^ mm.rl
    let binLo := binHloStride mm.rl
    let fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo
    let dirChunks : List DirectChunk := if nTilesDir = 0 then [] else [⟨bDir, 512 * nTilesDir, logBin R, rcmU2 R bDir nTilesDir⟩]
    let fT_ext := conv2DGrp G (conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)) fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)
    BufCursorW64OK M (2 ^ mm.D_lo) (liftGrp G (directPall mm binLo dirChunks))
      (packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G (directPall mm binLo dirChunks) t))) p0 ∧
    BufCursorW64OK M (2 ^ mm.D_t3) (liftGrp G fT_ext)
      (packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G fT_ext t))) t0 ∧
    (∀ t < 2 ^ mm.D_lo, ∀ j < phi, directPall mm binLo dirChunks t j < 2 ^ 32) ∧
    (∀ t < 2 ^ mm.D_t3, ∀ j < phi, fT_ext t j < 2 ^ 32) ∧
    (∀ ch ∈ dirChunks, mm.b0 ≤ ch.bC ∧ (∀ u ∈ ch.U, splitMax < u) ∧
      ValidBinFn R (ch.U.filter fun u => cutoff < u.minFac) ch.binC ∧
      (∀ u ∈ ch.U, cutoff < u.minFac → ch.bC ≤ ch.binC u ∧ ch.binC u < ch.bC + ch.nC)) := by
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
  unfold buildHybridCursorsNoSplit at hres; dsimp only at hres
  simp only [hsh1, hNA, hNS, hNM, hNR, hNL, accumChunkPFast_eq] at hres
  obtain ⟨hm, _, hM2, hM133, hk128, _, _, _, _, _, _, _, _, _, _⟩ := rcmFastOK_facts hf
  obtain ⟨_, _, _, hrl18, hdM, hnTilesLo, hDlo24, hDt324, hLoDt3, _, hb0_le, hb0_hi, _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl; set nLo := 512 * mm.nTilesLo
  have hM0 : 0 < M := grpM_pos hG
  have hHlo := buildHlo32StrideGrp_sound hm hrough hM2 hM133 hk128 hnTilesLo
  set binLo := binHloStride mm.rl
  set fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo
  set fP_lo := conv2DGrp G fLo fLo nLo nLo
  have hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + nLo :=
    fun u hu hru => binHloStride_bounds hrl18 hb0_le hb0_hi hu hru
  have hsum_fLo : ∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range phi, fLo t j ≤ splitSlot :=
    sum_roughCountIn_hlo_le (b0 := mm.b0) (G := G) (nLo := nLo) (binLo := binLo) hvd
  have hfPlo_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, fP_lo t j < 2 ^ 32 := fun t _ j hj => by
    have h1' := conv2DGrp_le_mul_sum (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (B := 1) (t := t) (j := j) hG hj hHlo.2
    exact lt_of_le_of_lt (le_trans h1' (by simpa [phi] using hsum_fLo)) (by unfold splitSlot; decide)
  set dirChunks : List DirectChunk := if nTilesDir = 0 then [] else [⟨bDir, 512 * nTilesDir, logBin R, rcmU2 R bDir nTilesDir⟩]
  set fT_ext := conv2DGrp G (conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)) fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)
  set Hlo32 := buildHlo32StrideGrp mm rough57
  set Plo_trunc := Hlo32 * Hlo32 &&& allBitsRaw (2 ^ mm.D_lo * (64 * M))
  set maskLoP := repK mm.D_lo (allBitsRaw (32 * M)) (64 * M)
  set fmLo := mkFoldGrpMasks G mm.D_lo
  set P_lo_raw := (Plo_trunc &&& maskLoP) + ((Plo_trunc >>> (32 * M)) &&& maskLoP)
  have hfmLo_eq : mkFoldGrpMasksFast G mm.D_lo maskLoP = fmLo := mkFoldGrpMasksFast_eq hM0 mm.D_lo
  have hPlo_eq : foldGrp fmLo P_lo_raw = packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G fP_lo t)) := by
    dsimp [fmLo, P_lo_raw, Plo_trunc, maskLoP]; rw [hHlo.1, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq]
    exact kronMulFoldGrp_eq hG hfPlo_lt
  set P_lo := packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G fP_lo t))
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceFoldGrpMasks_eq, hfmLo_eq, forceNat_eq, forceNat_apply _ P_lo _ hPlo_eq] at hres
  have hPall_ex : ∃ P_all,
      (if Nat.beq nTilesDir 0 = true then some P_lo
        else match buildChunkHc16Fast mm rp rough57 bDir nTilesDir with
          | none => none
          | some Hc16 => some (accumChunkP mm fmLo Hlo32 maskLoP P_lo Hc16 bDir nTilesDir)) = some P_all ∧
      P_all = packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G (directPall mm binLo dirChunks) t)) ∧
      (∀ t < 2 ^ mm.D_lo, ∀ j < phi, directPall mm binLo dirChunks t j < 2 ^ 32) ∧
      (∀ ch ∈ dirChunks, mm.b0 ≤ ch.bC ∧ (∀ u ∈ ch.U, splitMax < u) ∧
        ValidBinFn R (ch.U.filter fun u => cutoff < u.minFac) ch.binC ∧
        (∀ u ∈ ch.U, cutoff < u.minFac → ch.bC ≤ ch.binC u ∧ ch.binC u < ch.bC + ch.nC)) := by
    by_cases hnd : nTilesDir = 0
    · refine ⟨P_lo, by rw [if_pos (Nat.beq_eq.mpr hnd)], ?_, ?_, fun ch hch => by simp [dirChunks, hnd] at hch⟩
      · unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
        refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
        unfold liftGrp; split_ifs; simp [dirChunks, hnd, directPall, fP_lo, fLo, nLo, G]; rfl
      · intro t ht j hj; simpa [dirChunks, hnd, directPall] using hfPlo_lt t ht j hj
    · have hndf : Nat.beq nTilesDir 0 = false := by
        cases h' : Nat.beq nTilesDir 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h') hnd
      cases hbc : buildChunkHc16Fast mm rp rough57 bDir nTilesDir with
      | none => rw [hndf] at hres; simp only [Bool.false_eq_true, ite_false, hbc] at hres; cases hres
      | some Hc16 =>
        obtain ⟨hb0_dir, _, hnT_le, hHc16, hC255⟩ := buildChunkHc16Fast_sound hf hrough hbc
        set ch : DirectChunk := ⟨bDir, 512 * nTilesDir, logBin R, rcmU2 R bDir nTilesDir⟩
        set fC := roughCountIn ch.U bDir G (logBin R)
        have hPc_bd : ∀ t, ∀ j < phi, conv2DGrp G fLo fC nLo (512 * nTilesDir) t j ≤ 255 * splitSlot := fun t j hj => by
          rw [conv2DGrp_comm]
          exact le_trans (conv2DGrp_le_mul_sum (G := G) (B := 255) (t := t) (j := j) hG hj hC255) (Nat.mul_le_mul_left _ hsum_fLo)
        have hlt_all : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, directPall mm binLo dirChunks t j < 2 ^ 32 := fun t _ j hj => by
          have h1 : directPall mm binLo dirChunks t j = fP_lo t j + (if bDir - mm.b0 ≤ t then 2 * conv2DGrp G fLo fC nLo (512 * nTilesDir) (t - (bDir - mm.b0)) j else 0) := by
            simp [dirChunks, hnd, directPall, ch, fP_lo, fLo, fC, nLo, G]
          rw [h1]
          have h2 : fP_lo t j ≤ splitSlot := by
            have hle := conv2DGrp_le_mul_sum (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (B := 1) (t := t) (j := j) hG hj hHlo.2
            rw [Nat.one_mul] at hle; exact le_trans hle (by simpa [phi] using hsum_fLo)
          have h3 : splitSlot + 2 * (255 * splitSlot) < 2 ^ 32 := by unfold splitSlot; decide
          split_ifs; have := hPc_bd (t - (bDir - mm.b0)) j hj; omega; omega
        have hacc := accumChunkP_eq hG hdM hnT_le hHlo.1 (rfl : P_lo = packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G fP_lo t))) hHc16 hC255
          (fun t _ j hj => lt_of_le_of_lt (hPc_bd t j hj) (by unfold splitSlot; decide))
          (fun t ht j hj => by have := hlt_all t ht j hj; simpa [dirChunks, hnd, directPall, ch] using this)
        refine ⟨accumChunkP mm fmLo Hlo32 maskLoP P_lo Hc16 bDir nTilesDir, ?_, ?_, hlt_all, ?_⟩
        · rw [hndf]; simp only [Bool.false_eq_true, ite_false]
        · rw [hacc]; unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
          refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
          unfold liftGrp; split_ifs; simp [dirChunks, hnd, directPall, ch, fP_lo, fLo, fC, nLo, G]; rfl
        · intro ch' hch'; simp only [dirChunks, hnd, ite_false, List.mem_singleton] at hch'; subst hch'
          refine ⟨hb0_dir, fun u hu => ?_, ?_, fun u hu _ => (Finset.mem_filter.mp hu).2⟩
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
            have := (Finset.mem_Ico.mp hs).1; unfold splitSlot at this; unfold val6 splitMax; omega
          · exact (validBinFn64_logBin (fun u hu => by have := rough_ge_563 (Finset.mem_filter.mp hu).2; omega)).to32
  obtain ⟨P_all, hPall_opt, hPall_eq, hPall_lt, hdir_ok⟩ := hPall_ex
  rw [hPall_opt] at hres; dsimp only at hres; rw [forceNat_eq, forceNat_eq] at hres
  set mTop15 := repK mm.D_lo (repK mm.d_M (2 ^ 32 - 2 ^ 15) 32 &&& allBitsRaw (32 * M)) (64 * M)
  cases hchk15 : Nat.beq (P_lo &&& mTop15) 0 with
  | false => rw [hchk15] at hres; simp only [Bool.false_eq_true, ite_false] at hres; cases hres
  | true =>
    rw [hchk15] at hres; simp only [ite_true] at hres
    have hP15 : ∀ t < 2 ^ mm.D_lo, ∀ k < M, liftGrp G fP_lo t k < 2 ^ 15 := by
      have hz := Nat.beq_eq.mp hchk15; dsimp [P_lo, mTop15] at hz; rw [allBitsRaw_eq] at hz
      exact packW32_topMask_zero hM0 hdM (by decide)
        (fun t ht k _ => by unfold liftGrp; split_ifs with hc'; exact hfPlo_lt t ht _ (grpKIdx_grpJOfK hG hc').2; decide) hz
    have hP15_j : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, fP_lo t j < 2 ^ 15 := fun t ht j hj => by
      have := hP15 t ht (grpKIdx G j) (grpKIdx_lt hG hj); rwa [liftGrp_grpKIdx hG fP_lo hj] at this
    have hTlt32' : ∀ t < 2 ^ mm.D_t3, ∀ j < phi, conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo t j < 2 ^ 32 := fun t _ j hj => by
      have h1 := conv2DGrp_le_mul_sum (G := G) (f := fP_lo) (g := fLo) (nA := 2 ^ mm.D_lo) (nB := nLo) (B := 2 ^ 15) (t := t) (j := j) hG hj
        (fun t1 ht1 j1 hj1 => le_of_lt (hP15_j t1 ht1 j1 hj1))
      exact lt_of_le_of_lt (le_trans h1 (Nat.mul_le_mul_left _ hsum_fLo)) (by unfold splitSlot; decide)
    have hfLo0 : ∀ t, nLo ≤ t → ∀ j < phi, fLo t j = 0 := fun t ht j _ => by
      dsimp [fLo]; unfold roughCountIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu; rintro ⟨hr, hb, _⟩; have := (hbLo u hu hr).2; omega
    have hfP_ext : fP_lo = conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3) :=
      funext fun t1 => funext fun j1 => conv2DGrp_extend hLoDt3 hLoDt3 hfLo0 hfLo0
    have hT_eq : ∀ t j, conv2DGrp G fP_lo fLo (2 ^ mm.D_t3) nLo t j = fT_ext t j := fun t j => by
      dsimp only [fT_ext]; rw [← hfP_ext]; unfold conv2DGrp
      refine Finset.sum_congr rfl fun t1 _ => ?_
      symm; rw [Finset.sum_subset (Finset.range_mono hLoDt3)]
      intro t2 _ ht2
      have hge : nLo ≤ t2 := by simp only [Finset.mem_range] at ht2; omega
      split_ifs
      · apply Finset.sum_eq_zero; intro j1 _; apply Finset.sum_eq_zero; intro j2 hj2
        simp [hfLo0 t2 hge j2 (Finset.mem_range.mp hj2)]
      · rfl
    have hTlt32_ext : ∀ t < 2 ^ mm.D_t3, ∀ j < phi, conv2DGrp G fP_lo fLo (2 ^ mm.D_t3) nLo t j < 2 ^ 32 := fun t ht j hj => by
      have hle_b : conv2DGrp G fP_lo fLo (2 ^ mm.D_t3) nLo t j ≤ conv2DGrp G fP_lo fLo (2 ^ mm.D_lo) nLo t j := by
        by_cases hDt : mm.D_t3 ≤ mm.D_lo
        · unfold conv2DGrp; exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.pow_le_pow_right (by decide) hDt))
        · have hfP0 : ∀ t1, 2 * nLo ≤ t1 → ∀ j1 < phi, fP_lo t1 j1 = 0 := fun t1 ht1 j1 _ =>
            conv2DGrp_zero_of_ge (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (by omega)
          rw [← conv2DGrp_extend (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl (fun t1 ht1 => hfP0 t1 (le_trans h2nLo ht1)) hfLo0]
      exact lt_of_le_of_lt hle_b (hTlt32' t ht j hj)
    set Plo_cut := P_lo &&& allBitsRaw (2 ^ mm.D_t3 * (64 * M))
    set T_trunc := Plo_cut * Hlo32 &&& allBitsRaw (2 ^ mm.D_t3 * (64 * M))
    set maskLoT := repK mm.D_t3 (allBitsRaw (32 * M)) (64 * M)
    set T_raw := (T_trunc &&& maskLoT) + ((T_trunc >>> (32 * M)) &&& maskLoT)
    set fmT := mkFoldGrpMasks G mm.D_t3
    have hT3_eq : foldGrp fmT T_raw = packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G fT_ext t)) := by
      have hP_cut : Plo_cut = packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G fP_lo t)) ∨
          (mm.D_lo < mm.D_t3 ∧ Plo_cut = P_lo) := by
        have hpkP : ∀ t < 2 ^ mm.D_lo, packW 32 M (liftGrp G fP_lo t) < 2 ^ (64 * M) := fun t ht =>
          lt_of_lt_of_le (packW_lt (fun k _ => by unfold liftGrp; split_ifs with hc'; exact hfPlo_lt t ht _ (grpKIdx_grpJOfK hG hc').2; decide))
            (Nat.pow_le_pow_right (by decide) (by omega))
        by_cases hDt : mm.D_t3 ≤ mm.D_lo
        · left; dsimp [Plo_cut, P_lo]; rw [allBitsRaw_eq]; exact (packW_split_low_hi (Nat.pow_le_pow_right (by decide) hDt) hpkP).1
        · right; refine ⟨by omega, ?_⟩
          dsimp [Plo_cut, P_lo]; rw [allBitsRaw_eq, allBits_eq, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (packW_lt hpkP) (by rw [Nat.mul_comm (64 * M)]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))))
      rcases hP_cut with hpc | ⟨hDlt, hpc⟩
      · dsimp [fmT, T_raw, T_trunc, maskLoT]; rw [hpc, hHlo.1, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq, kronMulFoldGrp_eq hG hTlt32_ext]
        unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) (Finset.sum_congr rfl fun k _ => congrArg (· * _) (by unfold liftGrp; split_ifs; exact hT_eq t _; rfl))
      · dsimp [fmT, T_raw, T_trunc, maskLoT]; rw [hpc]; dsimp [P_lo]; rw [hHlo.1, allBitsRaw_eq, allBitsRaw_eq, allBits_eq, allBits_eq, kronMulFoldGrp_eq hG hTlt32']
        have hfP0 : ∀ t1, 2 * nLo ≤ t1 → ∀ j1 < phi, fP_lo t1 j1 = 0 := fun t1 ht1 j1 _ => conv2DGrp_zero_of_ge (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (by omega)
        unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) (Finset.sum_congr rfl fun k _ => congrArg (· * _) (by unfold liftGrp; split_ifs; exact (conv2DGrp_extend (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl (fun t1 ht1 => hfP0 t1 (le_trans h2nLo ht1)) hfLo0).trans (hT_eq t _); rfl))
    have hfmT_eq : mkFoldGrpMasksFast G mm.D_t3 maskLoT = fmT := mkFoldGrpMasksFast_eq hM0 mm.D_t3
    rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceFoldGrpMasks_eq, hfmT_eq, forceNat_apply _ _ _ hT3_eq, hPall_eq] at hres
    obtain ⟨hfiP, hfiT⟩ := pairOpt_eq_some hres
    have hLiftP32 : ∀ t < 2 ^ mm.D_lo, ∀ k < M, liftGrp G (directPall mm binLo dirChunks) t k < 2 ^ 32 := fun t ht k _ => by
      unfold liftGrp; split_ifs with hc'; exact hPall_lt t ht _ (grpKIdx_grpJOfK hG hc').2; decide
    have hLiftT32 : ∀ t < 2 ^ mm.D_t3, ∀ k < M, liftGrp G fT_ext t k < 2 ^ 32 := fun t ht k _ => by
      unfold liftGrp; split_ifs with hc'; rw [← hT_eq]; exact hTlt32_ext t ht _ (grpKIdx_grpJOfK hG hc').2; decide
    exact ⟨
      bufCursorWOK_to_64 (fastInitCursorOpt_ok hM0 hdM (Nat.pow_lt_pow_right (by decide) hDlo24) hnBlkP hLiftP32 hfiP) (fastInitCursorOpt_miniLeft hfiP),
      bufCursorWOK_to_64 (fastInitCursorOpt_ok hM0 hdM (Nat.pow_lt_pow_right (by decide) hDt324) hnBlkT hLiftT32 hfiT) (fastInitCursorOpt_miniLeft hfiT),
      hPall_lt, fun t ht j hj => by change fT_ext t j < 2 ^ 32; rw [← hT_eq]; exact hTlt32_ext t ht j hj, hdir_ok⟩

noncomputable def checkRcmFinalHybridGrpRange (mm : ModMeta) (rp : RcmFastParams) (rough57 shP shVal bFirst : ℕ)
    (splChunks : List (ChunkSplData × ℕ × ℕ)) (bDir nTilesDir sStart nSegs : ℕ) : Bool :=
  let M := grpM mm.G; let R := Nat.shiftLeft 1 mm.rl; let S := Nat.mul 64 M
  let nLo := Nat.mul 512 mm.nTilesLo; let nBinsLo := Nat.shiftLeft 1 mm.D_lo; let nBinsT := Nat.shiftLeft 1 mm.D_t3
  let totSegs := Nat.add (Nat.shiftRight (Nat.sub mm.last mm.first) shP) 1
  let allPairs := (splChunks.map fun x => (x.2.1, x.2.2)) ++ (if Nat.beq nTilesDir 0 then [] else [(bDir, nTilesDir)])
  if rcmFastOK mm rp && Nat.ble shP 10 && Nat.ble shVal 16 &&
     Nat.blt (Nat.shiftRight (Nat.sub mm.last mm.first) shP) 999999 &&
     Nat.ble (Nat.add sStart nSegs) totSegs &&
     Nat.blt splChunks.length 64 &&
     splChunks.all (fun x => Nat.beq x.1.shP shP && Nat.beq x.1.shVal shVal && Nat.ble x.1.bY 30) &&
     Nat.ble bFirst (Nat.shiftRight (fastLog (Nat.add splitMax 1)).1 (Nat.sub 48 mm.rl)) &&
     rcmPairContig bFirst allPairs &&
     Nat.blt (Nat.shiftRight (fastLog pairMax).2 (Nat.sub 48 mm.rl)) (rcmPairEnd bFirst allPairs) &&
     Nat.ble (Nat.mul 2 nLo) nBinsLo &&
     (Nat.ble (Nat.mul 3 nLo) nBinsT ||
      Nat.blt (Nat.shiftRight (fastLog (Nat.mul mm.last mm.step)).2 (Nat.sub 48 mm.rl)) (Nat.add (Nat.mul 3 mm.b0) nBinsT)) &&
     Nat.blt (Nat.shiftRight (fastLog (Nat.mul mm.last mm.step)).2 (Nat.sub 48 mm.rl)) (Nat.add (Nat.mul 2 mm.b0) nBinsLo) then
    let nKnots := Nat.add (Nat.sub mm.last mm.first) 1
    let D_val := Nat.mul 6 (Nat.mul R mm.G.phi)
    let S_step := Nat.mul (Nat.mul 6 R) mm.step
    forceNat (allBitsRaw S) fun mS =>
    forceNat (allBitsRaw (Nat.mul 64 S)) fun m64S =>
    forceNat (allBitsRaw (Nat.mul 4096 S)) fun m4096S =>
    forceNat (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 38)) 64) mS) fun mT26 =>
    forceNat (Nat.land (repK mm.d_M (Nat.sub (Nat.shiftLeft 1 64) (Nat.shiftLeft 1 62)) 64) mS) fun mT2 =>
    forceNat (Nat.land (repK mm.d_M (Nat.shiftLeft 1 63) 64) mS) fun g63 =>
    forceNat (canonGuard63Go2 mm.G M 0) fun canonGuard63 =>
    forceNat (Nat.land (repK mm.d_M 1 64) mS) fun ones64 =>
    forceNat (Nat.land (repK mm.d_M (allBitsRaw 32) 64) mS) fun m32 =>
    forceNat (Nat.land (repK mm.d_M (allBitsRaw 38) 64) mS) fun m38 =>
    forceNat (Nat.land (repK mm.d_M (allBitsRaw 54) 64) mS) fun m54 =>
    forceNat (Nat.land (repK mm.d_M (allBitsRaw 60) 64) mS) fun m60 =>
    forceList2 (mkLaneMapGrp mm.G (laneOfGrp mm.G)) fun lmap =>
    forceList3P (mkLaneSpread 32 6 S M mm.d_M) fun sp64 =>
    let sw : HybridSweepGrpCtx :=
      ⟨mantissaPacked, mm.G, M, mm.rl, R, mm.b0, nBinsLo, nBinsT, mm.first, mm.step, nKnots,
       mm.band, mm.sh, allBitsRaw mm.sh, shP, shVal, D_val, S_step, S,
       mS, m64S, m4096S, mT26, mT2, g63, canonGuard63, ones64, m32, m38, m54, m60,
       grpSpline mm.grp, grpLen mm.grp, lmap, sp64⟩
    let kStart := Nat.add mm.first (Nat.mul sStart (Nat.shiftLeft 1 shP))
    forceNat (calcSkipBlk kStart mm.step mm.rl (Nat.mul 2 mm.b0) nBinsLo 33) fun nBlkP =>
    forceNat (calcSkipBlk kStart mm.step mm.rl (Nat.mul 3 mm.b0) nBinsT 49) fun nBlkT =>
    let initOpt : Option (BufCursorW × BufCursorW) :=
      buildHybridCursorsNoSplit mm rp rough57 bDir nTilesDir mT26 mT2 nBlkP nBlkT
    match initOpt with
    | none => false
    | some (p0, t0) =>
      let lim0 := Nat.mul (Nat.mul 16 (Nat.sub (Nat.mul kStart mm.step) mm.step)) (Nat.mul D_val D_val)
      forceNat (Nat.add (Nat.sqrt lim0) 1) fun B0 =>
      let initChunks := splChunks.map fun x => (x.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache))
      sweepHybridGrpOuter sw nSegs sStart p0 p0 t0 t0 ⟨999999, 0, 0⟩ B0 initChunks
  else false

noncomputable def checkRcmFinalHybridGrp (mm : ModMeta) (rp : RcmFastParams) (rough57 shP shVal bFirst : ℕ)
    (splChunks : List (ChunkSplData × ℕ × ℕ)) (bDir nTilesDir : ℕ) : Bool :=
  checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir 0
    (Nat.add (Nat.shiftRight (Nat.sub mm.last mm.first) shP) 1)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem checkRcmFinalHybridGrpRange_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 shP shVal bFirst bDir nTilesDir sStart nSegs : ℕ}
    {splChunks : List (ChunkSplData × ℕ × ℕ)}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hspl : ∀ x ∈ splChunks, ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) x.1 (rcmU2 (2 ^ mm.rl) x.2.1 x.2.2))
    (hok : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir sStart nSegs = true) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c →
      sStart * 2 ^ shP ≤ i - mm.first → i - mm.first < (sStart + nSegs) * 2 ^ shP → KnotOK c i := by
  have hsh1 : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by change 1 <<< k = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
  unfold checkRcmFinalHybridGrpRange at hok; dsimp only at hok
  simp only [hsh1, hNA, hNS, hNM, hNR, hNL] at hok
  set allPairs := (splChunks.map fun x => (x.2.1, x.2.2)) ++ (if Nat.beq nTilesDir 0 = true then [] else [(bDir, nTilesDir)])
  by_cases hpre : (rcmFastOK mm rp && Nat.ble shP 10 && Nat.ble shVal 16 &&
      Nat.blt ((mm.last - mm.first) >>> shP) 999999 &&
      Nat.ble (sStart + nSegs) (((mm.last - mm.first) >>> shP) + 1) &&
      Nat.blt splChunks.length 64 &&
      splChunks.all (fun x => Nat.beq x.1.shP shP && Nat.beq x.1.shVal shVal && Nat.ble x.1.bY 30) &&
      Nat.ble bFirst ((fastLog (splitMax + 1)).1 >>> (48 - mm.rl)) &&
      rcmPairContig bFirst allPairs &&
      Nat.blt ((fastLog pairMax).2 >>> (48 - mm.rl)) (rcmPairEnd bFirst allPairs) &&
      Nat.ble (2 * (512 * mm.nTilesLo)) (2 ^ mm.D_lo) &&
      (Nat.ble (3 * (512 * mm.nTilesLo)) (2 ^ mm.D_t3) ||
       Nat.blt ((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl)) (3 * mm.b0 + 2 ^ mm.D_t3)) &&
      Nat.blt ((fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl)) (2 * mm.b0 + 2 ^ mm.D_lo)) = true
  swap; · rw [if_neg hpre] at hok; cases hok
  rw [if_pos hpre] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, hshP⟩, hshV⟩, hsP999⟩, hsEnd⟩, hspLen⟩, hsplAll⟩, hbFirst⟩, hcontig⟩, hEnd⟩, h2nLo⟩, h3nLo⟩, hclip_all⟩ := hpre
  obtain ⟨hm, hb0_pos, hM2, hM133, hk128, _, _, _, _, _, _, _, _, _, _⟩ := rcmFastOK_facts hf
  obtain ⟨_, _, hrl12, hrl18, hdM, hnTilesLo, _, _, hLoDt3, _, hb0_le, hb0_hi, hfirst0, hstep0, hfl, hlast_up, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hvd
  set G := mm.G; set M := grpM G; set phi := G.phi; set R := 2 ^ mm.rl; set nLo := 512 * mm.nTilesLo
  have hM0 : 0 < M := grpM_pos hG
  have hHlo := buildHlo32StrideGrp_sound hm hrough hM2 hM133 hk128 hnTilesLo
  set binLo := binHloStride mm.rl
  set fLo := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G binLo
  set fP_lo := conv2DGrp G fLo fLo nLo nLo
  have hVLo : ValidBinFn64 R ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo :=
    binHloStride_valid64 hrl18
  have hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binLo u ∧ binLo u < mm.b0 + nLo :=
    fun u hu hru => binHloStride_bounds hrl18 hb0_le hb0_hi hu hru
  have hsum_fLo : ∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range phi, fLo t j ≤ splitSlot :=
    sum_roughCountIn_hlo_le (b0 := mm.b0) (G := G) (nLo := nLo) (binLo := binLo) hvd
  have hfPlo_lt : ∀ t < 2 ^ mm.D_lo, ∀ j < phi, fP_lo t j < 2 ^ 32 := fun t _ j hj => by
    have h1' := conv2DGrp_le_mul_sum (G := G) (f := fLo) (g := fLo) (nA := nLo) (nB := nLo) (B := 1) (t := t) (j := j) hG hj hHlo.2
    exact lt_of_le_of_lt (le_trans h1' (by simpa [phi] using hsum_fLo)) (by unfold splitSlot; decide)
  have hm32r : repK mm.d_M (allBitsRaw 32) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 32 - 1) := by
    rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
  have hm38r : repK mm.d_M (allBitsRaw 38) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 38 - 1) := by
    rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
  have hm54r : repK mm.d_M (allBitsRaw 54) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 54 - 1) := by
    rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
  have hm60r : repK mm.d_M (allBitsRaw 60) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 60 - 1) := by
    rw [allBitsRaw_eq, allBits_eq]; exact repK_and_allBits64_eq hdM (by decide)
  have hcg : canonGuard63Go2 G M 0 = packW 64 M (fun k => if grpIsCanon G k = true then 2 ^ 63 else 0) := by
    rw [canonGuard63Go2_eq, Nat.zero_add]
  have hmT26r : repK mm.d_M (2 ^ 64 - 2 ^ 38) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 64 - 2 ^ 38) :=
    repK_and_allBits64_eq hdM (by decide)
  have hmT2r : repK mm.d_M (2 ^ 64 - 2 ^ 62) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 64 - 2 ^ 62) :=
    repK_and_allBits64_eq hdM (by decide)
  have hg63r : repK mm.d_M (2 ^ 63) 64 &&& allBits (64 * M) = packW 64 M (fun _ => 2 ^ 63) :=
    repK_and_allBits64_eq hdM (by decide)
  have honesr : repK mm.d_M 1 64 &&& allBits (64 * M) = packW 64 M (fun _ => 1) :=
    repK_and_allBits64_eq hdM (by decide)
  rw [forceNat_apply _ _ _ (allBitsRaw_eq (64 * M)),
      forceNat_apply _ _ _ (allBitsRaw_eq (64 * (64 * M))),
      forceNat_apply _ _ _ (allBitsRaw_eq (4096 * (64 * M))),
      forceNat_apply _ _ _ hmT26r, forceNat_apply _ _ _ hmT2r,
      forceNat_apply _ _ _ hg63r, forceNat_apply _ _ _ hcg, forceNat_apply _ _ _ honesr,
      forceNat_apply _ _ _ hm32r, forceNat_apply _ _ _ hm38r,
      forceNat_apply _ _ _ hm54r, forceNat_apply _ _ _ hm60r,
      forceList2_eq, forceList3P_eq, allBitsRaw_eq mm.sh, forceNat_eq, forceNat_eq] at hok
  set dirChunks : List DirectChunk := if nTilesDir = 0 then [] else [⟨bDir, 512 * nTilesDir, logBin R, rcmU2 R bDir nTilesDir⟩]
  set fT_ext := conv2DGrp G (conv2DGrp G fLo fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)) fLo (2 ^ mm.D_t3) (2 ^ mm.D_t3)
  have hDlo24 : mm.D_lo < 24 := (modMetaOK_facts hm).2.2.2.2.2.2.1
  have hDt324 : mm.D_t3 < 24 := (modMetaOK_facts hm).2.2.2.2.2.2.2.1
  set kStart := mm.first + sStart * 2 ^ shP
  have hCurs : ∃ (p0 t0 : BufCursorW),
      buildHybridCursorsNoSplit mm rp rough57 bDir nTilesDir
        (packW 64 M (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 M (fun _ => 2 ^ 64 - 2 ^ 62))
        (calcSkipBlk kStart mm.step mm.rl (2 * mm.b0) (2 ^ mm.D_lo) 33)
        (calcSkipBlk kStart mm.step mm.rl (3 * mm.b0) (2 ^ mm.D_t3) 49) = some (p0, t0) ∧
      BufCursorW64OK M (2 ^ mm.D_lo) (liftGrp G (directPall mm binLo dirChunks))
        (packW (64 * M) (2 ^ mm.D_lo) (fun t => packW 32 M (liftGrp G (directPall mm binLo dirChunks) t))) p0 ∧
      BufCursorW64OK M (2 ^ mm.D_t3) (liftGrp G fT_ext)
        (packW (64 * M) (2 ^ mm.D_t3) (fun t => packW 32 M (liftGrp G fT_ext t))) t0 ∧
      (∀ t < 2 ^ mm.D_lo, ∀ j < phi, directPall mm binLo dirChunks t j < 2 ^ 32) ∧
      (∀ t < 2 ^ mm.D_t3, ∀ j < phi, fT_ext t j < 2 ^ 32) ∧
      (∀ ch ∈ dirChunks, mm.b0 ≤ ch.bC ∧ (∀ u ∈ ch.U, splitMax < u) ∧
        ValidBinFn R (ch.U.filter fun u => cutoff < u.minFac) ch.binC ∧
        (∀ u ∈ ch.U, cutoff < u.minFac → ch.bC ≤ ch.binC u ∧ ch.binC u < ch.bC + ch.nC)) := by
    cases hres : buildHybridCursorsNoSplit mm rp rough57 bDir nTilesDir
        (packW 64 M (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 M (fun _ => 2 ^ 64 - 2 ^ 62))
        (calcSkipBlk kStart mm.step mm.rl (2 * mm.b0) (2 ^ mm.D_lo) 33)
        (calcSkipBlk kStart mm.step mm.rl (3 * mm.b0) (2 ^ mm.D_t3) 49) with
    | none => rw [hres] at hok; cases hok
    | some pt =>
      rcases pt with ⟨p0, t0⟩
      obtain ⟨hp0, ht0, hPall_lt, hTlt_ext, hdir_ok⟩ := buildHybridCursorsNoSplit_sound hf h2nLo
        (calcSkipBlk_mul_le kStart mm.step mm.rl (2 * mm.b0) (2 ^ mm.D_lo) 33)
        (calcSkipBlk_mul_le kStart mm.step mm.rl (3 * mm.b0) (2 ^ mm.D_t3) 49) hrough hres
      exact ⟨p0, t0, rfl, hp0, ht0, hPall_lt, hTlt_ext, hdir_ok⟩
  obtain ⟨p0, t0, hCurs_eq, hp0, ht0, hPall_lt, hTlt_ext, hdir_ok⟩ := hCurs
  rw [hCurs_eq] at hok; dsimp only at hok; rw [forceNat_eq] at hok
  set splPairs : List (ChunkSplData × Finset ℕ) := splChunks.map fun x => (x.1, rcmU2 R x.2.1 x.2.2)
  obtain ⟨hdisj_all, _, hcov_all⟩ := rcmPairContig_props (R := R) bFirst allPairs hcontig
  have hUs_eq : allPairs.map (fun p => rcmU2 R p.1 p.2) = splPairs.map Prod.snd ++ dirChunks.map DirectChunk.U := by
    dsimp [allPairs, splPairs, dirChunks]
    by_cases hnd : nTilesDir = 0
    · simp [hnd, List.map_map]
    · have hndf : Nat.beq nTilesDir 0 = false := by
        cases h : Nat.beq nTilesDir 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hnd
      simp [hnd, hndf, List.map_map]
  have hdisj_Us : (splPairs.map Prod.snd ++ dirChunks.map DirectChunk.U).Pairwise Disjoint := by rwa [← hUs_eq]
  have hgt_Us : ∀ U ∈ splPairs.map Prod.snd ++ dirChunks.map DirectChunk.U, ∀ u ∈ U, splitMax < u := fun U hU u hu => by
    rw [← hUs_eq] at hU; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hU
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
    have := (Finset.mem_Ico.mp hs).1; unfold splitSlot at this; unfold val6 splitMax; omega
  have hcov_Us : ∀ u, cutoff < u.minFac → splitMax < u → u ≤ pairMax →
      ∃ U ∈ splPairs.map Prod.snd ++ dirChunks.map DirectChunk.U, u ∈ U := by
    intro u hru hgt hle
    obtain ⟨s, rfl⟩ := rough_is_val6 hru
    have hv1 : 1 ≤ val6 0 s := by omega
    have hs1 : splitSlot ≤ s := by
      by_contra hlt; have : val6 0 s ≤ splitMax := by unfold splitSlot at hlt; unfold val6 splitMax; omega
      omega
    have hs2 : s < 57 * blockLen := by unfold pairMax val6 at hle; unfold blockLen; omega
    have hlb_both := validBinFn64_logBin (R := R) (S := {val6 0 s}) (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hv1) (val6 0 s) (Finset.mem_singleton_self _)
    have hls : (logScale : ℝ) = (R : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
      unfold logScale; dsimp [R]; push_cast; rw [← pow_add, show mm.rl + (48 - mm.rl) = 48 by omega]; norm_num
    have h2p : (0 : ℝ) < ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by positivity
    have hlog_ge : bFirst ≤ logBin R (val6 0 s) := by
      have hv : splitMax + 1 ≤ val6 0 s := by omega
      have hfl := (fastLog_bounds (by unfold splitMax; omega : 1 ≤ splitMax + 1)).1
      have hlb : (R : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) < ((logBin R (val6 0 s) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_le : Real.log ((splitMax + 1 : ℕ) : ℝ) ≤ Real.log ((val6 0 s : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hv)
      have h1 : (((fastLog (splitMax + 1)).1 >>> (48 - mm.rl) : ℕ) : ℝ) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) ≤ ((fastLog (splitMax + 1)).1 : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self _ _
      rw [hls] at hfl
      have h2 : (((fastLog (splitMax + 1)).1 >>> (48 - mm.rl) : ℕ) : ℝ) < ((logBin R (val6 0 s) : ℕ) : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ R)
        nlinarith only [hfl, hlb, h1, h2p, hmul]
      have h3 : (fastLog (splitMax + 1)).1 >>> (48 - mm.rl) < logBin R (val6 0 s) + 1 := by exact_mod_cast h2
      omega
    have hlog_lt : logBin R (val6 0 s) < rcmPairEnd bFirst allPairs := by
      have hfl := (fastLog_bounds (by unfold pairMax; omega : 1 ≤ pairMax)).2
      have hlb := hlb_both.1
      have hlog_le : Real.log ((val6 0 s : ℕ) : ℝ) ≤ Real.log ((pairMax : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < val6 0 s by omega)) (by exact_mod_cast hle)
      have hdiv : ((fastLog pairMax).2 : ℝ) < ((((fastLog pairMax).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1) * ((2 ^ (48 - mm.rl) : ℕ) : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul _ (2 ^ (48 - mm.rl)) (by positivity)
      rw [hls] at hfl
      have h2 : ((logBin R (val6 0 s) : ℕ) : ℝ) < (((fastLog pairMax).2 >>> (48 - mm.rl) : ℕ) : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ R)
        nlinarith only [hfl, hlb, hdiv, h2p, hmul]
      have h3 : logBin R (val6 0 s) < (fastLog pairMax).2 >>> (48 - mm.rl) + 1 := by exact_mod_cast h2
      omega
    obtain ⟨p, hp, hu⟩ := hcov_all (val6 0 s) (Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨hs1, hs2⟩, rfl⟩) hlog_ge hlog_lt
    exact ⟨rcmU2 R p.1 p.2, by rw [← hUs_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, hu⟩
  -- Prove hP_b combining directPall (Hlo×Hlo + 2*Hlo×U_dir) and 2*∑ splChunks!
  have hP_b : ∀ (ki lN_lo lN_hi cPL cPH j : ℕ), ki < mm.last - mm.first + 1 → j < phi →
      let N := (mm.first + ki) * mm.step
      (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) →
      (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ) →
      (cPL = 0 ∨ 16 * (2 * mm.b0 + (cPL - 1)) + 33 ≤ lN_lo >>> (44 - mm.rl)) →
      cPH = (if lN_hi >>> (48 - mm.rl) < 2 * mm.b0 then 0 else min (lN_hi >>> (48 - mm.rl) - 2 * mm.b0 + 1) (2 ^ mm.D_lo)) →
      let s := ki >>> shP
      let splSum := (splPairs.map fun p => chunkSplVal p.1 phi ki j).sum
      let totNeg := (splPairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum
      let totPos := (splPairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum
      (((∑ t ∈ Finset.range cPL, t * directPall mm binLo dirChunks t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo dirChunks t j) + 2 * R * splSum : ℕ) : ℝ) -
        ((2 * R * totNeg : ℕ) : ℝ) ≤
        (R : ℝ) * (∑ p ∈ roughPairs G.q N (grpRes G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ∧
      (R : ℝ) * (∑ p ∈ roughPairs G.q N (grpRes G j), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        (((∑ t ∈ Finset.range cPH, t * directPall mm binLo dirChunks t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) +
          (((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) + 15) >>> 4) + 2 * R * (splSum + totPos) : ℕ) : ℝ) := by
    intro ki lN_lo lN_hi cPL cPH j hki hj N hl1 hl2 hcPL hcPH s splSum totNeg totPos
    have hN1 : 1 ≤ N := Nat.mul_pos (by omega) hstep0
    have hN_le : N ≤ mm.last * mm.step := Nat.mul_le_mul_right mm.step (by omega)
    have hN_up : N ≤ upper := le_trans hN_le (by rw [Nat.mul_comm]; exact hlast_up)
    have hdecomp := roughPairs_chunk_decomp (q := G.q) (N := N) (a := grpRes G j) hN_up
      (Us := splPairs.map Prod.snd ++ dirChunks.map DirectChunk.U) hgt_Us hdisj_Us hcov_Us
    rw [List.map_append, List.sum_append, mul_add] at hdecomp
    -- Bound Hlo×Hlo + 2*∑ dirChunks via chunkPairSum_real_bounds
    have hclip_N : ∀ u ∈ Finset.range (splitMax + 1), ∀ (U : Finset ℕ) (binC : ℕ → ℕ),
        ValidBinFn R (U.filter fun v => cutoff < v.minFac) binC →
        ∀ v ∈ U, cutoff < u.minFac → cutoff < v.minFac → u * v ≤ N →
        binLo u + binC v < 2 * mm.b0 + cPH := fun u hu U binC hVC v hv hru hrv huv => by
      have hV1 := (hVLo u (Finset.mem_filter.mpr ⟨hu, hru⟩)).1
      have hV2 := (hVC v (Finset.mem_filter.mpr ⟨hv, hrv⟩)).1
      have hu1 := rough_ge_563 hru; have hv1 := rough_ge_563 hrv
      have hlogL := scaledLogSound (Nat.mul_pos (by omega) hstep0 : 0 < mm.last * mm.step)
      rw [← fastLog_eq tableOK] at hlogL
      have hlog_uv : Real.log ((u : ℝ) * (v : ℝ)) ≤ Real.log ((mm.last * mm.step : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast le_trans huv hN_le)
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
        nlinarith only [hsumR, hlogL.2, hdiv_gt, h2p]
      have hltN : binLo u + binC v < (fastLog (mm.last * mm.step)).2 >>> (48 - mm.rl) + 1 := by exact_mod_cast hltR
      rw [hcPH]; exact eval_cH_bound hrl18 hN1 ⟨hl1, hl2⟩ hV1 hV2 (by omega) (by omega) huv (Or.inl (by omega))
    have hlo_bd := chunkPairSum_real_bounds (U := Finset.range (splitMax + 1)) (binLo := binLo) (binC := binLo)
      (rl := mm.rl) (b0 := mm.b0) (bMin := mm.b0) (j := j) (N := N) (lN_lo := lN_lo) (lN_hi := lN_hi)
      (cL := cPL) (cH := cPH) (nLo := nLo) (nC := nLo) (G := G)
      hrl12 hrl18 hN1 hvd hj hVLo hVLo.to32 hbLo hbLo ⟨hl1, hl2⟩ (by simpa [Nat.two_mul] using hcPL)
      (fun u hu v hv hru hrv huv => by simpa [Nat.two_mul] using hclip_N u hu _ binLo hVLo.to32 v hv hru hrv huv)
    have hdir_sum_bd : ∀ (ds : List DirectChunk),
        (∀ ch ∈ ds, mm.b0 ≤ ch.bC ∧ (∀ u ∈ ch.U, splitMax < u) ∧
          ValidBinFn R (ch.U.filter fun u => cutoff < u.minFac) ch.binC ∧
          (∀ u ∈ ch.U, cutoff < u.minFac → ch.bC ≤ ch.binC u ∧ ch.binC u < ch.bC + ch.nC)) →
        (((∑ t ∈ Finset.range cPL, t * directPall mm binLo ds t j) + (2 * mm.b0) * (∑ t ∈ Finset.range cPL, directPall mm binLo ds t j) : ℕ) : ℝ) ≤
          (R : ℝ) * ((∑ p ∈ chunkPairs G.q N (grpRes G j) (Finset.range (splitMax + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
            2 * ((ds.map DirectChunk.U).map fun U => ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum) ∧
        (R : ℝ) * ((∑ p ∈ chunkPairs G.q N (grpRes G j) (Finset.range (splitMax + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
            2 * ((ds.map DirectChunk.U).map fun U => ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum) ≤
          (((∑ t ∈ Finset.range cPH, t * directPall mm binLo ds t j) + (2 * mm.b0 + 2) * (∑ t ∈ Finset.range cPH, directPall mm binLo ds t j) : ℕ) : ℝ) +
          ((∑ t ∈ Finset.range cPH, directPall mm binLo ds t j : ℕ) : ℝ) / 16 := by
      intro ds; induction ds with
      | nil =>
        intro _; simp only [directPall, List.map_nil, List.sum_nil, mul_zero, add_zero]
        dsimp only [fLo, nLo, R, G] at hlo_bd ⊢; rw [Nat.two_mul]; exact hlo_bd
      | cons ch rest ih =>
        intro hds
        obtain ⟨hb0c, _, hVCc, hbCc⟩ := hds ch List.mem_cons_self
        obtain ⟨hih1, hih2⟩ := ih (fun c' hc' => hds c' (List.mem_cons_of_mem _ hc'))
        set delta := ch.bC - mm.b0
        set cPLc := cPL - delta; set cPHc := cPH - delta
        have hcPLc : cPLc = 0 ∨ 16 * (mm.b0 + ch.bC + (cPLc - 1)) + 33 ≤ lN_lo >>> (44 - mm.rl) := by
          by_cases h0 : cPLc = 0; · exact Or.inl h0
          · right; rcases hcPL with hc0 | hle; · omega
            · rw [show mm.b0 + ch.bC + (cPLc - 1) = 2 * mm.b0 + (cPL - 1) by dsimp [cPLc, delta]; omega]; exact hle
        have hcPHc : ∀ u ∈ Finset.range (splitMax + 1), ∀ v ∈ ch.U, cutoff < u.minFac → cutoff < v.minFac → u * v ≤ N →
            binLo u + ch.binC v < mm.b0 + ch.bC + cPHc := fun u hu v hv hru hrv huv => by
          have h1 := hclip_N u hu ch.U ch.binC hVCc v hv hru hrv huv
          have h2 := (hbLo u hu hru).1; have h3 := (hbCc v hv hrv).1
          dsimp [cPHc, delta]; omega
        have hch_bd := chunkPairSum_real_bounds (U := ch.U) (binLo := binLo) (binC := ch.binC)
          (rl := mm.rl) (b0 := mm.b0) (bMin := ch.bC) (j := j) (N := N) (lN_lo := lN_lo) (lN_hi := lN_hi)
          (cL := cPLc) (cH := cPHc) (nLo := nLo) (nC := ch.nC) (G := G)
          hrl12 hrl18 hN1 hvd hj hVLo hVCc hbLo hbCc ⟨hl1, hl2⟩ hcPLc hcPHc
        set Pc := conv2DGrp G fLo (roughCountIn ch.U ch.bC G ch.binC) nLo ch.nC
        have hshift : ∀ C, (∑ t ∈ Finset.range C, (if delta ≤ t then Pc (t - delta) j else 0)) = ∑ t ∈ Finset.range (C - delta), Pc t j ∧
            (∑ t ∈ Finset.range C, t * (if delta ≤ t then Pc (t - delta) j else 0)) =
              (∑ t ∈ Finset.range (C - delta), t * Pc t j) + delta * (∑ t ∈ Finset.range (C - delta), Pc t j) := fun C => by
          by_cases hle : delta ≤ C
          · have hC : C = delta + (C - delta) := by omega
            constructor
            · conv_lhs => rw [hC, Finset.sum_range_add]
              have hz : (∑ t ∈ Finset.range delta, if delta ≤ t then Pc (t - delta) j else 0) = 0 :=
                Finset.sum_eq_zero fun t ht => by rw [if_neg (by have := Finset.mem_range.mp ht; omega)]
              rw [hz, Nat.zero_add]; refine Finset.sum_congr rfl fun t _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
            · conv_lhs => rw [hC, Finset.sum_range_add]
              have hz : (∑ t ∈ Finset.range delta, t * if delta ≤ t then Pc (t - delta) j else 0) = 0 :=
                Finset.sum_eq_zero fun t ht => by rw [if_neg (by have := Finset.mem_range.mp ht; omega), Nat.mul_zero]
              rw [hz, Nat.zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]; ring
          · have h0 : C - delta = 0 := by omega
            rw [h0]; simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
            constructor <;> (apply Finset.sum_eq_zero; intro t ht; rw [if_neg (by have := Finset.mem_range.mp ht; omega)]; try rw [Nat.mul_zero])
        have hPL_add : (∑ t ∈ Finset.range cPL, directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range cPL, directPall mm binLo rest t j) + 2 * (∑ t ∈ Finset.range cPLc, Pc t j) := by
          simp_rw [directPall_cons]; rw [Finset.sum_add_distrib]; congr 1
          dsimp only [cPLc]; rw [← (hshift cPL).1, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
        have hWPL_add : (∑ t ∈ Finset.range cPL, t * directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range cPL, t * directPall mm binLo rest t j) +
            2 * ((∑ t ∈ Finset.range cPLc, t * Pc t j) + delta * (∑ t ∈ Finset.range cPLc, Pc t j)) := by
          have hterm : ∀ t, t * directPall mm binLo (ch :: rest) t j =
              t * directPall mm binLo rest t j + t * (if delta ≤ t then 2 * Pc (t - delta) j else 0) := fun t => by
            rw [directPall_cons, Nat.mul_add]
          simp_rw [hterm]; rw [Finset.sum_add_distrib]; congr 1
          dsimp only [cPLc]; rw [← (hshift cPL).2, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        have hPH_add : (∑ t ∈ Finset.range cPH, directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range cPH, directPall mm binLo rest t j) + 2 * (∑ t ∈ Finset.range cPHc, Pc t j) := by
          simp_rw [directPall_cons]; rw [Finset.sum_add_distrib]; congr 1
          dsimp only [cPHc]; rw [← (hshift cPH).1, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
        have hWPH_add : (∑ t ∈ Finset.range cPH, t * directPall mm binLo (ch :: rest) t j) =
            (∑ t ∈ Finset.range cPH, t * directPall mm binLo rest t j) +
            2 * ((∑ t ∈ Finset.range cPHc, t * Pc t j) + delta * (∑ t ∈ Finset.range cPHc, Pc t j)) := by
          have hterm : ∀ t, t * directPall mm binLo (ch :: rest) t j =
              t * directPall mm binLo rest t j + t * (if delta ≤ t then 2 * Pc (t - delta) j else 0) := fun t => by
            rw [directPall_cons, Nat.mul_add]
          simp_rw [hterm]; rw [Finset.sum_add_distrib]; congr 1
          dsimp only [cPHc]; rw [← (hshift cPH).2, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        have h2b_d : 2 * mm.b0 + delta = mm.b0 + ch.bC := by dsimp [delta]; omega
        simp only [List.map_cons, List.sum_cons]
        constructor
        · rw [hPL_add, hWPL_add]; dsimp only [Pc, fLo, R, nLo, G] at hih1 hch_bd ⊢; push_cast at hih1 hch_bd ⊢
          have h2bdR : (2 : ℝ) * (mm.b0 : ℝ) + (delta : ℝ) = (mm.b0 : ℝ) + (ch.bC : ℝ) := by exact_mod_cast h2b_d
          have hlin1 : (2 : ℝ) * ((delta : ℝ) * ∑ x ∈ Finset.range cPLc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) +
              2 * (mm.b0 : ℝ) * (2 * ∑ x ∈ Finset.range cPLc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) =
              2 * (((mm.b0 : ℝ) + (ch.bC : ℝ)) * ∑ x ∈ Finset.range cPLc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) := by
            rw [← h2bdR]; ring
          linarith only [hih1, hch_bd.1, hlin1]
        · rw [hPH_add, hWPH_add]; dsimp only [Pc, fLo, R, nLo, G] at hih2 hch_bd ⊢; push_cast at hih2 hch_bd ⊢
          have h2bdR : (2 : ℝ) * (mm.b0 : ℝ) + (delta : ℝ) = (mm.b0 : ℝ) + (ch.bC : ℝ) := by exact_mod_cast h2b_d
          have hlin2 : (2 : ℝ) * ((delta : ℝ) * ∑ x ∈ Finset.range cPHc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) +
              (2 * (mm.b0 : ℝ) + 2) * (2 * ∑ x ∈ Finset.range cPHc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) =
              2 * (((mm.b0 : ℝ) + (ch.bC : ℝ) + 2) * ∑ x ∈ Finset.range cPHc, ((conv2DGrp mm.G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 mm.G binLo) (roughCountIn ch.U ch.bC mm.G ch.binC) (512 * mm.nTilesLo) ch.nC x j : ℕ) : ℝ)) := by
            rw [← h2bdR]; ring
          linarith only [hih2, hch_bd.2, hlin2]
    -- Bound ∑ splPairs via hspl! (Polymorphic in F so kernel never unfolds chunkPairs!)
    have hspl_sum_bd : ∀ (F : ChunkSplData × ℕ × ℕ → ℝ) (xs : List (ChunkSplData × ℕ × ℕ)),
        (∀ x ∈ xs, x.1.shP = shP ∧ (chunkSplLo x.1 phi ki j : ℝ) ≤ F x ∧ F x ≤ (chunkSplHi x.1 phi ki j : ℝ)) →
        ((xs.map fun x => chunkSplVal x.1 phi ki j).sum : ℝ) -
          ((xs.map fun x => if s < x.1.s0 then 0 else chunkNegLo x.1 (s - x.1.s0)).sum : ℝ) ≤
          (xs.map F).sum ∧
        (xs.map F).sum ≤
          ((xs.map fun x => chunkSplVal x.1 phi ki j).sum : ℝ) +
          ((xs.map fun x => if s < x.1.s0 then 0 else chunkPosHi x.1 (s - x.1.s0)).sum : ℝ) := by
      intro F xs; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hxs
        obtain ⟨hxP, h1_lo, h1_hi⟩ := hxs x List.mem_cons_self
        obtain ⟨hih1, hih2⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        have hlo : (chunkSplVal x.1 phi ki j : ℝ) - ((if s < x.1.s0 then 0 else chunkNegLo x.1 (s - x.1.s0) : ℕ) : ℝ) ≤
            (chunkSplLo x.1 phi ki j : ℝ) := by
          unfold chunkSplLo; rw [hxP]; dsimp [s]
          by_cases hlt : ki >>> shP < x.1.s0
          · rw [if_pos hlt, if_pos hlt]; unfold chunkSplVal; rw [hxP, if_pos hlt]; simp
          · rw [if_neg hlt, if_neg hlt]
            by_cases hle : chunkNegLo x.1 (ki >>> shP - x.1.s0) ≤ chunkSplVal x.1 phi ki j
            · rw [Nat.cast_sub hle]
            · rw [Nat.sub_eq_zero_of_le (show chunkSplVal x.1 phi ki j ≤ chunkNegLo x.1 (ki >>> shP - x.1.s0) by omega), Nat.cast_zero]
              have hleR : (chunkSplVal x.1 phi ki j : ℝ) ≤ (chunkNegLo x.1 (ki >>> shP - x.1.s0) : ℝ) := by exact_mod_cast (show chunkSplVal x.1 phi ki j ≤ chunkNegLo x.1 (ki >>> shP - x.1.s0) by omega)
              linarith only [hleR]
        have hhi : (chunkSplHi x.1 phi ki j : ℝ) ≤
            (chunkSplVal x.1 phi ki j : ℝ) + ((if s < x.1.s0 then 0 else chunkPosHi x.1 (s - x.1.s0) : ℕ) : ℝ) := by
          unfold chunkSplHi; rw [hxP]; dsimp [s]
          by_cases hlt : ki >>> shP < x.1.s0
          · rw [if_pos hlt, if_pos hlt]; unfold chunkSplVal; rw [hxP, if_pos hlt]; simp
          · rw [if_neg hlt, if_neg hlt]; push_cast; exact le_rfl
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have h1a := le_trans hlo h1_lo
        have h1b := le_trans h1_hi hhi
        exact ⟨by linarith only [h1a, hih1], by linarith only [h1b, hih2]⟩
    obtain ⟨hd1, hd2⟩ := hdir_sum_bd dirChunks hdir_ok
    obtain ⟨hs1, hs2⟩ := hspl_sum_bd (fun x => ∑ p ∈ chunkPairs G.q N (grpRes G j) (rcmU2 R x.2.1 x.2.2), Real.log ((p.1 : ℝ) * (p.2 : ℝ)))
      splChunks (fun x hx => ⟨(hsplAll x hx).1.1, hspl x hx ki hki j hj⟩)
    have hceil : (((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) : ℕ) : ℝ) / 16 ≤
        ((((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) + 15) >>> 4 : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hdiv : ∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j ≤
          16 * (((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) + 15) / 16) := by omega
      have hdivR : ((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j : ℕ) : ℝ) ≤
          16 * ((((∑ t ∈ Finset.range cPH, directPall mm binLo dirChunks t j) + 15) / 16 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith only [hdivR]
    have hmap_spl : (splPairs.map fun p => chunkSplVal p.1 phi ki j).sum = (splChunks.map fun x => chunkSplVal x.1 phi ki j).sum := by
      simp [splPairs, List.map_map]; rfl
    have hmap_neg : (splPairs.map fun p => if s < p.1.s0 then 0 else chunkNegLo p.1 (s - p.1.s0)).sum =
        (splChunks.map fun x => if s < x.1.s0 then 0 else chunkNegLo x.1 (s - x.1.s0)).sum := by
      simp [splPairs, List.map_map]; rfl
    have hmap_pos : (splPairs.map fun p => if s < p.1.s0 then 0 else chunkPosHi p.1 (s - p.1.s0)).sum =
        (splChunks.map fun x => if s < x.1.s0 then 0 else chunkPosHi x.1 (s - x.1.s0)).sum := by
      simp [splPairs, List.map_map]; rfl
    have hmap_sum_gen : ∀ (F : Finset ℕ → ℝ), ((splPairs.map Prod.snd).map F).sum =
        (splChunks.map fun x => F (rcmU2 R x.2.1 x.2.2)).sum := fun F => by
      dsimp only [splPairs]; rw [List.map_map, List.map_map]; rfl
    rw [hdecomp, hmap_sum_gen]
    dsimp [splSum, totNeg, totPos]; rw [hmap_spl, hmap_neg, hmap_pos]
    have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by positivity
    have hs1' := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
    have hs2' := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
    constructor
    · push_cast at hd1 hs1' ⊢; linarith only [hd1, hs1']
    · push_cast at hd2 hs2' hceil ⊢; linarith only [hd2, hs2', hceil]
  have hinit_eq : (splChunks.map fun x => (x.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache))) =
      splPairs.map fun p => (p.1, (⟨999999, 0, 0, 0, 0⟩ : ChunkSplCache)) := by
    simp [splPairs, List.map_map]
  rw [hinit_eq] at hok
  exact sweepHybridGrpOuter_sound_range (mm := mm) (binLo := binLo) (Pfn := directPall mm binLo dirChunks) (Tfn := fT_ext)
    (splPairs := splPairs) hm hb0_pos h3nLo hshP hshV hsP999 hsEnd (by simp [splPairs]; exact hspLen) hVLo hbLo
    (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact ⟨(hsplAll x hx).1.1, (hsplAll x hx).1.2, (hsplAll x hx).2⟩)
    hP_b rfl hPall_lt hTlt_ext
    rfl hp0 ht0 hok

private theorem checkRcmFinalHybridGrpRange_modMetaOK {mm : ModMeta} {rp : RcmFastParams} {rough57 shP shVal bFirst bDir nTilesDir sStart nSegs : ℕ}
    {splChunks : List (ChunkSplData × ℕ × ℕ)}
    (hok : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir sStart nSegs = true) :
    modMetaOK mm = true := by
  unfold checkRcmFinalHybridGrpRange at hok
  dsimp only at hok
  by_cases hrf : rcmFastOK mm rp = true
  · exact (rcmFastOK_facts hrf).1
  · have hrf' : rcmFastOK mm rp = false := Bool.eq_false_iff.mpr hrf
    simp [hrf'] at hok

theorem checkRcmFinalHybridGrp_sound {mm : ModMeta} {rp : RcmFastParams} {rough57 shP shVal bFirst bDir nTilesDir : ℕ}
    {splChunks : List (ChunkSplData × ℕ × ℕ)}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hspl : ∀ x ∈ splChunks, ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) x.1 (rcmU2 (2 ^ mm.rl) x.2.1 x.2.2))
    (hok : checkRcmFinalHybridGrp mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir = true) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  intro c hc hcq i hi1 hi2
  have hm := checkRcmFinalHybridGrpRange_modMetaOK hok
  obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := (modMetaOK_facts hm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hc hcq
  have hdiv := nat_lt_succ_div_mul (mm.last - mm.first) (2 ^ shP) (Nat.two_pow_pos _)
  rw [← Nat.shiftRight_eq_div_pow] at hdiv
  exact checkRcmFinalHybridGrpRange_sound hrough hspl hok c hc hcq i hi1 hi2 (by simp) (by rw [hcF] at hi1; rw [hcL] at hi2; simp; omega)

theorem knotOK_of_two_ranges {mm : ModMeta} {rp : RcmFastParams} {rough57 shP shVal bFirst bDir nTilesDir sMid : ℕ}
    {splChunks : List (ChunkSplData × ℕ × ℕ)}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hspl : ∀ x ∈ splChunks, ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) x.1 (rcmU2 (2 ^ mm.rl) x.2.1 x.2.2))
    (h1 : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir 0 sMid = true)
    (h2 : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir sMid (((mm.last - mm.first) >>> shP) + 1 - sMid) = true)
    (hle : sMid ≤ ((mm.last - mm.first) >>> shP) + 1) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  intro c hc hcq i hi1 hi2
  by_cases hlt : i - mm.first < sMid * 2 ^ shP
  · exact checkRcmFinalHybridGrpRange_sound hrough hspl h1 c hc hcq i hi1 hi2 (by simp) (by simpa using hlt)
  · have hm := checkRcmFinalHybridGrpRange_modMetaOK h1
    obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := (modMetaOK_facts hm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hc hcq
    have hdiv := nat_lt_succ_div_mul (mm.last - mm.first) (2 ^ shP) (Nat.two_pow_pos _)
    rw [← Nat.shiftRight_eq_div_pow] at hdiv
    exact checkRcmFinalHybridGrpRange_sound hrough hspl h2 c hc hcq i hi1 hi2 (by omega)
      (by rw [show sMid + (((mm.last - mm.first) >>> shP) + 1 - sMid) = ((mm.last - mm.first) >>> shP) + 1 by omega]; rw [hcF] at hi1; rw [hcL] at hi2; omega)

theorem knotOK_of_three_ranges {mm : ModMeta} {rp : RcmFastParams} {rough57 shP shVal bFirst bDir nTilesDir s1 s2 : ℕ}
    {splChunks : List (ChunkSplData × ℕ × ℕ)}
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hspl : ∀ x ∈ splChunks, ChunkSplOKGrp mm.G mm.first mm.step (mm.last - mm.first + 1) x.1 (rcmU2 (2 ^ mm.rl) x.2.1 x.2.2))
    (h1 : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir 0 s1 = true)
    (h2 : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir s1 (s2 - s1) = true)
    (h3 : checkRcmFinalHybridGrpRange mm rp rough57 shP shVal bFirst splChunks bDir nTilesDir s2 (((mm.last - mm.first) >>> shP) + 1 - s2) = true)
    (hle1 : s1 ≤ s2) (hle2 : s2 ≤ ((mm.last - mm.first) >>> shP) + 1) :
    ∀ c < 924, clsQ c = mm.G.q → ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  intro c hc hcq i hi1 hi2
  by_cases hlt1 : i - mm.first < s1 * 2 ^ shP
  · exact checkRcmFinalHybridGrpRange_sound hrough hspl h1 c hc hcq i hi1 hi2 (by simp) (by simpa using hlt1)
  · by_cases hlt2 : i - mm.first < s2 * 2 ^ shP
    · exact checkRcmFinalHybridGrpRange_sound hrough hspl h2 c hc hcq i hi1 hi2 (by omega)
        (by rw [show s1 + (s2 - s1) = s2 by omega]; exact hlt2)
    · have hm := checkRcmFinalHybridGrpRange_modMetaOK h1
      obtain ⟨_, hcF, hcL, _, _, _, _, _⟩ := (modMetaOK_facts hm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hc hcq
      have hdiv := nat_lt_succ_div_mul (mm.last - mm.first) (2 ^ shP) (Nat.two_pow_pos _)
      rw [← Nat.shiftRight_eq_div_pow] at hdiv
      exact checkRcmFinalHybridGrpRange_sound hrough hspl h3 c hc hcq i hi1 hi2 (by omega)
        (by rw [show s2 + (((mm.last - mm.first) >>> shP) + 1 - s2) = ((mm.last - mm.first) >>> shP) + 1 by omega]; rw [hcF] at hi1; rw [hcL] at hi2; omega)

end TA31D
