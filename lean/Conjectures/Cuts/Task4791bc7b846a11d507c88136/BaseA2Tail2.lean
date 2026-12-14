import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseA2Tail1

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt transpose_eq)
theorem projectRootFromBands_row_eq {tk f : ℕ} (B : TierBands tk)
    (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hb128 : ∀ bi < 7, (bandMaxGap tk bi + f - 1) / f < 128) :
    ∀ j < (copRes f).length,
      let rowW := 8 * tierN1 tk
      ((projectRootFromBands tk f B >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) =
        packed 8 (tierN1 tk) (fun i =>
          Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD j 0) (tierO tk + i)) := by
  have htk := B.htk
  set g := 14 - tk
  set rBits := rBitsOf f
  obtain ⟨hrBits_ge, _, _⟩ := rBitsOf_spec hf hf105
  let rowFn : ℕ → ℕ → ℕ := fun j binOff =>
    let u := oddEdgeC (16384 * 123 + 2 ^ tk * binOff)
    let v := oddEdgeC (16384 * 123 + 2 ^ tk * (binOff + 1))
    oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))
  have hrowFn_shift : ∀ j idx i,
      rowFn j (2 ^ g * idx + i) =
        oddCellCount f (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
          (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
           oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
          (oddIdx f ((copRes f).getD j 0)) := fun j idx i => by
    have hp : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
    have e1 : 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i) = 16384 * (123 + idx) + 2 ^ tk * i := by
      calc 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i)
          = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * i := by ring
        _ = 16384 * 123 + 16384 * idx + 2 ^ tk * i := by rw [hp]
        _ = 16384 * (123 + idx) + 2 ^ tk * i := by ring
    have e2 : 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (i + 1) := by
      calc 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i + 1)
          = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * (i + 1) := by ring
        _ = 16384 * 123 + 16384 * idx + 2 ^ tk * (i + 1) := by rw [hp]
        _ = 16384 * (123 + idx) + 2 ^ tk * (i + 1) := by ring
    dsimp only [rowFn]; rw [e1, e2]
  unfold projectRootFromBands
  dsimp only
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
    forceTripleList_eq, forceTripleList_eq, forceTripleList_eq,
    forcePairList_eq, forcePairList_eq, forceTripleList_eq,
    forcePairList_eq, forcePairList_eq, forcePairList_eq, forcePairList_eq,
    forceNatList_eq, forceNatList_eq, forceNatList_eq, forceNatList_eq,
    forceNatList_eq, forceNatList_eq, forceNatList_eq, forceNatList_eq,
    forceNatList_eq, forceNatList_eq, forceNatList_eq, forceNatList_eq,
    forceNatList_eq, forceNatList_eq, forceNatList_eq]
  have hrowBits : (1 <<< (3 + g)) = 8 * 2 ^ g := by rw [Nat.one_shiftLeft, pow_add]; rfl
  have hremOf : ∀ idx < 541,
      force (subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1))
        (pat1 64 11 * ((1 <<< 32) - 1))
        (if 0 < tk then mkCompactMasks 13 64 32 else [])
        (if 1 < tk then mkCompactMasks 12 64 32 else [])
        (if 2 < tk then mkCompactMasks 11 64 32 else []) tk (sbEdgesC idx))
        (fun e32 => remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96)
          (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else [])
          (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) e32) =
      packed (8 * f) (2 ^ g) (fun i => oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i) % f) := fun idx hidx => by
    rw [force_eq, subEdgesTier_unused _ _ _ _ _ _ (mkCompactMasks 13 64 32) (mkCompactMasks 12 64 32)
      (mkCompactMasks 11 64 32) tk (sbEdgesC idx)
      (fun h => by simp [show 0 < tk by omega])
      (fun h => by simp [show 1 < tk by omega])
      (fun h => by simp [show 2 < tk by omega]),
      subEdgesTier_eq htk hidx]
    have hre := remEdgesPre_eq (g := g) (by omega) hf105
      (fun i => oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
      (fun i _ => (oddEdgeC_le_500M _).trans (by decide))
    unfold remEdgesPre at hre ⊢
    by_cases h96 : 96 ≤ 8 * f
    · simpa only [h96, ite_true] using hre
    · simpa only [h96, ite_false] using hre
  have hfin_eq : ∀ (u len : ℕ → ℕ),
      (∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 256) →
      let res := finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
        (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
        (if 8 * f = 1 <<< (3 + rBits) then [] else mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
        (preSwaps (3 + rBits + g) (swapsOf rBits g))
        (packed (8 * f) (2 ^ g) (fun i => u i % f))
        (packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r)))
      res.length = (copRes f).length ∧
      ∀ j < (copRes f).length, res.getD j 0 =
        packed 8 (2 ^ g) (fun i => oddCellCount f (u i) (len i) (oddIdx f ((copRes f).getD j 0))) := fun u len hcnt => by
    have hf_eq := finishSBToRows_getD (by omega : 0 < f) hrBits_ge hswap u len hcnt
    dsimp only at hf_eq
    by_cases h : 8 * f = 1 <<< (3 + rBits)
    · have hswapSm : finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
          (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1)) []
          (preSwaps (3 + rBits + g) (swapsOf rBits g))
          (packed (8 * f) (2 ^ g) (fun i => u i % f))
          (packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r))) =
        finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
          (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
          (mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
          (preSwaps (3 + rBits + g) (swapsOf rBits g))
          (packed (8 * f) (2 ^ g) (fun i => u i % f))
          (packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r))) := by
        unfold finishSBToRows
        rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, ite_eq_left h, ite_eq_left h]
      dsimp only
      rw [ite_eq_left h, hswapSm]
      exact hf_eq
    · dsimp only
      rw [ite_eq_right h]; exact hf_eq
  have hR1_res :
      let rR1 := projBandTree 16384 (1 <<< (3 + g))
        (fun idx x =>
          force (applySpreadMasks (mkSpreadMasks g (1 <<< tk) (8 * f)) x) fun xF =>
          force (expandBits1to8 tk (pat1 (8 * f) g) xF) fun loc =>
          force (force (subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1))
            (pat1 64 11 * ((1 <<< 32) - 1))
            (if 0 < tk then mkCompactMasks 13 64 32 else [])
            (if 1 < tk then mkCompactMasks 12 64 32 else [])
            (if 2 < tk then mkCompactMasks 11 64 32 else []) tk (sbEdgesC idx)) fun e32 =>
            remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96)
              (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else [])
              (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) e32) fun rem8f =>
          finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
            (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
            (if 8 * f = 1 <<< (3 + rBits) then [] else mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
            (preSwaps (3 + rBits + g) (swapsOf rBits g)) rem8f loc)
        320 0 320 B.bR1
      rR1.length = (copRes f).length ∧
      ∀ j < (copRes f).length, rR1.getD j 0 = packed 8 (2 ^ g * 320) (fun i => rowFn j (2 ^ g * 0 + i)) := by
    dsimp only
    rw [B.hR1]
    have hpack_eq : packed 16384 320 (fun k => sbWord tk (1 * 2 ^ tk) k) =
        packed 16384 320 (fun k => sbWord tk (1 * 2 ^ tk) (0 + k)) :=
      pack_congr 16384 320 fun k _ => by rw [Nat.zero_add]
    rw [hpack_eq]
    have htree := projBandTree_spec 16384 g (copRes f).length (by decide)
      (fun idx x =>
        force (applySpreadMasks (mkSpreadMasks g (1 <<< tk) (8 * f)) x) fun xF =>
        force (expandBits1to8 tk (pat1 (8 * f) g) xF) fun loc =>
        force (force (subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1))
          (pat1 64 11 * ((1 <<< 32) - 1))
          (if 0 < tk then mkCompactMasks 13 64 32 else [])
          (if 1 < tk then mkCompactMasks 12 64 32 else [])
          (if 2 < tk then mkCompactMasks 11 64 32 else []) tk (sbEdgesC idx)) fun e32 =>
          remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96)
            (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else [])
            (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) e32) fun rem8f =>
        finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
          (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
          (if 8 * f = 1 <<< (3 + rBits) then [] else mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
          (preSwaps (3 + rBits + g) (swapsOf rBits g)) rem8f loc)
      (fun idx => sbWord tk (1 * 2 ^ tk) idx) rowFn 320 0 320 (by decide) le_rfl
    rw [← hrowBits] at htree
    refine htree ?_ ?_
    · intro k hk
      rw [Nat.zero_add]
      unfold sbWord
      have hbits : 1 * 2 ^ tk * 2 ^ (14 - tk) = 16384 := by
        rw [Nat.one_mul, ← pow_add, show tk + (14 - tk) = 14 by omega]; decide
      conv_rhs => rw [← hbits]
      exact packed_lt _ _ _ (fun i hi =>
        (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          (by simpa only [Nat.one_mul] using r1_gap_le_pow htk hk hi)))
    · intro k hk
      rw [Nat.zero_add, force_eq, force_eq, force_eq, hremOf k (by omega)]
      let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + k) + 2 ^ tk * i)
      let len : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + k) + 2 ^ tk * (i + 1)) - u i
      have hlen_le : ∀ i < 2 ^ g, len i ≤ 2 ^ tk := fun i hi => r1_gap_le_pow htk hk hi
      have hsb : sbWord tk (1 * 2 ^ tk) k = packed (2 ^ tk) (2 ^ g) (fun i => oddPayload (u i) (len i)) := by
        unfold sbWord; simp only [Nat.one_mul]; rfl
      rw [hsb, show (1 <<< tk) = 2 ^ tk by rw [Nat.one_shiftLeft]]
      have hfit_tk : Fits (2 ^ tk) (2 ^ g) (fun i => oddPayload (u i) (len i)) := fun i hi =>
        (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hlen_le i hi))
      have hpow_le : 2 ^ tk ≤ 8 * f := by
        have : 2 ^ tk ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3)
        omega
      have hexp := expandBits1to8_eq htk hf (fun i => oddPayload (u i) (len i))
        (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hlen_le i hi)))
      rw [← pat1_eq (8 * f) g (by omega)] at hexp
      rw [applySpreadMasks_eq g (2 ^ tk) (8 * f) (Nat.two_pow_pos tk) hpow_le _ hfit_tk, hexp]
      have hloc_eq : packed (8 * f) (2 ^ g)
          (fun i => packed 8 (2 ^ tk) (fun j => if (oddPayload (u i) (len i)).testBit j then 1 else 0)) =
          packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r)) := by
        refine pack_congr (8 * f) (2 ^ g) fun i hi => ?_
        have hlt_f : 2 ^ tk ≤ f := by
          have : 2 ^ tk ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3)
          omega
        unfold packed word
        have hsp : f = 2 ^ tk + (f - 2 ^ tk) := by omega
        conv_rhs => arg 1; rw [hsp]
        rw [Finset.sum_range_add]
        have hlc_eq : ∀ r < f, localCount f (u i) (len i) r =
            if r < len i ∧ oddLive (u i + r) = true then 1 else 0 := fun r hr => by
          unfold localCount
          have hlen_lt_f : len i < f := (hlen_le i hi).trans_lt (by
            have : 2 ^ tk ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3)
            omega)
          by_cases hcond : r < len i ∧ oddLive (u i + r) = true
          · rw [ite_eq_left hcond]
            have hfilt : (range (len i)).filter (fun t => oddLive (u i + t) && decide (t % f = r)) = {r} := by
              ext t; simp only [mem_filter, mem_range, mem_singleton, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨hlt, _, hm⟩; rwa [Nat.mod_eq_of_lt (hlt.trans hlen_lt_f)] at hm
              · rintro rfl; exact ⟨hcond.1, hcond.2, Nat.mod_eq_of_lt hr⟩
            rw [hfilt]; simp
          · rw [ite_eq_right hcond]
            have hfilt : (range (len i)).filter (fun t => oddLive (u i + t) && decide (t % f = r)) = ∅ := by
              ext t; simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and, Bool.and_eq_true, decide_eq_true_eq]
              intro hlt hlv hm
              rw [Nat.mod_eq_of_lt (hlt.trans hlen_lt_f)] at hm
              subst hm; exact hcond ⟨hlt, hlv⟩
            rw [hfilt]; simp
        have hz : ∑ x ∈ range (f - 2 ^ tk), localCount f (u i) (len i) (2 ^ tk + x) * (2 ^ 8) ^ (2 ^ tk + x) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' : x < f - 2 ^ tk := mem_range.mp hx
            rw [hlc_eq _ (by omega), ite_eq_right (by have := hlen_le i hi; omega), Nat.zero_mul]
        rw [hz, Nat.add_zero]
        refine sum_congr rfl fun r hr => ?_
        have hr' : r < 2 ^ tk := mem_range.mp hr
        dsimp only
        rw [hlc_eq r (by omega), oddPayload_testBit]
        by_cases hcond : r < len i ∧ oddLive (u i + r) = true
        · simp [hcond.1, hcond.2]
        · rw [ite_eq_right hcond]
          by_cases hrl : r < len i
          · have hfl : oddLive (u i + r) = false := by
              cases hv : oddLive (u i + r); rfl; exact absurd ⟨hrl, hv⟩ hcond
            simp [hrl, hfl]
          · simp [hrl]
      rw [hloc_eq]
      have hcnt256 : ∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 256 := fun i hi r _ => by
        have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
        have hlen_lt : len i ≤ 8 := (hlen_le i hi).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3))
        have hdiv : (len i + f - 1) / f ≤ 1 :=
          (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
        omega
      obtain ⟨hl, hg⟩ := hfin_eq u len hcnt256
      refine ⟨hl, fun j hj => ?_⟩
      rw [hg j hj]
      exact pack_congr 8 (2 ^ g) fun i _ => (hrowFn_shift j k i).symm
  have hR2_res : ∀ (bi start cnt bandW : ℕ), bi < 7 → 0 < cnt → start + cnt ≤ 541 →
      (∀ k < cnt, 1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (start + k) ≤ bandMaxGap tk bi ∧
        bandMaxGap tk bi ≤ bandW0 bi * 2 ^ tk) →
      bandW = packed (16384 * bandW0 bi) cnt (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (start + k)) →
      let W0 := bandW0 bi
      let W := W0 * (1 <<< tk)
      let mg := bandMaxGap tk bi
      let b := (mg + f - 1) / f
      let W' := max W (max (f * b) (8 * f))
      let K := f / 8
      let res :=
        force (pat1 W' g) fun opW' =>
        force ((1 <<< W') - 1) fun trunc =>
        force (repeatBits f b opW') fun pat =>
        force (pat * repeatBitsBin 4 8 K 1) fun hitsM =>
        force (opW' * ((1 <<< (8 * K)) - 1)) fun outM =>
        force (opW' * 255) fun outT =>
        force (opW' * (sKeep3 &&& trunc)) fun k3 =>
        force (opW' * (sMove3 &&& trunc)) fun m3 =>
        force (opW' * (sKeep2 &&& trunc)) fun k2 =>
        force (opW' * (sMove2 &&& trunc)) fun m2 =>
        force (opW' * (sKeep1 &&& trunc)) fun k1 =>
        force (opW' * (sMove1 &&& trunc)) fun m1 =>
        force (opW' * (sKeep0 &&& trunc)) fun k0 =>
        force (opW' * (sMove0 &&& trunc)) fun m0 =>
        forcePairList (if W = W' then [] else mkSpreadMasks g W W') fun smWtoW' =>
        forceTripleList (if W' = 8 * f then [] else mkCompactMasks g W' (8 * f)) fun cmW'to8f =>
        projBandTree (16384 * W0) (1 <<< (3 + g))
          (fun idx x =>
            force (projR2SBPre W W' f b K k3 m3 k2 m2 k1 m1 k0 m0 pat hitsM outM outT smWtoW' cmW'to8f x) fun loc =>
            force (force (subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1))
              (pat1 64 11 * ((1 <<< 32) - 1))
              (if 0 < tk then mkCompactMasks 13 64 32 else [])
              (if 1 < tk then mkCompactMasks 12 64 32 else [])
              (if 2 < tk then mkCompactMasks 11 64 32 else []) tk (sbEdgesC idx)) fun e32 =>
              remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96)
                (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else [])
                (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) e32) fun rem8f =>
            finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
              (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
              (if 8 * f = 1 <<< (3 + rBits) then [] else mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
              (preSwaps (3 + rBits + g) (swapsOf rBits g)) rem8f loc)
          cnt start cnt bandW
      res.length = (copRes f).length ∧
      ∀ j < (copRes f).length, res.getD j 0 = packed 8 (2 ^ g * cnt) (fun i => rowFn j (2 ^ g * start + i)) := by
    intro bi start cnt bandW hbi hcnt hbd hgap hbandW
    dsimp only
    rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
      force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
      forcePairList_eq, forceTripleList_eq, hbandW]
    have hW0_pos : 0 < bandW0 bi := by interval_cases bi <;> decide
    have hsb_pos : 0 < 16384 * bandW0 bi := by omega
    obtain ⟨hmg1, _, hmgW⟩ := hgap 0 hcnt
    have hb_pos : 0 < (bandMaxGap tk bi + f - 1) / f :=
      Nat.div_pos (by omega) (by omega)
    have hfb_ge : bandMaxGap tk bi ≤ f * ((bandMaxGap tk bi + f - 1) / f) := by
      have hdm := Nat.div_add_mod (bandMaxGap tk bi + f - 1) f
      have hlt := Nat.mod_lt (bandMaxGap tk bi + f - 1) (by omega : 0 < f)
      omega
    have hW_eq : bandW0 bi * (1 <<< tk) = bandW0 bi * 2 ^ tk := by rw [Nat.one_shiftLeft]
    have htree2 := projBandTree_spec (16384 * bandW0 bi) g (copRes f).length hsb_pos
      (fun idx x =>
        force (projR2SBPre (bandW0 bi * (1 <<< tk))
          (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f)))
          f ((bandMaxGap tk bi + f - 1) / f) (f / 8)
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sKeep3 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sMove3 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sKeep2 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sMove2 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sKeep1 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sMove1 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sKeep0 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            (sMove0 &&& ((1 <<< max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) - 1)))
          (repeatBits f ((bandMaxGap tk bi + f - 1) / f)
            (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g))
          (repeatBits f ((bandMaxGap tk bi + f - 1) / f)
            (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g) *
            repeatBitsBin 4 8 (f / 8) 1)
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g *
            ((1 <<< (8 * (f / 8))) - 1))
          (pat1 (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) g * 255)
          (if bandW0 bi * (1 <<< tk) = max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))
           then [] else mkSpreadMasks g (bandW0 bi * (1 <<< tk))
             (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))))
          (if max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f)) = 8 * f
           then [] else mkCompactMasks g
             (max (bandW0 bi * (1 <<< tk)) (max (f * ((bandMaxGap tk bi + f - 1) / f)) (8 * f))) (8 * f)) x) fun loc =>
        force (force (subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1))
          (pat1 64 11 * ((1 <<< 32) - 1))
          (if 0 < tk then mkCompactMasks 13 64 32 else [])
          (if 1 < tk then mkCompactMasks 12 64 32 else [])
          (if 2 < tk then mkCompactMasks 11 64 32 else []) tk (sbEdgesC idx)) fun e32 =>
          remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96)
            (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else [])
            (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) e32) fun rem8f =>
        finishSBToRows f rBits g (pat1 (8 * f) g) ((1 <<< (1 <<< (3 + g))) - 1)
          (mkOrbitTopMasks (8 * f) (pat1 (8 * f) g) (Nat.log2 f + 1))
          (if 8 * f = 1 <<< (3 + rBits) then [] else mkSpreadMasks g (8 * f) (1 <<< (3 + rBits)))
          (preSwaps (3 + rBits + g) (swapsOf rBits g)) rem8f loc)
      (fun idx => sbWord tk (bandW0 bi * 2 ^ tk) idx) rowFn cnt start cnt hcnt le_rfl
    rw [← hrowBits] at htree2
    refine htree2 ?_ ?_
    · intro k hk
      unfold sbWord
      have hbits : bandW0 bi * 2 ^ tk * 2 ^ (14 - tk) = 16384 * bandW0 bi := by
        rw [Nat.mul_assoc, ← pow_add, show tk + (14 - tk) = 14 by omega,
          show (2 : ℕ) ^ 14 = 16384 by decide, Nat.mul_comm]
      rw [← hbits]
      obtain ⟨_, hsk, hwk⟩ := hgap k hk
      exact packed_lt _ _ _ (fun i hi =>
        (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          ((baseGapC_le htk (by omega) hi).trans (hsk.trans hwk))))
    · intro k hk
      rw [force_eq, force_eq, hremOf (start + k) (by omega)]
      obtain ⟨_, hsk, hwk⟩ := hgap k hk
      let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * i)
      let len : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * (i + 1)) - u i
      have hlen_mg : ∀ i < 2 ^ g, len i ≤ bandMaxGap tk bi := fun i hi =>
        (baseGapC_le htk (by omega) hi).trans hsk
      have hlen_W : ∀ i < 2 ^ g, len i ≤ bandW0 bi * 2 ^ tk := fun i hi => (hlen_mg i hi).trans hwk
      have hlen_fb : ∀ i < 2 ^ g, len i ≤ f * ((bandMaxGap tk bi + f - 1) / f) := fun i hi =>
        (hlen_mg i hi).trans hfb_ge
      have hW_pos : 0 < bandW0 bi * 2 ^ tk := Nat.mul_pos hW0_pos (Nat.two_pow_pos _)
      set W := bandW0 bi * 2 ^ tk
      set b := (bandMaxGap tk bi + f - 1) / f
      set W' := max W (max (f * b) (8 * f))
      have hpr := projR2SBPre_eq (W := W) (W' := W') (f := f) (b := b) (g := g)
        hW_pos (le_max_left _ _) hf hodd hf105 hb_pos (hb128 bi hbi)
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
        u len hlen_W hlen_fb
      have hpr' : projR2SBPre W W' f b (f / 8)
          (pat1 W' g * (sKeep3 &&& ((1 <<< W') - 1))) (pat1 W' g * (sMove3 &&& ((1 <<< W') - 1)))
          (pat1 W' g * (sKeep2 &&& ((1 <<< W') - 1))) (pat1 W' g * (sMove2 &&& ((1 <<< W') - 1)))
          (pat1 W' g * (sKeep1 &&& ((1 <<< W') - 1))) (pat1 W' g * (sMove1 &&& ((1 <<< W') - 1)))
          (pat1 W' g * (sKeep0 &&& ((1 <<< W') - 1))) (pat1 W' g * (sMove0 &&& ((1 <<< W') - 1)))
          (repeatBits f b (pat1 W' g)) (repeatBits f b (pat1 W' g) * repeatBitsBin 4 8 (f / 8) 1)
          (pat1 W' g * ((1 <<< (8 * (f / 8))) - 1)) (pat1 W' g * 255)
          (if W = W' then [] else mkSpreadMasks g W W')
          (if W' = 8 * f then [] else mkCompactMasks g W' (8 * f))
          (sbWord tk W (start + k)) =
          packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r)) := by
        have hsb : sbWord tk W (start + k) = packed W (2 ^ g) (fun i => oddPayload (u i) (len i)) := rfl
        rw [hsb]
        dsimp only at hpr
        unfold projR2SBPre at hpr ⊢
        rw [force_eq, force_eq, force_eq] at hpr ⊢
        by_cases h1 : W = W'
        · by_cases h2 : W' = 8 * f
          · rw [ite_eq_left h1, ite_eq_left h2] at hpr ⊢; exact hpr
          · rw [ite_eq_left h1, ite_eq_right h2] at hpr ⊢; rw [ite_eq_right h2]; exact hpr
        · by_cases h2 : W' = 8 * f
          · rw [ite_eq_right h1, ite_eq_left h2] at hpr ⊢; rw [ite_eq_right h1]; exact hpr
          · rw [ite_eq_right h1, ite_eq_right h2] at hpr ⊢; rw [ite_eq_right h1, ite_eq_right h2]; exact hpr
      rw [hW_eq, hpr']
      have hcnt256 : ∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 256 := fun i hi r _ => by
        have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
        have hdiv : (len i + f - 1) / f ≤ b :=
          Nat.div_le_div_right (by have := hlen_mg i hi; omega)
        have hb' := hb128 bi hbi
        omega
      obtain ⟨hl, hg⟩ := hfin_eq u len hcnt256
      dsimp only [u, len] at hl hg
      refine ⟨hl, fun j hj => ?_⟩
      rw [hg j hj]
      exact pack_congr 8 (2 ^ g) fun i _ => (hrowFn_shift j (start + k) i).symm
  have hconcat : ∀ (s1 c1 c2 : ℕ) (L R : List ℕ),
      L.length = (copRes f).length → R.length = (copRes f).length →
      (∀ j < (copRes f).length, L.getD j 0 = packed 8 (2 ^ g * c1) (fun i => rowFn j (2 ^ g * s1 + i))) →
      (∀ j < (copRes f).length, R.getD j 0 = packed 8 (2 ^ g * c2) (fun i => rowFn j (2 ^ g * (s1 + c1) + i))) →
      (concatRowLists (1 <<< (3 + g) * c1) L R).length = (copRes f).length ∧
      ∀ j < (copRes f).length, (concatRowLists (1 <<< (3 + g) * c1) L R).getD j 0 =
        packed 8 (2 ^ g * (c1 + c2)) (fun i => rowFn j (2 ^ g * s1 + i)) := fun s1 c1 c2 L R hL hR hLg hRg => by
    refine ⟨by rw [concatRowLists_length _ _ _ (hL.trans hR.symm), hL], fun j hj => ?_⟩
    rw [concatRowLists_getD _ _ _ j (hL.trans hR.symm) (hL.symm ▸ hj), hLg j hj, hRg j hj, hrowBits]
    have hR' : packed 8 (2 ^ g * c2) (fun i => rowFn j (2 ^ g * (s1 + c1) + i)) =
        packed 8 (2 ^ g * c2) (fun i => rowFn j (2 ^ g * s1 + (2 ^ g * c1 + i))) :=
      pack_congr 8 _ fun i _ => by congr 1; ring
    rw [hR', show 8 * 2 ^ g * c1 = 8 * (2 ^ g * c1) by ring]
    exact packed_concat_eq2 8 (2 ^ g * c1) (2 ^ g * c2) (2 ^ g * (c1 + c2)) (by ring)
      (fun i => rowFn j (2 ^ g * s1 + i))
  have hb0 := hR2_res 0 320 126 B.b0 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 0) (by decide) hk) B.h0
  have hb1 := hR2_res 1 446 26 B.b1 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 1) (by decide) hk) B.h1
  have hb2 := hR2_res 2 472 19 B.b2 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 2) (by decide) hk) B.h2
  have hb3 := hR2_res 3 491 16 B.b3 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 3) (by decide) hk) B.h3
  have hb4 := hR2_res 4 507 14 B.b4 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 4) (by decide) hk) B.h4
  have hb5 := hR2_res 5 521 11 B.b5 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 5) (by decide) hk) B.h5
  have hb6 := hR2_res 6 532 9 B.b6 (by decide) (by decide) (by decide) (fun k hk => band_gapTk_le htk (bi := 6) (by decide) hk) B.h6
  have hc01 := hconcat 0 320 126 _ _ hR1_res.1 hb0.1 hR1_res.2 hb0.2
  have hc23 := hconcat 446 26 19 _ _ hb1.1 hb2.1 hb1.2 hb2.2
  have hc45 := hconcat 491 16 14 _ _ hb3.1 hb4.1 hb3.2 hb4.2
  have hc67 := hconcat 521 11 9 _ _ hb5.1 hb6.1 hb5.2 hb6.2
  have hcL := hconcat 0 446 45 _ _ hc01.1 hc23.1 hc01.2 hc23.2
  have hcR := hconcat 491 30 20 _ _ hc45.1 hc67.1 hc45.2 hc67.2
  have hcAll := hconcat 0 491 50 _ _ hcL.1 hcR.1 hcL.2 hcR.2
  obtain ⟨hAllLen, hAllGet⟩ := hcAll
  intro j hj
  have hrow_fit : ∀ j' < (copRes f).length, Fits 8 (2 ^ g * 541) (fun i => rowFn j' (2 ^ g * 0 + i)) := fun j' _ i hi => by
    dsimp only
    rw [Nat.mul_zero, Nat.zero_add]
    set idx := i / 2 ^ g
    set off := i % 2 ^ g
    have hidx : idx < 541 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr (by rw [Nat.mul_comm]; exact hi)
    have hoff : off < 2 ^ g := Nat.mod_lt i (Nat.two_pow_pos g)
    have hi_eq : i = 2 ^ g * idx + off := (Nat.div_add_mod i (2 ^ g)).symm
    rw [hi_eq, hrowFn_shift j' idx off]
    have hle : oddCellCount f (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off))
        (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off))
        (oddIdx f ((copRes f).getD j' 0)) ≤
        (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off) + f - 1) / f := by
      rw [← localCount_rot_eq (by omega) (oddIdx_lt (by omega) _)]
      exact localCount_le (by omega)
    have hgap_i := baseGapC_le htk hidx hoff
    by_cases hr1 : idx < 320
    · have h8 : oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) -
          oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off) ≤ 8 :=
        (r1_gap_le_pow htk hr1 hoff).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3))
      have hdiv : (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) -
          oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off) + f - 1) / f ≤ 1 :=
        (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
      omega
    · obtain ⟨bi, hbi, hsb_le⟩ := sbMaxGap_le_bandMaxGap htk (by omega) hidx
      have hdiv : (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) -
          oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off) + f - 1) / f ≤ (bandMaxGap tk bi + f - 1) / f :=
        Nat.div_le_div_right (by omega)
      have hb' := hb128 bi hbi
      omega
  obtain ⟨hskip1, _⟩ := tierSkip_spec htk
  rw [trimAndPackRows_extract htk _ (fun j' i => rowFn j' (2 ^ g * 0 + i)) hAllLen hAllGet hrow_fit hj]
  refine pack_congr 8 (tierN1 tk) fun i hi => ?_
  rw [Nat.mul_zero, Nat.zero_add]
  have h16k : 16384 = 2 ^ tk * 2 ^ g := by rw [← pow_add, show tk + g = 14 by omega]; decide
  have he1 : 16384 * 123 + 2 ^ tk * (tierSkip tk + i) = 2 ^ tk * (tierO tk + i) := by
    calc 16384 * 123 + 2 ^ tk * (tierSkip tk + i)
        = (2 ^ tk * 2 ^ g) * 123 + 2 ^ tk * (tierSkip tk + i) := by rw [h16k]
      _ = 2 ^ tk * (123 * 2 ^ g + tierSkip tk + i) := by ring
      _ = 2 ^ tk * (tierO tk + i) := by rw [hskip1]
  have he2 : 16384 * 123 + 2 ^ tk * (tierSkip tk + i + 1) = 2 ^ tk * (tierO tk + i + 1) := by
    calc 16384 * 123 + 2 ^ tk * (tierSkip tk + i + 1)
        = (2 ^ tk * 2 ^ g) * 123 + 2 ^ tk * (tierSkip tk + i + 1) := by rw [h16k]
      _ = 2 ^ tk * (123 * 2 ^ g + tierSkip tk + i + 1) := by ring
      _ = 2 ^ tk * (tierO tk + i + 1) := by rw [hskip1]
  dsimp only [rowFn]
  rw [he1, he2]
  have hc_mem : (copRes f).getD j 0 ∈ copRes f := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  exact oddCellCount_eq_count htk (by omega) hodd (copRes_mem.mp hc_mem).1 (by omega) (by omega)
def spreadChunkedTree (w1 w2 : ℕ) (sm : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then applySpreadMasks sm x
    else
      let mid := nc / 2
      force (x &&& ((1 <<< (w1 * 16384 * mid)) - 1)) fun xL =>
      force (x >>> (w1 * 16384 * mid)) fun xR =>
      force (spreadChunkedTree w1 w2 sm mid mid xL) fun yL =>
      force (spreadChunkedTree w1 w2 sm (nc - mid) (nc - mid) xR) fun yR =>
        yL + (yR <<< (w2 * 16384 * mid))
def spreadChunked (w1 w2 len x : ℕ) : ℕ :=
  if w1 = w2 then x
  else
    let nc := (len + 16383) / 16384
    forcePairList (mkSpreadMasks 14 w1 w2) fun sm =>
      spreadChunkedTree w1 w2 sm nc nc x
private theorem spreadChunkedTree_eq {w1 w2 : ℕ} (hw1 : 0 < w1) (hw : w1 ≤ w2) :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 16384 * nc → Fits w1 len f →
      spreadChunkedTree w1 w2 (mkSpreadMasks 14 w1 w2) fuel nc (packed w1 len f) = packed w2 len f
  | 0, nc, len, f, hnf, hln, _ => by
    have h0 : nc = 0 := by omega
    subst h0
    have hl0 : len = 0 := by omega
    subst hl0; simp [spreadChunkedTree, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit => by
    unfold spreadChunkedTree
    by_cases h0 : nc = 0
    · subst h0
      have hl0 : len = 0 := by omega
      subst hl0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1
        rw [ite_eq_left rfl]
        have hpad : ∀ w, packed w len f = packed w (2 ^ 14) (fun i => if i < len then f i else 0) := fun w => by
          unfold packed word
          have hsp : 2 ^ 14 = len + (2 ^ 14 - len) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz : ∑ x ∈ range (2 ^ 14 - len), (if len + x < len then f (len + x) else 0) * (2 ^ w) ^ (len + x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [show ¬ len + x < len by omega]
          rw [hz, Nat.add_zero]
          exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
        rw [hpad w1, hpad w2]
        exact applySpreadMasks_eq 14 w1 w2 hw1 hw _ (fun i _ => by split_ifs with h; exact hfit i h; exact Nat.two_pow_pos _)
      · rw [ite_eq_right h1, force_eq, force_eq, force_eq, force_eq]
        set mid := nc / 2
        have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
        have hmlt : mid < nc := Nat.div_lt_self (by omega) (by decide)
        by_cases hle : 16384 * mid ≤ len
        · have hlo : packed w1 len f &&& ((1 <<< (w1 * 16384 * mid)) - 1) = packed w1 (16384 * mid) f := by
            have hs := packed_slice_range (w := w1) (N := len) (off := 0) (len := 16384 * mid) hw1 (by omega) f hfit
            simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add, Nat.mul_assoc] using hs
          have hhi : packed w1 len f >>> (w1 * 16384 * mid) =
              packed w1 (len - 16384 * mid) (fun i => f (16384 * mid + i)) := by
            have hs := packed_slice_range (w := w1) (N := len) (off := 16384 * mid) (len := len - 16384 * mid)
              hw1 (by omega) f hfit
            have hlt : packed w1 len f >>> (w1 * 16384 * mid) < 2 ^ (w1 * (len - 16384 * mid)) := by
              rw [Nat.shiftRight_eq_div_pow]
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              rw [← pow_add, show w1 * (len - 16384 * mid) + w1 * 16384 * mid = w1 * len by
                rw [Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hle]]
              exact packed_lt w1 len f hfit
            rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
            simpa only [Nat.mul_assoc] using hs
          rw [hlo, hhi,
            spreadChunkedTree_eq hw1 hw mid mid (16384 * mid) f le_rfl le_rfl (fun i hi => hfit i (by omega)),
            spreadChunkedTree_eq hw1 hw (nc - mid) (nc - mid) (len - 16384 * mid)
              (fun i => f (16384 * mid + i)) le_rfl (by rw [Nat.mul_sub]; omega) (fun i hi => hfit _ (by omega)),
            Nat.mul_assoc w2 16384 mid]
          exact packed_concat_eq2 w2 (16384 * mid) (len - 16384 * mid) len (by omega) f
        · have hlt_w1 : packed w1 len f < 2 ^ (w1 * 16384 * mid) :=
            (packed_lt w1 len f hfit).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left w1 (by omega)))
          have hlo : packed w1 len f &&& ((1 <<< (w1 * 16384 * mid)) - 1) = packed w1 len f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_w1]
          have hhi : packed w1 len f >>> (w1 * 16384 * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_w1]
          have hz : (0 : ℕ) = packed w1 0 (fun _ => 0) := by simp [packed, word]
          rw [hlo, hhi, spreadChunkedTree_eq hw1 hw mid mid len f le_rfl (by omega) hfit]
          conv_lhs => rw [hz, spreadChunkedTree_eq hw1 hw (nc - mid) (nc - mid) 0 (fun _ => 0) le_rfl (by omega) (fun _ h => by omega)]
          simp [packed, word]
theorem spreadChunked_eq {w1 w2 len : ℕ} (hw1 : 0 < w1) (hw : w1 ≤ w2) (f : ℕ → ℕ) (hfit : Fits w1 len f) :
    spreadChunked w1 w2 len (packed w1 len f) = packed w2 len f := by
  unfold spreadChunked
  by_cases h : w1 = w2
  · subst h; simp
  · rw [ite_eq_right h, forcePairList_eq]
    have hbd : len ≤ 16384 * ((len + 16383) / 16384) := by
      have hdm := Nat.div_add_mod (len + 16383) 16384
      have hlt := Nat.mod_lt (len + 16383) (by decide : 0 < 16384)
      omega
    exact spreadChunkedTree_eq hw1 hw _ _ len f le_rfl hbd hfit
structure CondHist (tk f bw : ℕ) where
  htk : tk < 4
  hf : 0 < f
  hbw : 0 < bw
  word : ℕ
  hfit : ∀ j < (copRes f).length, ∀ i < tierN1 tk,
    Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD j 0) (tierO tk + i) < 2 ^ bw
  hrow : ∀ j < (copRes f).length,
    let rowW := bw * tierN1 tk
    ((word >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) =
      packed bw (tierN1 tk) (fun i =>
        Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD j 0) (tierO tk + i))
def CondHist.rowWord {tk f bw : ℕ} (H : CondHist tk f bw) (j : ℕ) : ℕ :=
  let rowW := bw * tierN1 tk
  (H.word >>> (rowW * j)) &&& ((1 <<< rowW) - 1)
theorem count_root_lt_256 {tk f c i : ℕ} (htk : tk < 4) (hf : 9 ≤ f) (hodd : f % 2 = 1)
    (hc : c < f) (hi : i < tierN1 tk)
    (hb128 : ∀ bi < 7, (bandMaxGap tk bi + f - 1) / f < 128) :
    Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) < 2 ^ 8 := by
  rw [← oddCellCount_eq_count htk (by omega) hodd hc (by omega) (by omega)]
  have hskip := tierSkip_spec htk
  set g := 14 - tk
  set binOff := tierSkip tk + i
  set idx := binOff / 2 ^ g
  set off := binOff % 2 ^ g
  have hidx : idx < 541 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr
    ((Nat.add_lt_add_left hi _).trans_le hskip.2)
  have hoff : off < 2 ^ g := Nat.mod_lt binOff (Nat.two_pow_pos g)
  have h16k : 16384 = 2 ^ tk * 2 ^ g := by rw [← pow_add, show tk + g = 14 by omega]; decide
  have he1 : 2 ^ tk * (tierO tk + i) = 16384 * (123 + idx) + 2 ^ tk * off := by
    have hdm : 2 ^ g * idx + off = tierSkip tk + i := Nat.div_add_mod binOff (2 ^ g)
    calc 2 ^ tk * (tierO tk + i) = 2 ^ tk * (123 * 2 ^ g + (tierSkip tk + i)) := by rw [← hskip.1, Nat.add_assoc]
      _ = 2 ^ tk * (123 * 2 ^ g + (2 ^ g * idx + off)) := by rw [← hdm]
      _ = (2 ^ tk * 2 ^ g) * (123 + idx) + 2 ^ tk * off := by ring
      _ = 16384 * (123 + idx) + 2 ^ tk * off := by rw [← h16k]
  have he2 : 2 ^ tk * (tierO tk + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (off + 1) := by
    rw [Nat.mul_add, Nat.mul_one, he1]; ring
  have hgap := baseGapC_le htk hidx hoff
  rw [← he1, ← he2] at hgap
  have hle : oddCellCount f (oddEdgeC (2 ^ tk * (tierO tk + i)))
      (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i))) (oddIdx f c) ≤
      (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) + f - 1) / f := by
    rw [← localCount_rot_eq (by omega) (oddIdx_lt (by omega) c)]
    exact localCount_le (by omega)
  by_cases hr1 : idx < 320
  · have h8 : oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) ≤ 8 := by
      rw [he1, he2]
      exact (r1_gap_le_pow htk hr1 hoff).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3))
    have hdiv : (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) + f - 1) / f ≤ 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
    omega
  · obtain ⟨bi, hbi, hsb_le⟩ := sbMaxGap_le_bandMaxGap htk (by omega) hidx
    have hdiv : (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) + f - 1) / f ≤
        (bandMaxGap tk bi + f - 1) / f :=
      Nat.div_le_div_right (by omega)
    have hb' := hb128 bi hbi
    omega
def mkRootHist {tk f : ℕ} (B : TierBands tk)
    (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hb128 : ∀ bi < 7, (bandMaxGap tk bi + f - 1) / f < 128)
    (c : Cache (projectRootFromBands tk f B)) : CondHist tk f 8 where
  htk := B.htk
  hf := by omega
  hbw := by decide
  word := c.val
  hfit := fun j hj i hi => by
    have hmem : (copRes f).getD j 0 ∈ copRes f := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact count_root_lt_256 B.htk hf hodd (copRes_mem.mp hmem).1 hi hb128
  hrow := fun j hj => by rw [c.eq]; exact projectRootFromBands_row_eq B hf hodd hf105 hswap hb128 j hj
theorem count_one_lt_2p16 {tk d c i : ℕ} (htk : tk < 4) (hi : i < tierN1 tk) :
    Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 c (tierO tk + i) < 2 ^ 16 := by
  have hle1 : Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 c (tierO tk + i) ≤
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) := by
    rw [count_one_eq_card, count_one_eq_card]
    exact Finset.card_le_card (fun m hm => by
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1, hm.2.2.1, show m % 1 = 0 % 1 by rw [Nat.mod_one, Nat.mod_one]⟩)
  have h1 := (oddCellCount_eq_count (tk := tk) (f := 1) (c := 0) (b := tierO tk + i)
    htk (by decide) (by decide) (by decide) (by omega) (by omega)).symm
  have hoc : oddCellCount 1 (oddEdgeC (2 ^ tk * (tierO tk + i)))
      (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i))) (oddIdx 1 0) ≤
      oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) := by
    unfold oddCellCount
    calc ((range _).filter _).card ≤ (range _).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_range _
  have hskip := tierSkip_spec htk
  set g := 14 - tk
  set binOff := tierSkip tk + i
  set idx := binOff / 2 ^ g
  set off := binOff % 2 ^ g
  have hidx : idx < 541 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr
    ((Nat.add_lt_add_left hi _).trans_le hskip.2)
  have hoff : off < 2 ^ g := Nat.mod_lt binOff (Nat.two_pow_pos g)
  have h16k : 16384 = 2 ^ tk * 2 ^ g := by rw [← pow_add, show tk + g = 14 by omega]; decide
  have he1 : 2 ^ tk * (tierO tk + i) = 16384 * (123 + idx) + 2 ^ tk * off := by
    have hdm : 2 ^ g * idx + off = tierSkip tk + i := Nat.div_add_mod binOff (2 ^ g)
    calc 2 ^ tk * (tierO tk + i) = 2 ^ tk * (123 * 2 ^ g + (tierSkip tk + i)) := by rw [← hskip.1, Nat.add_assoc]
      _ = 2 ^ tk * (123 * 2 ^ g + (2 ^ g * idx + off)) := by rw [← hdm]
      _ = (2 ^ tk * 2 ^ g) * (123 + idx) + 2 ^ tk * off := by ring
      _ = 16384 * (123 + idx) + 2 ^ tk * off := by rw [← h16k]
  have he2 : 2 ^ tk * (tierO tk + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (off + 1) := by
    rw [Nat.mul_add, Nat.mul_one, he1]; ring
  have hgap := baseGapC_le htk hidx hoff
  rw [← he1, ← he2] at hgap
  have hchk : (List.range 4).all (fun t => (List.range 541).all (fun k => decide (sbMaxGap t k < 65536))) = true := by
    decide +kernel
  have hmg_lt : sbMaxGap tk idx < 65536 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchk tk (List.mem_range.mpr htk)) idx (List.mem_range.mpr hidx))
  omega
private theorem copRes_sum_eq (f : ℕ) (g : ℕ → ℕ) :
    ((copRes f).map g).sum = ∑ c ∈ (range f).filter (fun c => c.Coprime f), g c := by
  have hnd : (copRes f).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext c
  simp [copRes]
theorem count_div_sum_eq {f d B : ℕ} (hf : 0 < f) (hd : 0 < d) (hdf : d ∣ f)
    (hfw : f ∣ wheel43) (bin : ℕ → ℕ) (r b : ℕ) (hr : r < d) (hrc : r.Coprime d) :
    ((copRes f).map fun c => if c % d = r then Low43.BinTransfer.count f B bin 1 c b else 0).sum =
      Low43.BinTransfer.count d B bin 1 r b := by
  rw [copRes_sum_eq]
  have hZ := Low43.BinTransfer.prim_weighted_count_eq (B := B) hf hd hdf hfw bin 1 b
    (fun c => if c % d = r then (1 : ℤ) else 0) (fun x y hxy => by simp [hxy])
  have hlhs : ∑ c ∈ (range f).filter (fun c => c.Coprime f),
      (if c % d = r then (1 : ℤ) else 0) * (Low43.BinTransfer.count f B bin 1 c b : ℤ) =
      ((∑ c ∈ (range f).filter (fun c => c.Coprime f),
        if c % d = r then Low43.BinTransfer.count f B bin 1 c b else 0 : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  have hrhs : ∑ c ∈ (range d).filter (fun c => c.Coprime d),
      (if c % d = r then (1 : ℤ) else 0) * (Low43.BinTransfer.count d B bin 1 c b : ℤ) =
      (Low43.BinTransfer.count d B bin 1 r b : ℤ) := by
    rw [Finset.sum_eq_single r]
    · simp [Nat.mod_eq_of_lt hr]
    · intro c hc hne
      have hclt : c < d := mem_range.mp (mem_filter.mp hc).1
      simp [Nat.mod_eq_of_lt hclt, hne]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_range.mpr hr, hrc⟩) h
  rw [hlhs, hrhs] at hZ
  exact_mod_cast hZ
def sumMatchingRows (d r : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | c :: cs, w :: ws, acc =>
    force acc fun acc =>
      sumMatchingRows d r cs ws (if c % d = r then acc + w else acc)
private theorem sumMatchingRows_eq (d r w n : ℕ) :
    ∀ (cs ws : List ℕ) (f : ℕ → ℕ → ℕ) (acc : ℕ → ℕ),
      cs.length = ws.length →
      (∀ k < cs.length, ws.getD k 0 = packed w n (f (cs.getD k 0))) →
      sumMatchingRows d r cs ws (packed w n acc) =
        packed w n (fun i => acc i + (cs.map fun c => if c % d = r then f c i else 0).sum)
  | [], [], _, _, _, _ => by simp [sumMatchingRows]
  | c :: cs, x :: ws, f, acc, hlen, hws => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hx : x = packed w n (f c) := by simpa [List.getD] using hws 0 (by simp)
    have hrest : ∀ k < cs.length, ws.getD k 0 = packed w n (f (cs.getD k 0)) := fun k hk => by
      simpa [List.getD] using hws (k + 1) (by simp; omega)
    unfold sumMatchingRows
    rw [force_eq, hx]
    by_cases hm : c % d = r
    · rw [ite_eq_left hm, pack_add, sumMatchingRows_eq d r w n cs ws f (fun i => acc i + f c i) hlen hrest]
      refine pack_congr w n fun i _ => by simp [hm, Nat.add_assoc]
    · rw [ite_eq_right hm, sumMatchingRows_eq d r w n cs ws f acc hlen hrest]
      refine pack_congr w n fun i _ => by simp [hm]
def computeDivHist (tk f d bw wordF : ℕ) : ℕ :=
  let n1 := tierN1 tk
  let rowWF := bw * n1
  let nc := (n1 + 16383) / 16384
  let csF := copRes f
  let csD := copRes d
  force ((1 <<< rowWF) - 1) fun maskF =>
  forcePairList (if bw = 16 then [] else mkSpreadMasks 14 bw 16) fun sm =>
  forceNatList ((List.range csF.length).map fun j =>
    force ((wordF >>> (rowWF * j)) &&& maskF) fun rwF =>
      if bw = 16 then rwF else spreadChunkedTree bw 16 sm nc nc rwF) fun rows16 =>
    packRowWords (16 * n1) (csD.map fun r => sumMatchingRows d r csF rows16 0)
theorem computeDivHist_row_eq {tk f d bw : ℕ} (H : CondHist tk f bw)
    (hbw16 : bw ≤ 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43) :
    ∀ j < (copRes d).length,
      let rowW := 16 * tierN1 tk
      ((computeDivHist tk f d bw H.word >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) =
        packed 16 (tierN1 tk) (fun i =>
          Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 ((copRes d).getD j 0) (tierO tk + i)) := by
  have htk := H.htk
  unfold computeDivHist
  dsimp only
  rw [force_eq, forcePairList_eq, forceNatList_eq, packRowWords_eq]
  set n1 := tierN1 tk
  set rows16 := (List.range (copRes f).length).map fun j =>
    force ((H.word >>> (bw * n1 * j)) &&& ((1 <<< (bw * n1)) - 1)) fun rwF =>
      if bw = 16 then rwF else spreadChunkedTree bw 16 (if bw = 16 then [] else mkSpreadMasks 14 bw 16)
        ((n1 + 16383) / 16384) ((n1 + 16383) / 16384) rwF
  have hrows_len : rows16.length = (copRes f).length := by simp [rows16]
  have hrows_get : ∀ k < (copRes f).length, rows16.getD k 0 =
      packed 16 n1 (fun i => Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD k 0) (tierO tk + i)) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hrows_len.symm ▸ hk)]
    dsimp only [rows16]
    rw [List.getElem_map, List.getElem_range, force_eq, H.hrow k hk]
    by_cases h16 : bw = 16
    · subst h16; simp [n1]
    · rw [ite_eq_right h16, ite_eq_right h16]
      have hbd : n1 ≤ 16384 * ((n1 + 16383) / 16384) := by
        have hdm := Nat.div_add_mod (n1 + 16383) 16384
        have hlt := Nat.mod_lt (n1 + 16383) (by decide : 0 < 16384)
        omega
      exact spreadChunkedTree_eq H.hbw hbw16 _ _ n1 _ le_rfl hbd (H.hfit k hk)
  have hrow_eq : ∀ r ∈ copRes d,
      sumMatchingRows d r (copRes f) rows16 0 =
        packed 16 n1 (fun i => Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 r (tierO tk + i)) := fun r hr => by
    have h0 : (0 : ℕ) = packed 16 n1 (fun _ => 0) := by simp [packed, word]
    rw [h0, sumMatchingRows_eq d r 16 n1 (copRes f) rows16
      (fun c i => Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 c (tierO tk + i))
      (fun _ => 0) hrows_len.symm hrows_get]
    refine pack_congr 16 n1 fun i _ => ?_
    rw [Nat.zero_add]
    obtain ⟨hrlt, hrcop⟩ := copRes_mem.mp hr
    exact count_div_sum_eq H.hf hd hdf hfw (logBin (tierR tk)) r (tierO tk + i) hrlt hrcop
  intro j hj
  have hmap_len : ((copRes d).map fun r => sumMatchingRows d r (copRes f) rows16 0).length = (copRes d).length :=
    List.length_map _
  have hfit_rows : Fits (16 * n1) ((copRes d).map fun r => sumMatchingRows d r (copRes f) rows16 0).length
      (fun k => ((copRes d).map fun r => sumMatchingRows d r (copRes f) rows16 0).getD k 0) := fun k hk => by
    dsimp only
    rw [List.getD_eq_getElem _ _ hk, List.getElem_map]
    have hmem : (copRes d)[k]'(hmap_len ▸ hk) ∈ copRes d := List.getElem_mem _
    rw [hrow_eq _ hmem]
    exact packed_lt 16 n1 _ (fun i hi => count_one_lt_2p16 htk hi)
  rw [packed_extract_lane _ hfit_rows (hmap_len.symm ▸ hj),
    List.getD_eq_getElem _ _ (hmap_len.symm ▸ hj), List.getElem_map, ← List.getD_eq_getElem _ 0 hj]
  have hmem : (copRes d).getD j 0 ∈ copRes d := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  exact hrow_eq _ hmem
def divHist {tk f d bw : ℕ} (H : CondHist tk f bw)
    (hbw16 : bw ≤ 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43)
    (c : Cache (computeDivHist tk f d bw H.word)) : CondHist tk d 16 where
  htk := H.htk
  hf := hd
  hbw := by decide
  word := c.val
  hfit := fun _ _ i hi => count_one_lt_2p16 H.htk hi
  hrow := fun j hj => by rw [c.eq]; exact computeDivHist_row_eq H hbw16 hd hdf hfw j hj
structure PrimHist (tk : ℕ) where
  htk : tk < 4
  word : ℕ
  hword : word = packed (tierW tk) (tierN1 tk)
    (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i))
def sumListWords : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: ws, acc => force acc fun acc => sumListWords ws (acc + w)
private theorem sumListWords_eq (w n : ℕ) : ∀ (ws : List ℕ) (f : ℕ → ℕ → ℕ) (acc : ℕ → ℕ),
    (∀ k < ws.length, ws.getD k 0 = packed w n (f k)) →
    sumListWords ws (packed w n acc) = packed w n (fun i => acc i + ∑ k ∈ range ws.length, f k i)
  | [], _, _, _ => by simp [sumListWords]
  | x :: ws, f, acc, hws => by
    have hx : x = packed w n (f 0) := by simpa [List.getD] using hws 0 (by simp)
    have hrest : ∀ k < ws.length, ws.getD k 0 = packed w n (f (k + 1)) := fun k hk => by
      simpa [List.getD] using hws (k + 1) (by simp; omega)
    unfold sumListWords
    rw [force_eq, hx, pack_add, sumListWords_eq w n ws (fun k => f (k + 1)) (fun i => acc i + f 0 i) hrest]
    refine pack_congr w n fun i _ => by rw [List.length_cons, Finset.sum_range_succ']; omega
def computePrimHist0 (word9 : ℕ) : ℕ :=
  let n1 := tierN1 0
  let rowW := 8 * n1
  let nc := (n1 + 16383) / 16384
  force ((1 <<< rowW) - 1) fun mask9 =>
  forcePairList (mkSpreadMasks 14 8 25) fun sm =>
  forceNatList ((List.range 6).map fun j =>
    force ((word9 >>> (rowW * j)) &&& mask9) fun rw9 =>
      spreadChunkedTree 8 25 sm nc nc rw9) fun rows25 =>
    sumListWords rows25 0
theorem computePrimHist0_eq (H9 : CondHist 0 9 8) :
    computePrimHist0 H9.word =
      packed (tierW 0) (tierN1 0)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR 0)) 1 0 (tierO 0 + i)) := by
  unfold computePrimHist0
  dsimp only
  rw [force_eq, forcePairList_eq, forceNatList_eq]
  have hlen9 : (copRes 9).length = 6 := by decide
  have h0 : (0 : ℕ) = packed 25 (tierN1 0) (fun _ => 0) := by simp [packed, word]
  conv_lhs => arg 2; rw [h0]
  set rows25 := (List.range 6).map fun j =>
    force ((H9.word >>> (8 * tierN1 0 * j)) &&& ((1 <<< (8 * tierN1 0)) - 1)) fun rw9 =>
      spreadChunkedTree 8 25 (mkSpreadMasks 14 8 25) ((tierN1 0 + 16383) / 16384) ((tierN1 0 + 16383) / 16384) rw9
  have hget : ∀ k < rows25.length, rows25.getD k 0 =
      packed 25 (tierN1 0) (fun i => Low43.BinTransfer.count 9 Bval (logBin (tierR 0)) 1 ((copRes 9).getD k 0) (tierO 0 + i)) := fun k hk => by
    have hk6 : k < 6 := by simpa [rows25] using hk
    rw [List.getD_eq_getElem _ _ hk]
    dsimp only [rows25]
    rw [List.getElem_map, List.getElem_range, force_eq, H9.hrow k (hlen9.symm ▸ hk6)]
    exact spreadChunkedTree_eq (by decide) (by decide) _ _ (tierN1 0) _ le_rfl (by decide) (H9.hfit k (hlen9.symm ▸ hk6))
  rw [sumListWords_eq 25 (tierN1 0) rows25 _ (fun _ => 0) hget]
  refine pack_congr 25 (tierN1 0) fun i _ => ?_
  rw [Nat.zero_add]
  have hrlen : rows25.length = (copRes 9).length := by simp [rows25, hlen9]
  rw [hrlen]
  have hlist_sum : ∑ k ∈ range (copRes 9).length,
      Low43.BinTransfer.count 9 Bval (logBin (tierR 0)) 1 ((copRes 9).getD k 0) (tierO 0 + i) =
      ((copRes 9).map fun c => if c % 1 = 0 then Low43.BinTransfer.count 9 Bval (logBin (tierR 0)) 1 c (tierO 0 + i) else 0).sum := by
    have aux : ∀ (l : List ℕ) (g : ℕ → ℕ), ∑ k ∈ range l.length, g (l.getD k 0) = (l.map g).sum := fun l g => by
      induction l with
      | nil => simp
      | cons a xs ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]; simp [List.getD, Nat.add_comm]
    rw [aux (copRes 9) (fun c => Low43.BinTransfer.count 9 Bval (logBin (tierR 0)) 1 c (tierO 0 + i))]
    simp only [Nat.mod_one, ite_true]
  rw [hlist_sum]
  have h9w : 9 ∣ wheel43 := by decide
  exact count_div_sum_eq (by decide) (by decide) (one_dvd 9) h9w (logBin (tierR 0)) 0 (tierO 0 + i) (by decide) (by decide)
def mkPrimHist0 (H9 : CondHist 0 9 8) (c : Cache (computePrimHist0 H9.word)) : PrimHist 0 where
  htk := by decide
  word := c.val
  hword := by rw [c.eq]; exact computePrimHist0_eq H9
private theorem logBin_half {R1 R2 n : ℕ} (hR1 : 0 < R1) (hR2 : 0 < R2) (hR : R1 = 2 * R2) (hn : 0 < n) :
    logBin ⟨R2, hR2⟩ n = logBin ⟨R1, hR1⟩ n / 2 := by
  have h1 := logBin_bounds ⟨R1, hR1⟩ hn
  have h2 := logBin_bounds ⟨R2, hR2⟩ hn
  set k1 := logBin ⟨R1, hR1⟩ n
  set k2 := logBin ⟨R2, hR2⟩ n
  have hR1r : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast hR1
  have hR2r : (0 : ℝ) < (R2 : ℝ) := by exact_mod_cast hR2
  have hReq : (R1 : ℝ) = 2 * (R2 : ℝ) := by exact_mod_cast hR
  have hlo : (2 * k2 : ℝ) < (k1 : ℝ) + 1 := by
    have a : (k2 : ℝ) / (R2 : ℝ) < ((k1 : ℝ) + 1) / (R1 : ℝ) := h2.1.trans_lt h1.2
    rw [hReq, div_lt_div_iff₀ hR2r (by positivity)] at a
    nlinarith
  have hhi : (k1 : ℝ) < (2 * k2 + 2 : ℝ) := by
    have a : (k1 : ℝ) / (R1 : ℝ) < ((k2 : ℝ) + 1) / (R2 : ℝ) := h1.1.trans_lt h2.2
    rw [hReq, div_lt_div_iff₀ (by positivity) hR2r] at a
    nlinarith
  have hloN : 2 * k2 < k1 + 1 := by exact_mod_cast hlo
  have hhiN : k1 < 2 * k2 + 2 := by exact_mod_cast hhi
  omega
private theorem count_dyadic_pair {tk b : ℕ} (htk : tk < 3) :
    Low43.BinTransfer.count 1 Bval (logBin (tierR (tk + 1))) 1 0 b =
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * b) +
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * b + 1) := by
  rw [count_one_eq_card, count_one_eq_card, count_one_eq_card, ← Finset.card_union_of_disjoint]
  · congr 1
    ext m
    simp only [mem_union, mem_filter, mem_Icc, Nat.mod_one, and_true]
    constructor
    · rintro ⟨hm, hcop, hlb, hmd⟩
      have hdiv : logBin (tierR (tk + 1)) m = logBin (tierR tk) m / 2 := by
        have hR : (tierR tk : ℕ) = 2 * (tierR (tk + 1) : ℕ) := by interval_cases tk <;> decide
        exact logBin_half (tierR tk).2 (tierR (tk + 1)).2 hR (by omega)
      rw [hdiv] at hlb
      by_cases hpar : logBin (tierR tk) m % 2 = 0
      · left; exact ⟨hm, hcop, by omega, hmd⟩
      · right; exact ⟨hm, hcop, by omega, hmd⟩
    · rintro (⟨hm, hcop, hlb, hmd⟩ | ⟨hm, hcop, hlb, hmd⟩)
      · have hdiv : logBin (tierR (tk + 1)) m = logBin (tierR tk) m / 2 := by
          have hR : (tierR tk : ℕ) = 2 * (tierR (tk + 1) : ℕ) := by interval_cases tk <;> decide
          exact logBin_half (tierR tk).2 (tierR (tk + 1)).2 hR (by omega)
        exact ⟨hm, hcop, by rw [hdiv, hlb]; omega, hmd⟩
      · have hdiv : logBin (tierR (tk + 1)) m = logBin (tierR tk) m / 2 := by
          have hR : (tierR tk : ℕ) = 2 * (tierR (tk + 1) : ℕ) := by interval_cases tk <;> decide
          exact logBin_half (tierR tk).2 (tierR (tk + 1)).2 hR (by omega)
        exact ⟨hm, hcop, by rw [hdiv, hlb]; omega, hmd⟩
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (mem_filter.mp hm1).2.2.1
    have h2 := (mem_filter.mp hm2).2.2.1
    omega
private theorem count_262k_1009292_zero :
    Low43.BinTransfer.count 1 Bval (logBin (tierR 1)) 1 0 1009292 = 0 := by
  rw [count_one_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  simp only [mem_Icc] at hm
  rintro ⟨hcop, hlb, _⟩
  have hm47 : 47 ≤ m := by
    by_contra hlt
    have hchk : (List.range 47).all (fun k => decide (k < 2 ∨ ¬ k.Coprime wheel43)) = true := by decide +kernel
    have hk := of_decide_eq_true (List.all_eq_true.mp hchk m (List.mem_range.mpr (by omega)))
    rcases hk with h2 | hnc <;> omega
  have hedge : Task4791Edges.edge (2 * 1009293) ≤ 47 := by decide +kernel
  have hge : 1009293 ≤ logBin (tierR 1) m :=
    (le_index_dyadic (tierR_mul_pow 1 (by decide)) (by omega) (by omega)).mp (hedge.trans hm47)
  omega
def pairCompactTree (w1 w2 mLo : ℕ) (cm : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then
      force ((x &&& mLo) + ((x >>> w1) &&& mLo)) fun s =>
        applyCompactMasks cm s
    else
      let mid := nc / 2
      force (x &&& ((1 <<< (2 * w1 * 16384 * mid)) - 1)) fun xL =>
      force (x >>> (2 * w1 * 16384 * mid)) fun xR =>
      force (pairCompactTree w1 w2 mLo cm mid mid xL) fun yL =>
      force (pairCompactTree w1 w2 mLo cm (nc - mid) (nc - mid) xR) fun yR =>
        yL + (yR <<< (w2 * 16384 * mid))
private theorem pairCompactTree_eq {w1 w2 : ℕ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw : w2 ≤ 2 * w1) :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 16384 * nc →
      Fits w1 (2 * len) f → (∀ i < len, f (2 * i) + f (2 * i + 1) < 2 ^ w2) →
      pairCompactTree w1 w2 (patMask (2 * w1) w1 14) (mkCompactMasks 14 (2 * w1) w2) fuel nc
        (packed w1 (2 * len) f) = packed w2 len (fun i => f (2 * i) + f (2 * i + 1))
  | 0, nc, len, _, hnf, hln, _, _ => by
    have h0 : nc = 0 := by omega
    subst h0
    have hl0 : len = 0 := by omega
    subst hl0; simp [pairCompactTree, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit, hsum => by
    unfold pairCompactTree
    by_cases h0 : nc = 0
    · subst h0
      have hl0 : len = 0 := by omega
      subst hl0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1
        rw [ite_eq_left rfl, force_eq]
        have hlen16 : len ≤ 2 ^ 14 := by omega
        let g : ℕ → ℕ := fun i => if i < len then f (2 * i) + f (2 * i + 1) * 2 ^ w1 else 0
        have hpairs : packed w1 (2 * len) f = packed (2 * w1) (2 ^ 14) g := by
          rw [← low_packed_eq2, Low43.HistLanes.pairs w1 len f, low_packed_eq2]
          unfold packed word
          have hsp : 2 ^ 14 = len + (2 ^ 14 - len) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz : ∑ x ∈ range (2 ^ 14 - len), g (len + x) * (2 ^ (2 * w1)) ^ (len + x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [g, show ¬ len + x < len by omega]
          rw [hz, Nat.add_zero]
          exact sum_congr rfl fun i hi => by simp [g, mem_range.mp hi]
        have hg_fit : Fits (2 * w1) (2 ^ 14) g := fun i _ => by
          dsimp only [g]; split_ifs with hi
          · exact pair_bound le_rfl (hfit (2 * i) (by omega)) (hfit (2 * i + 1) (by omega))
          · exact Nat.two_pow_pos _
        rw [hpairs, patMask_eq (2 * w1) w1 14 (by omega),
          packed_and_mask (by omega) (by omega) g hg_fit,
          packed_shr_and_mask (by omega) (by omega) g hg_fit, pack_add]
        have hsum_pack : packed (2 * w1) (2 ^ 14) (fun i => g i % 2 ^ w1 + (g i >>> w1) % 2 ^ w1) =
            packed (2 * w1) (2 ^ 14) (fun i => if i < len then f (2 * i) + f (2 * i + 1) else 0) := by
          refine pack_congr (2 * w1) (2 ^ 14) fun i _ => ?_
          dsimp only [g]; split_ifs with hi
          · have h0' := hfit (2 * i) (by omega)
            have h1' := hfit (2 * i + 1) (by omega)
            have e1 : (f (2 * i) + f (2 * i + 1) * 2 ^ w1) % 2 ^ w1 = f (2 * i) := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0']
            have e2 : (f (2 * i) + f (2 * i + 1) * 2 ^ w1) >>> w1 = f (2 * i + 1) := by
              rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w1),
                Nat.div_eq_of_lt h0', Nat.zero_add]
            rw [e1, e2, Nat.mod_eq_of_lt h1']
          · simp
        rw [hsum_pack, applyCompactMasks_eq 14 (2 * w1) w2 hw2 hw _ (fun i _ => by
          split_ifs with hi; exact hsum i hi; exact Nat.two_pow_pos _)]
        unfold packed word
        have hsp : 2 ^ 14 = len + (2 ^ 14 - len) := by omega
        conv_lhs => rw [hsp, Finset.sum_range_add]
        have hz : ∑ x ∈ range (2 ^ 14 - len), (if len + x < len then f (2 * (len + x)) + f (2 * (len + x) + 1) else 0) * (2 ^ w2) ^ (len + x) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [show ¬ len + x < len by omega]
        rw [hz, Nat.add_zero]
        exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
      · rw [ite_eq_right h1, force_eq, force_eq, force_eq, force_eq]
        set mid := nc / 2
        have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
        have hmlt : mid < nc := Nat.div_lt_self (by omega) (by decide)
        have hbits_eq : 2 * w1 * 16384 * mid = w1 * (2 * (16384 * mid)) := by ring
        by_cases hle : 16384 * mid ≤ len
        · have hlo : packed w1 (2 * len) f &&& ((1 <<< (2 * w1 * 16384 * mid)) - 1) =
              packed w1 (2 * (16384 * mid)) f := by
            rw [hbits_eq]
            have hs := packed_slice_range (w := w1) (N := 2 * len) (off := 0) (len := 2 * (16384 * mid))
              hw1 (by omega) f hfit
            simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using hs
          have hhi : packed w1 (2 * len) f >>> (2 * w1 * 16384 * mid) =
              packed w1 (2 * (len - 16384 * mid)) (fun i => f (2 * (16384 * mid) + i)) := by
            rw [hbits_eq]
            have hs := packed_slice_range (w := w1) (N := 2 * len) (off := 2 * (16384 * mid))
              (len := 2 * (len - 16384 * mid)) hw1 (by omega) f hfit
            have hlt : packed w1 (2 * len) f >>> (w1 * (2 * (16384 * mid))) <
                2 ^ (w1 * (2 * (len - 16384 * mid))) := by
              rw [Nat.shiftRight_eq_div_pow]
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              rw [← pow_add, show w1 * (2 * (len - 16384 * mid)) + w1 * (2 * (16384 * mid)) = w1 * (2 * len) by
                rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hle]]
              exact packed_lt w1 (2 * len) f hfit
            rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
          rw [hlo, hhi,
            pairCompactTree_eq hw1 hw2 hw mid mid (16384 * mid) f le_rfl le_rfl
              (fun i hi => hfit i (by omega)) (fun i hi => hsum i (by omega)),
            pairCompactTree_eq hw1 hw2 hw (nc - mid) (nc - mid) (len - 16384 * mid)
              (fun i => f (2 * (16384 * mid) + i)) le_rfl (by rw [Nat.mul_sub]; omega)
              (fun i hi => hfit _ (by omega)) (fun i hi => by
                have e1 : 2 * (16384 * mid) + 2 * i = 2 * (16384 * mid + i) := by ring
                have e2 : 2 * (16384 * mid) + (2 * i + 1) = 2 * (16384 * mid + i) + 1 := by ring
                rw [e1, e2]; exact hsum _ (by omega))]
          have hR' : packed w2 (len - 16384 * mid)
              (fun i => f (2 * (16384 * mid) + 2 * i) + f (2 * (16384 * mid) + (2 * i + 1))) =
              packed w2 (len - 16384 * mid)
              (fun i => f (2 * (16384 * mid + i)) + f (2 * (16384 * mid + i) + 1)) :=
            pack_congr w2 _ fun i _ => by congr 1 <;> congr 1 <;> ring
          rw [hR', Nat.mul_assoc w2 16384 mid]
          exact packed_concat_eq2 w2 (16384 * mid) (len - 16384 * mid) len (by omega)
            (fun i => f (2 * i) + f (2 * i + 1))
        · have hlt_w1 : packed w1 (2 * len) f < 2 ^ (2 * w1 * 16384 * mid) :=
            (packed_lt w1 (2 * len) f hfit).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by
              rw [hbits_eq]; exact Nat.mul_le_mul_left w1 (by omega)))
          have hlo : packed w1 (2 * len) f &&& ((1 <<< (2 * w1 * 16384 * mid)) - 1) = packed w1 (2 * len) f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_w1]
          have hhi : packed w1 (2 * len) f >>> (2 * w1 * 16384 * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_w1]
          have hz : (0 : ℕ) = packed w1 (2 * 0) (fun _ => 0) := by simp [packed, word]
          rw [hlo, hhi, pairCompactTree_eq hw1 hw2 hw mid mid len f le_rfl (by omega) hfit hsum]
          conv_lhs => rw [hz, pairCompactTree_eq hw1 hw2 hw (nc - mid) (nc - mid) 0 (fun _ => 0)
            le_rfl (by omega) (fun _ h => by omega) (fun _ h => by omega)]
          simp [packed, word]
def computeCoarsenPrim (tk xPrev : ℕ) : ℕ :=
  let w1 := tierW tk
  let w2 := tierW (tk + 1)
  let n2 := tierN1 (tk + 1)
  let nc := (n2 + 16383) / 16384
  force (if tk = 1 then xPrev <<< w1 else xPrev) fun xAligned =>
  force (patMask (2 * w1) w1 14) fun mLo =>
  forceTripleList (mkCompactMasks 14 (2 * w1) w2) fun cm =>
    pairCompactTree w1 w2 mLo cm nc nc xAligned
theorem computeCoarsenPrim_eq {tk : ℕ} (htk : tk < 3) (P : PrimHist tk) :
    computeCoarsenPrim tk P.word =
      packed (tierW (tk + 1)) (tierN1 (tk + 1))
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR (tk + 1))) 1 0 (tierO (tk + 1) + i)) := by
  unfold computeCoarsenPrim
  dsimp only
  rw [force_eq, force_eq, forceTripleList_eq, P.hword]
  have hw1 : 0 < tierW tk := by interval_cases tk <;> decide
  have hw2 : 0 < tierW (tk + 1) := by interval_cases tk <;> decide
  have hwle : tierW (tk + 1) ≤ 2 * tierW tk := by interval_cases tk <;> decide
  have hnc : tierN1 (tk + 1) ≤ 16384 * ((tierN1 (tk + 1) + 16383) / 16384) := by
    interval_cases tk <;> decide
  have haligned : (if tk = 1 then packed (tierW tk) (tierN1 tk)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i)) <<< tierW tk
      else packed (tierW tk) (tierN1 tk)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i))) =
      packed (tierW tk) (2 * tierN1 (tk + 1))
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i)) := by
    interval_cases tk
    · simp only [show ¬ (0 : ℕ) = 1 by decide, ite_false]
      refine pack_congr (tierW 0) (tierN1 0) fun i _ => rfl
    · simp only [ite_true]
      rw [shl_one_packed]
      have hn : tierN1 1 + 1 = 2 * tierN1 2 := by decide
      rw [hn]
      refine pack_congr (tierW 1) (2 * tierN1 2) fun i _ => ?_
      cases i with
      | zero => exact count_262k_1009292_zero.symm
      | succ j =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        congr 1; change 1009293 + j = 2 * 504646 + (j + 1); omega
    · simp only [show ¬ (2 : ℕ) = 1 by decide, ite_false]
      refine pack_congr (tierW 2) (tierN1 2) fun i _ => rfl
  rw [haligned]
  have hfit : Fits (tierW tk) (2 * tierN1 (tk + 1))
      (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i)) := fun i hi => by
    have hlt16 : Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i) < 2 ^ 16 := by
      interval_cases tk
      · exact count_one_lt_2p16 (tk := 0) (by decide) (by simpa [tierN1] using hi)
      · cases i with
        | zero => rw [show 2 * tierO 2 + 0 = 1009292 by decide, count_262k_1009292_zero]; decide
        | succ j =>
          rw [show 2 * tierO 2 + (j + 1) = tierO 1 + j by change 2 * 504646 + (j + 1) = 1009293 + j; omega]
          exact count_one_lt_2p16 (tk := 1) (by decide) (by simp [tierN1] at hi ⊢; omega)
      · exact count_one_lt_2p16 (tk := 2) (by decide) (by simpa [tierN1] using hi)
    exact hlt16.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by interval_cases tk <;> decide))
  have hsum_lt : ∀ i < tierN1 (tk + 1),
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + 2 * i) +
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + (2 * i + 1)) <
      2 ^ tierW (tk + 1) := fun i hi => by
    have hp := count_dyadic_pair (tk := tk) (b := tierO (tk + 1) + i) htk
    have e1 : 2 * (tierO (tk + 1) + i) = 2 * tierO (tk + 1) + 2 * i := by ring
    rw [e1, Nat.add_assoc] at hp
    rw [← hp]
    exact (count_one_lt_2p16 (by omega) hi).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by interval_cases tk <;> decide))
  rw [pairCompactTree_eq hw1 hw2 hwle _ _ (tierN1 (tk + 1)) _ le_rfl hnc hfit hsum_lt]
  refine pack_congr (tierW (tk + 1)) (tierN1 (tk + 1)) fun i _ => ?_
  have hp := count_dyadic_pair (tk := tk) (b := tierO (tk + 1) + i) htk
  have e1 : 2 * (tierO (tk + 1) + i) = 2 * tierO (tk + 1) + 2 * i := by ring
  rw [e1, Nat.add_assoc] at hp
  exact hp.symm
def coarsenPrimHist {tk : ℕ} (htk : tk < 3) (P : PrimHist tk)
    (c : Cache (computeCoarsenPrim tk P.word)) : PrimHist (tk + 1) where
  htk := by omega
  word := c.val
  hword := by rw [c.eq]; exact computeCoarsenPrim_eq htk P
end Task4791Tiers
