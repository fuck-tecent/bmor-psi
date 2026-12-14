import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCD2

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
theorem projR2RawSlice_spec {tk f bi start cnt : ℕ} (htk : tk < 4) (hbi : bi < 7)
    (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hb128 : (bandMaxGap tk bi + f - 1) / f < 128)
    (hpos : 0 < cnt) (hbd : start + cnt ≤ 541)
    (hgap : ∀ k < cnt, 1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (start + k) ≤ bandMaxGap tk bi ∧ bandMaxGap tk bi ≤ bandW0 bi * 2 ^ tk) :
    let g := 14 - tk
    let res := projR2RawSlice tk f bi cnt
      (packed (16384 * bandW0 bi) cnt (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (start + k)))
      (packed (64 * 2 ^ g) cnt (fun k => sbEdge64 tk (start + k)))
    res.length = (copRes f).length ∧
    ∀ j < (copRes f).length, res.getD j 0 =
      packed (bandSBit tk f bi) (2 ^ g * cnt) (fun i =>
        let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * start + i))
        let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * start + i + 1))
        oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))) := by
  dsimp only; unfold projR2RawSlice bandSBit; dsimp only; simp only [load_eq, pat1L_eq, mkCompactMasksL_eq, mkSpreadMasksL_eq]
  set g := 14 - tk; set rBits := rBitsOf f; set W0 := bandW0 bi; set W := W0 * 2 ^ tk
  set b := (bandMaxGap tk bi + f - 1) / f
  obtain ⟨hrBits_ge, _, _⟩ := rBitsOf_spec hf hf105
  have hW0_pos : 0 < W0 := by dsimp only [W0]; interval_cases bi <;> decide
  have hW_pos : 0 < W := Nat.mul_pos hW0_pos (Nat.two_pow_pos tk)
  obtain ⟨hmg1, _, hmgW⟩ := hgap 0 hpos
  have hb_pos : 0 < b := Nat.div_pos (by omega) (by omega)
  have hfb_ge : bandMaxGap tk bi ≤ f * b := by
    dsimp only [b]
    have hdm := Nat.div_add_mod (bandMaxGap tk bi + f - 1) f
    have hlt := Nat.mod_lt (bandMaxGap tk bi + f - 1) (by omega : 0 < f); omega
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
    dsimp only [rowFn]
    rw [show 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i) = 16384 * (123 + idx) + 2 ^ tk * i by
          calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * i := by ring
            _ = 16384 * 123 + 16384 * idx + 2 ^ tk * i := by rw [hp]
            _ = _ := by ring,
        show 16384 * 123 + 2 ^ tk * (2 ^ g * idx + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (i + 1) by
          calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * (i + 1) := by ring
            _ = 16384 * 123 + 16384 * idx + 2 ^ tk * (i + 1) := by rw [hp]
            _ = _ := by ring]
  have hfitS : ∀ k < cnt, sbWord tk W (start + k) < 2 ^ (16384 * W0) := fun k hk => by
    unfold sbWord
    have hbits : W * 2 ^ g = 16384 * W0 := by
      dsimp only [W]; rw [Nat.mul_assoc, ← pow_add, show tk + g = 14 by omega]
      have : (2 : ℕ) ^ 14 = 16384 := by decide
      rw [this, Nat.mul_comm]
    conv_rhs => rw [← hbits]
    exact packed_lt W (2 ^ g) _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide)
      ((baseGapC_le htk (by omega) hi).trans ((hgap k hk).2.1.trans (hgap k hk).2.2))))
  have hfitE : ∀ k < cnt, sbEdge64 tk (start + k) < 2 ^ (64 * 2 ^ g) := fun k _ =>
    packed_lt 64 (2 ^ g) _ (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))
  by_cases hb16 : b < 16
  · rw [ite_eq_left hb16, ite_eq_left hb16]
    simp only [load_eq, loadTripleList_eq, loadPairList_eq, Nat.one_shiftLeft]
    have h4row : 2 ^ (2 + g) = 4 * 2 ^ g := by rw [pow_add]; rfl
    have htree := projBandPairTreeL_spec (16384 * W0) (64 * 2 ^ g) 4 g (copRes f).length (by positivity) (by positivity)
      (fun x e64 =>
        finishSBToRowsC 2 f rBits g (pat1 (4 * f) g) (2 ^ 2 ^ (2 + g) - 1)
          (mkOrbitSMasks 4 f (pat1 (4 * f) g) (Nat.log2 f + 1))
          (if 4 * f = 2 ^ (2 + rBits) then [] else mkSpreadMasks g (4 * f) (2 ^ (2 + rBits)))
          (preSwaps (2 + rBits + g) (swapsC 2 rBits g))
          (remToPL f (4 * f) (pat1 64 g * (2 ^ 28 - 1)) (if 4 * f < 64 then mkCompactMasks g 64 (4 * f) else [])
            (if 64 < 4 * f then mkSpreadMasks g 64 (4 * f) else []) e64)
          (projR2NS_SBL W (max W (max (f * b) (4 * f))) f b 4 (f / 4)
            (repeatBits f b (pat1 (max W (max (f * b) (4 * f))) g))
            (repeatBits f b (pat1 (max W (max (f * b) (4 * f))) g) * repeatBitsBin 5 4 (f / 4) 1)
            (pat1 (max W (max (f * b) (4 * f))) g * (2 ^ (4 * (f / 4)) - 1))
            (pat1 (max W (max (f * b) (4 * f))) g * 15)
            (pat1 (4 * f) g * (2 ^ (4 * (f / 4)) - 1))
            (pat1 (4 * f) g * ((2 ^ (4 * (f - 4 * (f / 4))) - 1) <<< (16 * (f / 4))))
            (if W = max W (max (f * b) (4 * f)) then [] else mkSpreadMasks g W (max W (max (f * b) (4 * f))))
            (if max W (max (f * b) (4 * f)) = 4 * f then [] else mkCompactMasks g (max W (max (f * b) (4 * f))) (4 * f))
            (scatter4L (f / 4)
              (pat1 (4 * f) g * (nKeep4 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove4 &&& (2 ^ (4 * f) - 1)))
              (pat1 (4 * f) g * (nKeep3 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove3 &&& (2 ^ (4 * f) - 1)))
              (pat1 (4 * f) g * (nKeep2 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove2 &&& (2 ^ (4 * f) - 1)))
              (pat1 (4 * f) g * (nKeep1 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove1 &&& (2 ^ (4 * f) - 1)))
              (pat1 (4 * f) g * (nKeep0 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove0 &&& (2 ^ (4 * f) - 1)))) x))
      (fun idx => sbWord tk W idx) (fun idx => sbEdge64 tk idx) rowFn cnt start cnt hpos le_rfl
    rw [← h4row] at htree
    obtain ⟨hTlen, hTget⟩ := htree hfitS hfitE fun k hk => by
      let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * i)
      let len : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * (i + 1)) - u i
      have hlenW : ∀ i < 2 ^ g, len i ≤ W := fun i hi =>
        (baseGapC_le htk (by omega) hi).trans ((hgap k hk).2.1.trans (hgap k hk).2.2)
      have hlenFB : ∀ i < 2 ^ g, len i ≤ f * b := fun i hi =>
        (baseGapC_le htk (by omega) hi).trans ((hgap k hk).2.1.trans hfb_ge)
      have hscat : ∀ (w : ℕ → ℕ → ℕ), (∀ i < 2 ^ g, Fits 4 (f / 4) (w i)) →
          scatter4L (f / 4)
            (pat1 (4 * f) g * (nKeep4 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove4 &&& (2 ^ (4 * f) - 1)))
            (pat1 (4 * f) g * (nKeep3 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove3 &&& (2 ^ (4 * f) - 1)))
            (pat1 (4 * f) g * (nKeep2 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove2 &&& (2 ^ (4 * f) - 1)))
            (pat1 (4 * f) g * (nKeep1 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove1 &&& (2 ^ (4 * f) - 1)))
            (pat1 (4 * f) g * (nKeep0 &&& (2 ^ (4 * f) - 1))) (pat1 (4 * f) g * (nMove0 &&& (2 ^ (4 * f) - 1)))
            (packed (4 * f) (2 ^ g) (fun i => packed 4 (f / 4) (w i))) =
            packed (4 * f) (2 ^ g) (fun i => packed 16 (f / 4) (w i)) := fun w hw => by
        rw [pat1_eq (4 * f) g (by omega)]
        simpa only [Nat.one_shiftLeft] using scatter4L_eq (W := 4 * f) (K := f / 4) (n := 2 ^ g)
          (by omega) (by omega) (by omega) w hw
      have hloc := projR2NS_SBL_eq (W := W) (W' := max W (max (f * b) (4 * f))) (f := f) (b := b) (sBit := 4) (g := g)
        hW_pos (le_max_left _ _) (Or.inl rfl) hf hodd hf105 hb_pos (by omega)
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
        u len hlenW hlenFB _ hscat
      simp only [Nat.one_shiftLeft] at hloc
      rw [show (16 * (f / 4) : ℕ) = 4 * (4 * (f / 4)) by ring]
      have hsb : sbWord tk W (start + k) = packed W (2 ^ g) (fun i => oddPayload (u i) (len i)) := rfl
      rw [hsb, hloc]
      have hrem : remToPL f (4 * f) (pat1 64 g * (2 ^ 28 - 1)) (if 4 * f < 64 then mkCompactMasks g 64 (4 * f) else [])
          (if 64 < 4 * f then mkSpreadMasks g 64 (4 * f) else []) (sbEdge64 tk (start + k)) =
          packed (4 * f) (2 ^ g) (fun i => u i % f) := by
        unfold sbEdge64; simpa only [Nat.one_shiftLeft] using remToPL_eq hf hf105 (by omega) u (fun i _ => oddEdgeC_le_500M _)
      rw [hrem]
      have hcnt16 : ∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 2 ^ (2 ^ 2) := fun i hi r _ => by
        have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
        have hdiv : (len i + f - 1) / f ≤ b := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by have := hlenFB i hi; have : b * f = f * b := Nat.mul_comm b f; omega)
        omega
      have hfin := finishSBToRowsC_getD (cBits := 2) (f := f) (rBits := rBits) (bBits := g)
        (by simp) (by omega) hrBits_ge hswap u len hcnt16
      simp only [Nat.one_shiftLeft, show (2 : ℕ) ^ 2 = 4 by decide] at hfin
      obtain ⟨hl, hg⟩ := hfin
      refine ⟨hl, fun j hj => ?_⟩
      rw [hg j hj]; exact pack_congr 4 (2 ^ g) fun i _ => (hrowFn_shift j (start + k) i).symm
    exact ⟨hTlen, hTget⟩
  · rw [ite_eq_right hb16, ite_eq_right hb16]
    simp only [load_eq, loadTripleList_eq, loadPairList_eq, Nat.one_shiftLeft]
    have h8row : 2 ^ (3 + g) = 8 * 2 ^ g := by rw [pow_add]; rfl
    have htree := projBandPairTreeL_spec (16384 * W0) (64 * 2 ^ g) 8 g (copRes f).length (by positivity) (by positivity)
      (fun x e64 =>
        finishSBToRowsC 3 f rBits g (pat1 (8 * f) g) (2 ^ 2 ^ (3 + g) - 1)
          (mkOrbitSMasks 8 f (pat1 (8 * f) g) (Nat.log2 f + 1))
          (if 8 * f = 2 ^ (3 + rBits) then [] else mkSpreadMasks g (8 * f) (2 ^ (3 + rBits)))
          (preSwaps (3 + rBits + g) (swapsC 3 rBits g))
          (remToPL f (8 * f) (pat1 64 g * (2 ^ 28 - 1)) (if 8 * f < 64 then mkCompactMasks g 64 (8 * f) else [])
            (if 64 < 8 * f then mkSpreadMasks g 64 (8 * f) else []) e64)
          (projR2NS_SBL W (max W (max (f * b) (8 * f))) f b 8 (f / 8)
            (repeatBits f b (pat1 (max W (max (f * b) (8 * f))) g))
            (repeatBits f b (pat1 (max W (max (f * b) (8 * f))) g) * repeatBitsBin 5 8 (f / 8) 1)
            (pat1 (max W (max (f * b) (8 * f))) g * (2 ^ (8 * (f / 8)) - 1))
            (pat1 (max W (max (f * b) (8 * f))) g * 255)
            (pat1 (8 * f) g * (2 ^ (8 * (f / 8)) - 1))
            (pat1 (8 * f) g * ((2 ^ (8 * (f - 8 * (f / 8))) - 1) <<< (64 * (f / 8))))
            (if W = max W (max (f * b) (8 * f)) then [] else mkSpreadMasks g W (max W (max (f * b) (8 * f))))
            (if max W (max (f * b) (8 * f)) = 8 * f then [] else mkCompactMasks g (max W (max (f * b) (8 * f))) (8 * f))
            (scatter8L (f / 8)
              (pat1 (8 * f) g * (sKeep3 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove3 &&& (2 ^ (8 * f) - 1)))
              (pat1 (8 * f) g * (sKeep2 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove2 &&& (2 ^ (8 * f) - 1)))
              (pat1 (8 * f) g * (sKeep1 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove1 &&& (2 ^ (8 * f) - 1)))
              (pat1 (8 * f) g * (sKeep0 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove0 &&& (2 ^ (8 * f) - 1)))) x))
      (fun idx => sbWord tk W idx) (fun idx => sbEdge64 tk idx) rowFn cnt start cnt hpos le_rfl
    rw [← h8row] at htree
    refine htree hfitS hfitE fun k hk => ?_
    let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * i)
    let len : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + (start + k)) + 2 ^ tk * (i + 1)) - u i
    have hlenW : ∀ i < 2 ^ g, len i ≤ W := fun i hi =>
      (baseGapC_le htk (by omega) hi).trans ((hgap k hk).2.1.trans (hgap k hk).2.2)
    have hlenFB : ∀ i < 2 ^ g, len i ≤ f * b := fun i hi =>
      (baseGapC_le htk (by omega) hi).trans ((hgap k hk).2.1.trans hfb_ge)
    have hscat : ∀ (w : ℕ → ℕ → ℕ), (∀ i < 2 ^ g, Fits 8 (f / 8) (w i)) →
        scatter8L (f / 8)
          (pat1 (8 * f) g * (sKeep3 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove3 &&& (2 ^ (8 * f) - 1)))
          (pat1 (8 * f) g * (sKeep2 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove2 &&& (2 ^ (8 * f) - 1)))
          (pat1 (8 * f) g * (sKeep1 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove1 &&& (2 ^ (8 * f) - 1)))
          (pat1 (8 * f) g * (sKeep0 &&& (2 ^ (8 * f) - 1))) (pat1 (8 * f) g * (sMove0 &&& (2 ^ (8 * f) - 1)))
          (packed (8 * f) (2 ^ g) (fun i => packed 8 (f / 8) (w i))) =
          packed (8 * f) (2 ^ g) (fun i => packed 64 (f / 8) (w i)) := fun w hw => by
      rw [scatter8L_eq, pat1_eq (8 * f) g (by omega)]
      simpa only [Nat.one_shiftLeft] using scatter8Pre_eq (W := 8 * f) (K := f / 8) (n := 2 ^ g)
        (by omega) (by omega) (by omega) w hw
    have hloc := projR2NS_SBL_eq (W := W) (W' := max W (max (f * b) (8 * f))) (f := f) (b := b) (sBit := 8) (g := g)
      hW_pos (le_max_left _ _) (Or.inr rfl) hf hodd hf105 hb_pos (by omega)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      u len hlenW hlenFB _ hscat
    simp only [Nat.one_shiftLeft] at hloc
    rw [show (64 * (f / 8) : ℕ) = 8 * (8 * (f / 8)) by ring]
    have hsb : sbWord tk W (start + k) = packed W (2 ^ g) (fun i => oddPayload (u i) (len i)) := rfl
    rw [hsb, hloc]
    have hrem : remToPL f (8 * f) (pat1 64 g * (2 ^ 28 - 1)) (if 8 * f < 64 then mkCompactMasks g 64 (8 * f) else [])
        (if 64 < 8 * f then mkSpreadMasks g 64 (8 * f) else []) (sbEdge64 tk (start + k)) =
        packed (8 * f) (2 ^ g) (fun i => u i % f) := by
      unfold sbEdge64; simpa only [Nat.one_shiftLeft] using remToPL_eq hf hf105 (by omega) u (fun i _ => oddEdgeC_le_500M _)
    rw [hrem]
    have hcnt256 : ∀ i < 2 ^ g, ∀ r < f, localCount f (u i) (len i) r < 2 ^ (2 ^ 3) := fun i hi r _ => by
      have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
      have hdiv : (len i + f - 1) / f ≤ b := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by have := hlenFB i hi; have : b * f = f * b := Nat.mul_comm b f; omega)
      omega
    have hfin := finishSBToRowsC_getD (cBits := 3) (f := f) (rBits := rBits) (bBits := g)
      (by simp) (by omega) hrBits_ge hswap u len hcnt256
    simp only [Nat.one_shiftLeft, show (2 : ℕ) ^ 3 = 8 by decide] at hfin
    obtain ⟨hl, hg⟩ := hfin
    refine ⟨hl, fun j hj => ?_⟩
    rw [hg j hj]; exact pack_congr 8 (2 ^ g) fun i _ => (hrowFn_shift j (start + k) i).symm
def BandRowsOK (tk f sBit start cnt : ℕ) (rows : List ℕ) : Prop :=
  rows.length = (copRes f).length ∧
  ∀ j < (copRes f).length, rows.getD j 0 =
    packed sBit (2 ^ (14 - tk) * cnt) (fun i =>
      let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ (14 - tk) * start + i))
      let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ (14 - tk) * start + i + 1))
      oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0)))
def bandStart : ℕ → ℕ
  | 0 => 320 | 1 => 446 | 2 => 472 | 3 => 491 | 4 => 507 | 5 => 521 | _ => 532
def bandCnt : ℕ → ℕ
  | 0 => 126 | 1 => 26 | 2 => 19 | 3 => 16 | 4 => 14 | 5 => 11 | _ => 9
def projR1RawSub (tk f off cnt bR1 eR1 : ℕ) : List ℕ :=
  let eBits := 64 * (1 <<< (14 - tk))
  projR1RawSlice tk f cnt ((bR1 >>> (16384 * off)) &&& ((1 <<< (16384 * cnt)) - 1))
    ((eR1 >>> (eBits * off)) &&& ((1 <<< (eBits * cnt)) - 1))
def projR2RawSub (tk f bi off cnt bW eW : ℕ) : List ℕ :=
  let sbBits := 16384 * bandW0 bi
  let eBits := 64 * (1 <<< (14 - tk))
  projR2RawSlice tk f bi cnt ((bW >>> (sbBits * off)) &&& ((1 <<< (sbBits * cnt)) - 1))
    ((eW >>> (eBits * off)) &&& ((1 <<< (eBits * cnt)) - 1))
theorem projR1RawSub_ok {tk f off cnt : ℕ} (B : TierBands tk) (E : TierEdges64 tk)
    (hf : 9 ≤ f) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hpos : 0 < cnt) (hbd : off + cnt ≤ 320) :
    BandRowsOK tk f 1 off cnt (projR1RawSub tk f off cnt B.bR1 E.eR1) := by
  have htk := B.htk; set g := 14 - tk
  have hfitB : Fits 16384 320 (fun k => sbWord tk (1 * 2 ^ tk) k) := fun k hk => by
    unfold sbWord
    have hb : 1 * 2 ^ tk * 2 ^ (14 - tk) = 16384 := by rw [Nat.one_mul, ← pow_add, show tk + (14 - tk) = 14 by omega]; decide
    conv_rhs => rw [← hb]
    exact packed_lt _ _ _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by simpa only [Nat.one_mul] using r1_gap_le_pow htk hk hi)))
  have hfitE : Fits (64 * 2 ^ g) 320 (fun k => sbEdge64 tk k) := fun k _ =>
    packed_lt 64 (2 ^ g) _ (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))
  unfold BandRowsOK projR1RawSub; dsimp only; rw [show (1 <<< (14 - tk)) = 2 ^ g by rw [Nat.one_shiftLeft], B.hR1, E.hR1]
  rw [packed_slice_range (by decide) hbd _ hfitB, packed_slice_range (by positivity) hbd _ hfitE]
  exact projR1RawSlice_spec htk hf hf105 hswap hpos hbd
private theorem band_gapTk_band' {tk bi k : ℕ} (htk : tk < 4) (hbi : bi < 7) (hk : k < bandCnt bi) :
    1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (bandStart bi + k) ≤ bandMaxGap tk bi ∧ bandMaxGap tk bi ≤ bandW0 bi * 2 ^ tk := by
  interval_cases bi
  · exact band_gapTk_le htk (bi := 0) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 1) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 2) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 3) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 4) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 5) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 6) (k := k) (by decide) (by simpa [bandCnt] using hk)
theorem projR2RawSub_ok {tk f bi off cnt : ℕ} (htk : tk < 4) (hbi : bi < 7)
    (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hswap : (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (hb128 : (bandMaxGap tk bi + f - 1) / f < 128)
    (hpos : 0 < cnt) (hbd : off + cnt ≤ bandCnt bi)
    {bW eW : ℕ}
    (hbW : bW = packed (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + k)))
    (heW : eW = packed (64 * 2 ^ (14 - tk)) (bandCnt bi) (fun k => sbEdge64 tk (bandStart bi + k))) :
    BandRowsOK tk f (bandSBit tk f bi) (bandStart bi + off) cnt (projR2RawSub tk f bi off cnt bW eW) := by
  set g := 14 - tk
  have hW0_pos : 0 < bandW0 bi := by interval_cases bi <;> decide
  have h541 : bandStart bi + bandCnt bi ≤ 541 := by interval_cases bi <;> decide
  have hfitB : Fits (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + k)) := fun k hk => by
    unfold sbWord
    have hb : bandW0 bi * 2 ^ tk * 2 ^ (14 - tk) = 16384 * bandW0 bi := by
      rw [Nat.mul_assoc, ← pow_add, show tk + (14 - tk) = 14 by omega, show (2 : ℕ) ^ 14 = 16384 by decide, Nat.mul_comm]
    conv_rhs => rw [← hb]
    have h2 := band_gapTk_band' htk hbi hk
    exact packed_lt _ _ _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) ((baseGapC_le htk (by omega) hi).trans (h2.2.1.trans h2.2.2))))
  have hfitE : Fits (64 * 2 ^ g) (bandCnt bi) (fun k => sbEdge64 tk (bandStart bi + k)) := fun k _ =>
    packed_lt 64 (2 ^ g) _ (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))
  unfold BandRowsOK projR2RawSub; dsimp only; rw [show (1 <<< (14 - tk)) = 2 ^ g by rw [Nat.one_shiftLeft], hbW, heW]
  rw [packed_slice_range (by omega) hbd _ hfitB, packed_slice_range (by positivity) hbd _ hfitE]
  have h1 : packed (16384 * bandW0 bi) cnt (fun i => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + (off + i))) =
      packed (16384 * bandW0 bi) cnt (fun i => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + off + i)) :=
    pack_congr _ _ fun _ _ => by congr 1; omega
  have h2 : packed (64 * 2 ^ g) cnt (fun i => sbEdge64 tk (bandStart bi + (off + i))) =
      packed (64 * 2 ^ g) cnt (fun i => sbEdge64 tk (bandStart bi + off + i)) :=
    pack_congr _ _ fun _ _ => by congr 1; omega
  rw [h1, h2]
  exact projR2RawSlice_spec htk hbi hf hodd hf105 hswap hb128 hpos (by omega) (fun k hk => by
    have := band_gapTk_band' htk hbi (show off + k < bandCnt bi by omega)
    rwa [show bandStart bi + (off + k) = bandStart bi + off + k by omega] at this)
theorem catRowsL_ok {tk f sBit s1 s2 n1 n2 N : ℕ} {rL rR : List ℕ}
    (hs : s1 + n1 = s2) (hN : n1 + n2 = N)
    (hL : BandRowsOK tk f sBit s1 n1 rL) (hR : BandRowsOK tk f sBit s2 n2 rR) :
    BandRowsOK tk f sBit s1 N (catRowsL (sBit * (1 <<< (14 - tk)) * n1) rL rR) := by
  subst hs; subst hN; set g := 14 - tk
  refine ⟨by rw [catRowsL_eq, concatRowLists_length _ _ _ (hL.1.trans hR.1.symm), hL.1], fun j hj => ?_⟩
  rw [catRowsL_eq, concatRowLists_getD _ _ _ j (hL.1.trans hR.1.symm) (hL.1.symm ▸ hj), hL.2 j hj, hR.2 j hj, Nat.one_shiftLeft]
  have hR' : packed sBit (2 ^ g * n2) (fun i =>
        let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * (s1 + n1) + i))
        let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * (s1 + n1) + i + 1))
        oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))) =
      packed sBit (2 ^ g * n2) (fun i =>
        let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * s1 + (2 ^ g * n1 + i)))
        let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * s1 + (2 ^ g * n1 + i) + 1))
        oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j 0))) :=
    pack_congr sBit _ fun i _ => by dsimp only; rw [show 2 ^ g * (s1 + n1) + i = 2 ^ g * s1 + (2 ^ g * n1 + i) by ring]
  rw [hR', show sBit * 2 ^ g * n1 = sBit * (2 ^ g * n1) by ring]
  exact packed_concat_f sBit (2 ^ g * n1) (2 ^ g * n2) (2 ^ g * (n1 + n2)) (by ring) _
theorem expandR1_ok {tk f : ℕ} {rows : List ℕ} (htk : tk < 4) (hf : 9 ≤ f)
    (h : BandRowsOK tk f 1 0 320 rows) :
    BandRowsOK tk f 8 0 320 (expandRowsL 1 (320 * (1 <<< (14 - tk))) rows) := by
  set g := 14 - tk; rw [Nat.one_shiftLeft, Nat.mul_comm 320 (2 ^ g)]
  refine expandRowsL_spec (by decide) (by decide) rows _ h.1 h.2 (fun j _ i hi => ?_)
  set q := i / 2 ^ g; set off := i % 2 ^ g
  have hq : q < 320 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr (by rw [Nat.mul_comm]; exact hi)
  have hoff : off < 2 ^ g := Nat.mod_lt i (Nat.two_pow_pos g)
  have hp : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
  have hi_eq : 2 ^ g * 0 + i = 2 ^ g * q + off := by rw [Nat.mul_zero, Nat.zero_add]; exact (Nat.div_add_mod i (2 ^ g)).symm
  have he1 : 16384 * 123 + 2 ^ tk * (2 ^ g * 0 + i) = 16384 * (123 + q) + 2 ^ tk * off := by
    rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * q + 2 ^ tk * off := by ring
      _ = 16384 * 123 + 16384 * q + 2 ^ tk * off := by rw [hp]
      _ = _ := by ring
  have he2 : 16384 * 123 + 2 ^ tk * (2 ^ g * 0 + i + 1) = 16384 * (123 + q) + 2 ^ tk * (off + 1) := by
    rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * q + 2 ^ tk * (off + 1) := by ring
      _ = 16384 * 123 + 16384 * q + 2 ^ tk * (off + 1) := by rw [hp]
      _ = _ := by ring
  dsimp only; rw [he1, he2, ← localCount_rot_eq (by omega) (oddIdx_lt (by omega) _)]
  have hle := localCount_le (f := f) (u := oddEdgeC (16384 * (123 + q) + 2 ^ tk * off))
    (len := oddEdgeC (16384 * (123 + q) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + q) + 2 ^ tk * off))
    (r := (oddIdx f ((copRes f).getD j 0) + f - oddEdgeC (16384 * (123 + q) + 2 ^ tk * off) % f) % f) (by omega)
  set d := oddEdgeC (16384 * (123 + q) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + q) + 2 ^ tk * off)
  have hgap : d ≤ 8 := (r1_gap_le_pow htk hq hoff).trans (Nat.pow_le_pow_right (by decide) (by omega : tk ≤ 3))
  have hdiv : (d + f - 1) / f ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
  omega
theorem expandR2_ok {tk f bi : ℕ} {rows : List ℕ} (htk : tk < 4) (hbi : bi < 7) (hf : 9 ≤ f)
    (h : BandRowsOK tk f (bandSBit tk f bi) (bandStart bi) (bandCnt bi) rows) :
    BandRowsOK tk f 8 (bandStart bi) (bandCnt bi) (expandRowsL (bandSBit tk f bi) (bandCnt bi * (1 <<< (14 - tk))) rows) := by
  set g := 14 - tk; rw [Nat.one_shiftLeft]
  by_cases hb16 : (bandMaxGap tk bi + f - 1) / f < 16
  · have hsb : bandSBit tk f bi = 4 := by unfold bandSBit; rw [ite_eq_left hb16]
    rw [hsb] at h ⊢; rw [Nat.mul_comm (bandCnt bi) (2 ^ g)]
    refine expandRowsL_spec (by decide) (by decide) rows _ h.1 h.2 (fun j _ i hi => ?_)
    set q := i / 2 ^ g; set off := i % 2 ^ g
    have hq : q < bandCnt bi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr (by rw [Nat.mul_comm]; exact hi)
    have hoff : off < 2 ^ g := Nat.mod_lt i (Nat.two_pow_pos g)
    have hp : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
    have h541 : bandStart bi + bandCnt bi ≤ 541 := by interval_cases bi <;> decide
    have hi_eq : 2 ^ g * bandStart bi + i = 2 ^ g * (bandStart bi + q) + off := by
      have hdm := Nat.div_add_mod i (2 ^ g); rw [Nat.mul_add, Nat.add_assoc]; congr 1; exact hdm.symm
    have he1 : 16384 * 123 + 2 ^ tk * (2 ^ g * bandStart bi + i) = 16384 * (123 + (bandStart bi + q)) + 2 ^ tk * off := by
      rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * (bandStart bi + q) + 2 ^ tk * off := by ring
        _ = 16384 * 123 + 16384 * (bandStart bi + q) + 2 ^ tk * off := by rw [hp]
        _ = _ := by ring
    have he2 : 16384 * 123 + 2 ^ tk * (2 ^ g * bandStart bi + i + 1) = 16384 * (123 + (bandStart bi + q)) + 2 ^ tk * (off + 1) := by
      rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * (bandStart bi + q) + 2 ^ tk * (off + 1) := by ring
        _ = 16384 * 123 + 16384 * (bandStart bi + q) + 2 ^ tk * (off + 1) := by rw [hp]
        _ = _ := by ring
    dsimp only; rw [he1, he2, ← localCount_rot_eq (by omega) (oddIdx_lt (by omega) _)]
    have hle := localCount_le (f := f) (u := oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * off))
      (len := oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * off))
      (r := (oddIdx f ((copRes f).getD j 0) + f - oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * off) % f) % f) (by omega)
    set d := oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + (bandStart bi + q)) + 2 ^ tk * off)
    have hgap_i : d ≤ bandMaxGap tk bi := (baseGapC_le htk (by omega) hoff).trans (band_gapTk_band' htk hbi hq).2.1
    have hdiv : (d + f - 1) / f ≤ (bandMaxGap tk bi + f - 1) / f := Nat.div_le_div_right (by omega)
    omega
  · have hsb : bandSBit tk f bi = 8 := by unfold bandSBit; rw [ite_eq_right hb16]
    rw [hsb] at h ⊢; unfold expandRowsL; simp only [ite_true]; exact h
def mkRootHistFromRows {tk f : ℕ} (htk : tk < 4)
    (hf : 9 ≤ f) (hodd : f % 2 = 1)
    (hb128 : ∀ bi < 7, (bandMaxGap tk bi + f - 1) / f < 128)
    {rows : List ℕ} (hrows : BandRowsOK tk f 8 0 541 rows)
    (c : Cache (trimAndPackRowsL tk rows)) : CondHist tk f 8 where
  htk := htk
  hf := by omega
  hbw := by decide
  word := c.val
  hfit := fun j hj i hi => by
    have hmem : (copRes f).getD j 0 ∈ copRes f := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact count_root_lt_256 htk hf hodd (copRes_mem.mp hmem).1 hi hb128
  hrow := fun j hj => by
    rw [c.eq]; set g := 14 - tk
    have hrow_fit : ∀ j' < (copRes f).length, Fits 8 (2 ^ g * 541) (fun i =>
        let u := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * 0 + i))
        let v := oddEdgeC (16384 * 123 + 2 ^ tk * (2 ^ g * 0 + i + 1))
        oddCellCount f u (v - u) (oddIdx f ((copRes f).getD j' 0))) := fun j' _ i hi => by
      dsimp only; rw [Nat.mul_zero, Nat.zero_add]
      set idx := i / 2 ^ g; set off := i % 2 ^ g
      have hidx : idx < 541 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr (by rw [Nat.mul_comm]; exact hi)
      have hoff : off < 2 ^ g := Nat.mod_lt i (Nat.two_pow_pos g)
      have hp : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
      have hi_eq : i = 2 ^ g * idx + off := (Nat.div_add_mod i (2 ^ g)).symm
      have he1 : 16384 * 123 + 2 ^ tk * i = 16384 * (123 + idx) + 2 ^ tk * off := by
        rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * off := by ring
          _ = 16384 * 123 + 16384 * idx + 2 ^ tk * off := by rw [hp]
          _ = _ := by ring
      have he2 : 16384 * 123 + 2 ^ tk * (i + 1) = 16384 * (123 + idx) + 2 ^ tk * (off + 1) := by
        rw [hi_eq]; calc _ = 16384 * 123 + (2 ^ tk * 2 ^ g) * idx + 2 ^ tk * (off + 1) := by ring
          _ = 16384 * 123 + 16384 * idx + 2 ^ tk * (off + 1) := by rw [hp]
          _ = _ := by ring
      rw [he1, he2, ← localCount_rot_eq (by omega) (oddIdx_lt (by omega) _)]
      have hle := localCount_le (f := f) (u := oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off))
        (len := oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off))
        (r := (oddIdx f ((copRes f).getD j' 0) + f - oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off) % f) % f) (by omega)
      have hgap_i := baseGapC_le htk hidx hoff
      set d := oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (off + 1)) - oddEdgeC (16384 * (123 + idx) + 2 ^ tk * off)
      by_cases hr1 : idx < 320
      · have h8 : d ≤ 8 := (r1_gap_le_pow htk hr1 hoff).trans (Nat.pow_le_pow_right (by decide) (by omega : tk ≤ 3))
        have hdiv : (d + f - 1) / f ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
        omega
      · obtain ⟨bi, hbi, hsb_le⟩ := sbMaxGap_le_bandMaxGap htk (by omega) hidx
        have hdiv : (d + f - 1) / f ≤ (bandMaxGap tk bi + f - 1) / f := Nat.div_le_div_right (by omega)
        have hb' := hb128 bi hbi; omega
    obtain ⟨hskip1, _⟩ := tierSkip_spec htk
    dsimp only; rw [trimAndPackRowsL_extract htk rows _ hrows.1 hrows.2 hrow_fit hj]
    refine pack_congr 8 (tierN1 tk) fun i hi => ?_
    rw [Nat.mul_zero, Nat.zero_add]
    have h16k : 16384 = 2 ^ tk * 2 ^ g := by rw [← pow_add, show tk + g = 14 by omega]; decide
    have he1 : 16384 * 123 + 2 ^ tk * (tierSkip tk + i) = 2 ^ tk * (tierO tk + i) := by
      calc _ = (2 ^ tk * 2 ^ g) * 123 + 2 ^ tk * (tierSkip tk + i) := by rw [h16k]
        _ = 2 ^ tk * (123 * 2 ^ g + tierSkip tk + i) := by ring
        _ = _ := by rw [hskip1]
    have he2 : 16384 * 123 + 2 ^ tk * (tierSkip tk + i + 1) = 2 ^ tk * (tierO tk + i + 1) := by
      calc _ = (2 ^ tk * 2 ^ g) * 123 + 2 ^ tk * (tierSkip tk + i + 1) := by rw [h16k]
        _ = 2 ^ tk * (123 * 2 ^ g + tierSkip tk + i + 1) := by ring
        _ = _ := by rw [hskip1]
    dsimp only; rw [he1, he2]
    have hc_mem : (copRes f).getD j 0 ∈ copRes f := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact oddCellCount_eq_count htk (by omega) hodd (copRes_mem.mp hc_mem).1 (by omega) (by omega)
noncomputable def computeBand0R1L (start cnt : ℕ) : ℕ :=
  load (pat1L 96 14) fun op96 => load (op96 <<< 7) fun hi7 =>
  loadPairList (mkSpreadMasksL 14 32 96) fun sm32 => loadTripleList (mkCompactMasksL 14 96 1) fun cm96 =>
    buildR1TreeL op96 hi7 sm32 cm96 cnt start cnt
theorem computeBand0R1L_eq {start cnt : ℕ} (hbd : start + cnt ≤ 320) :
    computeBand0R1L start cnt = packed 16384 cnt (fun k => sbWord 0 (1 * 2 ^ 0) (start + k)) := by
  unfold computeBand0R1L; simp only [load_eq, loadPairList_eq, loadTripleList_eq, pat1L_eq, mkSpreadMasksL_eq, mkCompactMasksL_eq, buildR1TreeL_eq]
  simpa using buildR1Tree_eq cnt start cnt le_rfl hbd
noncomputable def computeBand0R2L (start cnt W0 : ℕ) : ℕ :=
  load (pat1L 96 14) fun op96 => load (pat1L W0 14) fun opW0 =>
  loadPairList (mkSpreadMasksL 14 32 96) fun sm32 => loadPairList (mkSpreadMasksL 14 96 W0) fun sm96 =>
    buildR2TreeL W0 op96 opW0 sm32 sm96 cnt start cnt
theorem computeBand0R2L_eq {start cnt W0 : ℕ} (hW : 96 ≤ W0) (hWcap : W0 ≤ 2000)
    (hbd : start + cnt ≤ 541) (hgap : ∀ k < cnt, sbMaxGap 0 (start + k) + 43 ≤ W0) :
    computeBand0R2L start cnt W0 = packed (16384 * W0) cnt (fun k => sbWord 0 (W0 * 2 ^ 0) (start + k)) := by
  unfold computeBand0R2L; simp only [load_eq, loadPairList_eq, pat1L_eq, mkSpreadMasksL_eq, buildR2TreeL_eq]
  simpa using buildR2Tree_eq W0 hW hWcap cnt start cnt le_rfl hbd hgap
noncomputable def computeCoarsenBandL (tk start cnt W0 bandPrev : ℕ) : ℕ :=
  let g := 14 - tk; let Wprev := W0 * (1 <<< (tk - 1))
  load (pat1L (2 * Wprev) g) fun op2W => load (op2W * ((1 <<< Wprev) - 1)) fun mLo =>
  load (pat1L 64 g * ((1 <<< 32) - 1)) fun m32 =>
  load (pat1L 64 13 * ((1 <<< 32) - 1)) fun m13 =>
  load (pat1L 64 12 * ((1 <<< 32) - 1)) fun m12 =>
  load (pat1L 64 11 * ((1 <<< 32) - 1)) fun m11 =>
  loadTripleList (if 2 * Wprev < 64 then mkCompactMasksL g 64 (2 * Wprev) else []) fun cm64 =>
  loadTripleList (if 1 < tk then mkCompactMasksL 13 64 32 else []) fun cm13 =>
  loadTripleList (if 2 < tk then mkCompactMasksL 12 64 32 else []) fun cm12 =>
  loadTripleList (if 3 < tk then mkCompactMasksL 11 64 32 else []) fun cm11 =>
  loadPairList (if 64 < 2 * Wprev then mkSpreadMasksL g 64 (2 * Wprev) else []) fun sm64 =>
    coarsenBandTreeL tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 cnt start cnt bandPrev
theorem computeCoarsenBandL_eq (tk start cnt W0 bandPrev : ℕ) :
    computeCoarsenBandL tk start cnt W0 bandPrev = computeCoarsenBand tk start cnt W0 bandPrev := by
  unfold computeCoarsenBandL computeCoarsenBand
  simp only [load_eq, loadTripleList_eq, loadPairList_eq, pat1L_eq, mkCompactMasksL_eq, mkSpreadMasksL_eq, force_eq, forceTripleList_eq, forcePairList_eq, coarsenBandTreeL_eq]
def sumMatchingRowsL (d r : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | c :: cs, w :: ws, acc => load acc fun acc => sumMatchingRowsL d r cs ws (if c % d = r then acc + w else acc)
private theorem sumMatchingRowsL_eq (d r : ℕ) : ∀ cs ws acc, sumMatchingRowsL d r cs ws acc = sumMatchingRows d r cs ws acc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, w :: ws, acc => by unfold sumMatchingRowsL sumMatchingRows; rw [load_eq, force_eq, sumMatchingRowsL_eq]
def computeDivHistFast (tk f d bw wordF : ℕ) : ℕ :=
  let n1 := tierN1 tk; let rowWF := bw * n1
  let csF := copRes f; let csD := copRes d
  load ((1 <<< rowWF) - 1) fun maskF =>
  if bw = 16 then
    loadList ((List.range csF.length).map fun j => (wordF >>> (rowWF * j)) &&& maskF) fun rows16 =>
    loadList (csD.map fun r => sumMatchingRowsL d r csF rows16 0) fun outRows =>
      packRowWordsTreeL (16 * n1) outRows.length outRows
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => rwF &&& mEv) fun evs =>
    loadList ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => (rwF >>> bw) &&& mEv) fun ods =>
    loadList (csD.map fun r =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask) fun outRows =>
      packRowWordsTreeL (16 * n1) outRows.length outRows
theorem computeDivHistFast_row_eq {tk f d bw : ℕ} (H : CondHist tk f bw)
    (hbw8 : 8 ≤ bw) (hbw16 : bw ≤ 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43) :
    ∀ j < (copRes d).length,
      let rowW := 16 * tierN1 tk
      ((computeDivHistFast tk f d bw H.word >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) =
        packed 16 (tierN1 tk) (fun i =>
          Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 ((copRes d).getD j 0) (tierO tk + i)) := by
  have htk := H.htk
  set n1 := tierN1 tk; set rowW := 16 * n1
  have hn1_pos : 0 < n1 := by dsimp only [n1]; interval_cases tk <;> decide
  have hsum_eq : ∀ (W N : ℕ) (g : ℕ → ℕ → ℕ) (r : ℕ) (cs ws : List ℕ) (acc : ℕ),
      ws.length = cs.length → (∀ k < cs.length, ws.getD k 0 = packed W N (g (cs.getD k 0))) →
      sumMatchingRowsL d r cs ws acc =
        acc + packed W N (fun i => (cs.map fun c => if c % d = r then g c i else 0).sum) := by
    intro W N g r cs; induction cs with
    | nil =>
      intro ws acc hlen _
      cases ws with
      | nil => simp [sumMatchingRowsL, packed, word]
      | cons _ _ => simp at hlen
    | cons c rest ih =>
      intro ws acc hlen hws
      cases ws with
      | nil => simp at hlen
      | cons w restW =>
        have hlen' : restW.length = rest.length := by simpa using hlen
        have hw0 : w = packed W N (g c) := by simpa using hws 0 (by simp)
        have hws' : ∀ k < rest.length, restW.getD k 0 = packed W N (g (rest.getD k 0)) := fun k hk => by
          have hk' : k + 1 < (c :: rest).length := by simp; omega
          simpa using hws (k + 1) hk'
        unfold sumMatchingRowsL; simp only [List.map_cons, List.sum_cons]
        by_cases hmod : c % d = r
        · simp only [hmod, ite_true, load_eq]
          rw [ih restW (acc + w) hlen' hws', hw0, Nat.add_assoc, pack_add]
        · simp only [hmod, ite_false, load_eq]
          rw [ih restW acc hlen' hws']; congr 1
          exact pack_congr W N fun i _ => by simp
  have hcnt_sum : ∀ r ∈ copRes d, ∀ i < n1,
      ((copRes f).map fun c => if c % d = r then count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) else 0).sum =
        count d Bval (logBin (tierR tk)) 1 r (tierO tk + i) := fun r hr i _ => by
    have hnd : (copRes f).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.sum_toFinset _ hnd]
    have hfilt : (copRes f).toFinset = (range f).filter (fun c => c.Coprime f) := by ext c; simp [copRes]
    rw [hfilt]
    have hrm := copRes_mem.mp hr
    have hZ := prim_weighted_count_eq (B := Bval) H.hf hd hdf hfw (logBin (tierR tk)) 1 (tierO tk + i)
      (fun c => if c % d = r then (1 : ℤ) else 0) (fun c1 c2 h => by simp [h])
    have hL : (∑ c ∈ (range f).filter (fun c => c.Coprime f),
        (if c % d = r then (1 : ℤ) else 0) * (count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) : ℤ)) =
        ((∑ c ∈ (range f).filter (fun c => c.Coprime f),
          if c % d = r then count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) else 0 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    have hR : (∑ c ∈ (range d).filter (fun c => c.Coprime d),
        (if c % d = r then (1 : ℤ) else 0) * (count d Bval (logBin (tierR tk)) 1 c (tierO tk + i) : ℤ)) =
        (count d Bval (logBin (tierR tk)) 1 r (tierO tk + i) : ℤ) := by
      rw [Finset.sum_eq_single r]
      · simp [Nat.mod_eq_of_lt hrm.1]
      · intro c hc hne; have hclt := (Finset.mem_filter.mp hc).1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hclt), ite_eq_right hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm.1, hrm.2⟩) hnot
    rw [hL, hR] at hZ; exact_mod_cast hZ
  intro j hj
  unfold computeDivHistFast; dsimp only; rw [load_eq]
  by_cases h16 : bw = 16
  · rw [ite_eq_left h16]; subst h16; simp only [loadList_eq]
    rw [packRowWordsTreeL_eq rowW _ _ le_rfl]
    let outFn16 (r : ℕ) : ℕ :=
      sumMatchingRowsL d r (copRes f) ((List.range (copRes f).length).map fun j => (H.word >>> (16 * n1 * j)) &&& ((1 <<< (16 * n1)) - 1)) 0
    have hrow : ∀ r ∈ copRes d, outFn16 r = packed 16 n1 (fun i => count d Bval (logBin (tierR tk)) 1 r (tierO tk + i)) := fun r hr => by
      dsimp only [outFn16]
      rw [hsum_eq 16 n1 (fun c i => count f Bval (logBin (tierR tk)) 1 c (tierO tk + i)) r (copRes f) _ 0 (by simp)
        (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]; exact H.hrow k hk),
        Nat.zero_add]
      exact pack_congr 16 n1 fun i hi => hcnt_sum r hr i hi
    change (((packed rowW ((copRes d).map outFn16).length (fun k => ((copRes d).map outFn16).getD k 0)) >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) = _
    have hfit : Fits rowW ((copRes d).map outFn16).length (fun k => ((copRes d).map outFn16).getD k 0) := fun k hk => by
      dsimp only
      have hk' : k < (copRes d).length := by simpa using hk
      rw [List.getD_eq_getElem _ _ hk, List.getElem_map, hrow _ (List.getElem_mem hk')]
      exact packed_lt 16 n1 _ (fun i hi => count_one_lt_2p16 htk hi)
    rw [packed_extract_lane_f _ hfit (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← List.getD_eq_getElem (copRes d) 0 hj]
    exact hrow _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  · rw [ite_eq_right h16]
    simp only [load_eq, loadPairList_eq, loadList_eq, mkSpreadMasksL_eq]
    rw [packRowWordsTreeL_eq rowW _ _ le_rfl]
    set nHalf := (n1 + 1) / 2; set w2 := 2 * bw; set ncH := (nHalf + 131071) / 131072
    have hn1_le2 : n1 ≤ 2 * nHalf := by dsimp only [nHalf]; omega
    have hncH : nHalf ≤ 2 ^ 17 * ncH := by
      have hdm := Nat.div_add_mod (nHalf + 131071) 131072
      have hlt := Nat.mod_lt (nHalf + 131071) (by decide : 0 < 131072)
      have : (2 : ℕ) ^ 17 = 131072 := by decide
      dsimp only [ncH]; omega
    have hmEv : repeatBits w2 nHalf ((1 <<< bw) - 1) = mask w2 nHalf bw := repeatBits_mask (by omega)
    let cntP (c i : ℕ) : ℕ := if i < n1 then count f Bval (logBin (tierR tk)) 1 c (tierO tk + i) else 0
    have hev_row : ∀ k < (copRes f).length,
        ((H.word >>> (bw * n1 * k)) &&& ((1 <<< (bw * n1)) - 1)) &&& repeatBits w2 nHalf ((1 <<< bw) - 1) =
          packed w2 nHalf (fun i => cntP ((copRes f).getD k 0) (2 * i)) := fun k hk => by
      rw [H.hrow k hk, hmEv, packed_pad_zero bw n1 (2 * nHalf) hn1_le2]
      have hfit : Fits bw (2 * nHalf) (cntP ((copRes f).getD k 0)) := fun i _ => by
        dsimp only [cntP]; split_ifs with hi
        · exact H.hfit k hk i hi
        · exact Nat.two_pow_pos bw
      simpa [evens, Cyclo43.Words.slice, w2] using evens_eq (by omega) (cntP ((copRes f).getD k 0)) hfit
    have hod_row : ∀ k < (copRes f).length,
        (((H.word >>> (bw * n1 * k)) &&& ((1 <<< (bw * n1)) - 1)) >>> bw) &&& repeatBits w2 nHalf ((1 <<< bw) - 1) =
          packed w2 nHalf (fun i => cntP ((copRes f).getD k 0) (2 * i + 1)) := fun k hk => by
      rw [H.hrow k hk, hmEv, packed_pad_zero bw n1 (2 * nHalf) hn1_le2]
      have hfit : Fits bw (2 * nHalf) (cntP ((copRes f).getD k 0)) := fun i _ => by
        dsimp only [cntP]; split_ifs with hi
        · exact H.hfit k hk i hi
        · exact Nat.two_pow_pos bw
      simpa [odds, Cyclo43.Words.slice, w2] using odds_eq (by omega) (cntP ((copRes f).getD k 0)) hfit
    let outFn (r : ℕ) : ℕ :=
      (spreadTreeL 17 w2 32 (mkSpreadMasks 17 w2 32) ncH ncH
        (sumMatchingRowsL d r (copRes f) ((List.range (copRes f).length).map fun k => ((H.word >>> (bw * n1 * k)) &&& ((1 <<< (bw * n1)) - 1)) &&& repeatBits w2 nHalf ((1 <<< bw) - 1)) 0) +
       (spreadTreeL 17 w2 32 (mkSpreadMasks 17 w2 32) ncH ncH
        (sumMatchingRowsL d r (copRes f) ((List.range (copRes f).length).map fun k => (((H.word >>> (bw * n1 * k)) &&& ((1 <<< (bw * n1)) - 1)) >>> bw) &&& repeatBits w2 nHalf ((1 <<< bw) - 1)) 0) <<< 16)) &&&
        ((1 <<< (16 * n1)) - 1)
    have hrow : ∀ r ∈ copRes d,
        outFn r = packed 16 n1 (fun i => count d Bval (logBin (tierR tk)) 1 r (tierO tk + i)) := fun r hr => by
      dsimp only [outFn]
      rw [hsum_eq w2 nHalf (fun c i => cntP c (2 * i)) r (copRes f) _ 0 (by simp)
          (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]; exact hev_row k hk),
        hsum_eq w2 nHalf (fun c i => cntP c (2 * i + 1)) r (copRes f) _ 0 (by simp)
          (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]; exact hod_row k hk),
        Nat.zero_add, Nat.zero_add]
      have hcntP_eq : ∀ i, ((copRes f).map fun c => if c % d = r then cntP c i else 0).sum =
          if i < n1 then count d Bval (logBin (tierR tk)) 1 r (tierO tk + i) else 0 := fun i => by
        by_cases hi : i < n1
        · rw [ite_eq_left hi, ← hcnt_sum r hr i hi]; congr 1; apply List.map_congr_left
          intro c _; split_ifs with hmod
          · dsimp only [cntP]; rw [ite_eq_left hi]
          · rfl
        · rw [ite_eq_right hi]; apply List.sum_eq_zero; intro x hx
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; split_ifs with hmod
          · dsimp only [cntP]; rw [ite_eq_right hi]
          · rfl
      have hfitE : Fits w2 nHalf (fun k => ((copRes f).map fun c => if c % d = r then cntP c (2 * k) else 0).sum) := fun k _ => by
        dsimp only; rw [hcntP_eq]; split_ifs with hi
        · exact (count_one_lt_2p16 htk hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        · exact Nat.two_pow_pos w2
      have hfitO : Fits w2 nHalf (fun k => ((copRes f).map fun c => if c % d = r then cntP c (2 * k + 1) else 0).sum) := fun k _ => by
        dsimp only; rw [hcntP_eq]; split_ifs with hi
        · exact (count_one_lt_2p16 htk hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        · exact Nat.two_pow_pos w2
      rw [spreadTreeL_eq 17 (by omega) (by omega) ncH ncH nHalf _ le_rfl hncH hfitE,
          spreadTreeL_eq 17 (by omega) (by omega) ncH ncH nHalf _ le_rfl hncH hfitO,
          show (32 : ℕ) = 2 * 16 by decide, packed_interleave]
      have hcomb : ∀ i < 2 * nHalf,
          (if i % 2 = 0 then ((copRes f).map fun c => if c % d = r then cntP c (2 * (i / 2)) else 0).sum
           else ((copRes f).map fun c => if c % d = r then cntP c (2 * (i / 2) + 1) else 0).sum) =
          if i < n1 then count d Bval (logBin (tierR tk)) 1 r (tierO tk + i) else 0 := fun i _ => by
        by_cases h : i % 2 = 0
        · rw [ite_eq_left h, show 2 * (i / 2) = i by omega, hcntP_eq]
        · rw [ite_eq_right h, show 2 * (i / 2) + 1 = i by omega, hcntP_eq]
      have hfit16 : Fits 16 (2 * nHalf) (fun i => if i < n1 then count d Bval (logBin (tierR tk)) 1 r (tierO tk + i) else 0) := fun i _ => by
        dsimp only; split_ifs with hi
        · exact count_one_lt_2p16 htk hi
        · decide
      rw [pack_congr 16 (2 * nHalf) hcomb, packed_and_pref_l (by decide) hn1_le2 _ hfit16]
      exact pack_congr 16 n1 fun i hi => by rw [ite_eq_left hi]
    change (((packed rowW ((copRes d).map outFn).length (fun k => ((copRes d).map outFn).getD k 0)) >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) = _
    have hfit : Fits rowW ((copRes d).map outFn).length (fun k => ((copRes d).map outFn).getD k 0) := fun k hk => by
      dsimp only
      have hk' : k < (copRes d).length := by simpa using hk
      rw [List.getD_eq_getElem _ _ hk, List.getElem_map, hrow _ (List.getElem_mem hk')]
      exact packed_lt 16 n1 _ (fun i hi => count_one_lt_2p16 htk hi)
    rw [packed_extract_lane_f _ hfit (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← List.getD_eq_getElem (copRes d) 0 hj]
    exact hrow _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
def divHistFast {tk f d bw : ℕ} (H : CondHist tk f bw)
    (hbw16 : bw ≤ 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43)
    (c : Cache (computeDivHistFast tk f d bw H.word))
    (hbw8 : 8 ≤ bw := by decide) : CondHist tk d 16 where
  htk := H.htk
  hf := hd
  hbw := by decide
  word := c.val
  hfit := fun _ _ i hi => count_one_lt_2p16 H.htk hi
  hrow := fun j hj => by rw [c.eq]; exact computeDivHistFast_row_eq H hbw8 hbw16 hd hdf hfw j hj
def sumListWordsL : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: ws, acc => load acc fun acc => sumListWordsL ws (acc + w)
private theorem sumListWordsL_eq : ∀ ws acc, sumListWordsL ws acc = sumListWords ws acc
  | [], _ => rfl
  | w :: ws, acc => by unfold sumListWordsL sumListWords; rw [load_eq, force_eq, sumListWordsL_eq]
def computePrimHist0Fast (word9 : ℕ) : ℕ :=
  let n1 := tierN1 0; let rowW := 8 * n1; let nc := (n1 + 131071) / 131072
  load ((1 <<< rowW) - 1) fun mask9 =>
  loadPairList (mkSpreadMasksL 17 8 25) fun sm =>
  loadList ((List.range 6).map fun j =>
    load ((word9 >>> (rowW * j)) &&& mask9) fun rw9 =>
      spreadTreeL 17 8 25 sm nc nc rw9) fun rows25 =>
    sumListWordsL rows25 0
def primRow0Fast (j word9 : ℕ) : ℕ :=
  let n1 := tierN1 0; let rowW := 8 * n1; let nc := (n1 + 131071) / 131072
  load ((word9 >>> (rowW * j)) &&& ((1 <<< rowW) - 1)) fun rw9 =>
  loadPairList (mkSpreadMasksL 17 8 25) fun sm =>
    spreadTreeL 17 8 25 sm nc nc rw9
theorem computePrimHist0Fast_split (w : ℕ) :
    computePrimHist0Fast w = sumListWordsL [primRow0Fast 0 w, primRow0Fast 1 w, primRow0Fast 2 w, primRow0Fast 3 w, primRow0Fast 4 w, primRow0Fast 5 w] 0 := by
  unfold computePrimHist0Fast primRow0Fast
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.map_cons, List.map_nil, load_eq, loadPairList_eq, loadList_eq]
theorem computePrimHist0Fast_eq (H9 : CondHist 0 9 8) :
    computePrimHist0Fast H9.word =
      packed (tierW 0) (tierN1 0)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR 0)) 1 0 (tierO 0 + i)) := by
  have hlen9 : (copRes 9).length = 6 := by decide
  have hsame : computePrimHist0Fast H9.word = computePrimHist0 H9.word := by
    unfold computePrimHist0Fast computePrimHist0; dsimp only
    rw [load_eq, loadPairList_eq, mkSpreadMasksL_eq, loadList_eq, force_eq, forcePairList_eq, forceNatList_eq, sumListWordsL_eq]
    congr 1; apply List.map_congr_left; intro j hj
    have hj6 : j < 6 := List.mem_range.mp hj
    rw [load_eq, force_eq, H9.hrow j (hlen9.symm ▸ hj6)]
    rw [spreadTreeL_eq 17 (by decide) (by decide) _ _ (tierN1 0) _ le_rfl (by decide) (H9.hfit j (hlen9.symm ▸ hj6))]
    have hsp := spreadChunked_eq (w1 := 8) (w2 := 25) (len := tierN1 0) (by decide) (by decide) _ (H9.hfit j (hlen9.symm ▸ hj6))
    unfold spreadChunked at hsp; simp only [show ¬ (8 : ℕ) = 25 by decide, ite_false, forcePairList_eq] at hsp
    exact hsp.symm
  rw [hsame]; exact computePrimHist0_eq H9
def mkPrimHist0Fast (H9 : CondHist 0 9 8) (c : Cache (computePrimHist0Fast H9.word)) : PrimHist 0 where
  htk := by decide
  word := c.val
  hword := by rw [c.eq]; exact computePrimHist0Fast_eq H9
def computeCoarsenPrimFast (tk xPrev : ℕ) : ℕ :=
  let w1 := tierW tk; let w2 := tierW (tk + 1); let n2 := tierN1 (tk + 1); let nc := (n2 + 131071) / 131072
  load (if tk = 1 then xPrev <<< w1 else xPrev) fun xAligned =>
  load (patMaskL (2 * w1) w1 17) fun mLo =>
  loadTripleList (mkCompactMasksL 17 (2 * w1) w2) fun cm =>
    pairCompactTreeL 17 w1 w2 mLo cm nc nc xAligned
theorem computeCoarsenPrimFast_eq {tk : ℕ} (htk : tk < 3) (P : PrimHist tk) :
    computeCoarsenPrimFast tk P.word =
      packed (tierW (tk + 1)) (tierN1 (tk + 1))
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR (tk + 1))) 1 0 (tierO (tk + 1) + i)) := by
  have hlog_half : ∀ {R1 R2 n : ℕ} (hR1 : 0 < R1) (hR2 : 0 < R2), R1 = 2 * R2 → 0 < n →
      logBin ⟨R2, hR2⟩ n = logBin ⟨R1, hR1⟩ n / 2 := fun {R1 R2 n} hR1 hR2 hR hn => by
    have h1 := logBin_bounds ⟨R1, hR1⟩ hn; have h2 := logBin_bounds ⟨R2, hR2⟩ hn
    have hR2r : (0 : ℝ) < (R2 : ℝ) := by exact_mod_cast hR2
    have hReq : (R1 : ℝ) = 2 * (R2 : ℝ) := by exact_mod_cast hR
    have hlo : (2 * logBin ⟨R2, hR2⟩ n : ℝ) < (logBin ⟨R1, hR1⟩ n : ℝ) + 1 := by
      have a := h2.1.trans_lt h1.2; simp only [PNat.mk_coe] at a; rw [hReq, div_lt_div_iff₀ hR2r (by positivity)] at a; nlinarith
    have hhi : (logBin ⟨R1, hR1⟩ n : ℝ) < (2 * logBin ⟨R2, hR2⟩ n + 2 : ℝ) := by
      have a := h1.1.trans_lt h2.2; simp only [PNat.mk_coe] at a; rw [hReq, div_lt_div_iff₀ (by positivity) hR2r] at a; nlinarith
    have hloN : 2 * logBin ⟨R2, hR2⟩ n < logBin ⟨R1, hR1⟩ n + 1 := by exact_mod_cast hlo
    have hhiN : logBin ⟨R1, hR1⟩ n < 2 * logBin ⟨R2, hR2⟩ n + 2 := by exact_mod_cast hhi
    omega
  have hpair : ∀ b, Low43.BinTransfer.count 1 Bval (logBin (tierR (tk + 1))) 1 0 b =
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * b) +
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * b + 1) := fun b => by
    rw [count_one_eq_card, count_one_eq_card, count_one_eq_card, ← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [mem_union, mem_filter, mem_Icc]
      have hdiv : 0 < m → logBin (tierR (tk + 1)) m = logBin (tierR tk) m / 2 := fun hm =>
        hlog_half (tierR tk).2 (tierR (tk + 1)).2 (by interval_cases tk <;> decide) hm
      constructor
      · rintro ⟨hm, hcop, hlb, hmd⟩; rw [hdiv (by omega)] at hlb
        by_cases hp : logBin (tierR tk) m % 2 = 0; left; exact ⟨hm, hcop, by omega, hmd⟩; right; exact ⟨hm, hcop, by omega, hmd⟩
      · rintro (⟨hm, hcop, hlb, hmd⟩ | ⟨hm, hcop, hlb, hmd⟩)
        · exact ⟨hm, hcop, by rw [hdiv (by omega), hlb]; omega, hmd⟩
        · exact ⟨hm, hcop, by rw [hdiv (by omega), hlb]; omega, hmd⟩
    · rw [Finset.disjoint_left]; intro m h1 h2; have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; omega
  have hzero : Low43.BinTransfer.count 1 Bval (logBin (tierR 1)) 1 0 1009292 = 0 := by
    rw [count_one_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m hm; simp only [mem_Icc] at hm; rintro ⟨hcop, hlb, _⟩
    have hm47 : 47 ≤ m := by
      by_contra hlt
      have hchk : (List.range 47).all (fun k => decide (k < 2 ∨ ¬ k.Coprime wheel43)) = true := by decide +kernel
      rcases of_decide_eq_true (List.all_eq_true.mp hchk m (List.mem_range.mpr (by omega))) with h2 | hnc <;> omega
    have hedge : Task4791Edges.edge (2 * 1009293) ≤ 47 := by decide +kernel
    have hge := (le_index_dyadic (tierR_mul_pow 1 (by decide)) (by omega) (by omega)).mp (hedge.trans hm47)
    omega
  unfold computeCoarsenPrimFast; dsimp only; rw [load_eq, load_eq, loadTripleList_eq, patMaskL_eq, mkCompactMasksL_eq, P.hword]
  have hw1 : 0 < tierW tk := by interval_cases tk <;> decide
  have hw2 : 0 < tierW (tk + 1) := by interval_cases tk <;> decide
  have hwle : tierW (tk + 1) ≤ 2 * tierW tk := by interval_cases tk <;> decide
  have hnc : tierN1 (tk + 1) ≤ 2 ^ 17 * ((tierN1 (tk + 1) + 131071) / 131072) := by interval_cases tk <;> decide
  have haligned : (if tk = 1 then packed (tierW tk) (tierN1 tk)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i)) <<< tierW tk
      else packed (tierW tk) (tierN1 tk)
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i))) =
      packed (tierW tk) (2 * tierN1 (tk + 1))
        (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i)) := by
    interval_cases tk
    · simp only [show ¬ (0 : ℕ) = 1 by decide, ite_false]; exact pack_congr _ _ fun _ _ => rfl
    · simp only [ite_true]; rw [shl_one_packed, show tierN1 1 + 1 = 2 * tierN1 2 by decide]
      refine pack_congr (tierW 1) (2 * tierN1 2) fun i _ => ?_
      cases i with
      | zero => exact hzero.symm
      | succ j => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; congr 1; change 1009293 + j = 2 * 504646 + (j + 1); omega
    · simp only [show ¬ (2 : ℕ) = 1 by decide, ite_false]; exact pack_congr _ _ fun _ _ => rfl
  rw [haligned]
  have hfit : Fits (tierW tk) (2 * tierN1 (tk + 1))
      (fun i => Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i)) := fun i hi => by
    have hlt16 : Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + i) < 2 ^ 16 := by
      interval_cases tk
      · exact count_one_lt_2p16 (tk := 0) (by decide) (by simpa [tierN1] using hi)
      · cases i with
        | zero => rw [show 2 * tierO 2 + 0 = 1009292 by decide, hzero]; decide
        | succ j =>
          rw [show 2 * tierO 2 + (j + 1) = tierO 1 + j by change 2 * 504646 + (j + 1) = 1009293 + j; omega]
          exact count_one_lt_2p16 (tk := 1) (by decide) (by simp [tierN1] at hi ⊢; omega)
      · exact count_one_lt_2p16 (tk := 2) (by decide) (by simpa [tierN1] using hi)
    exact hlt16.trans_le (Nat.pow_le_pow_right (by decide) (by interval_cases tk <;> decide))
  have hsum_lt : ∀ i < tierN1 (tk + 1),
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + 2 * i) +
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (2 * tierO (tk + 1) + (2 * i + 1)) <
      2 ^ tierW (tk + 1) := fun i hi => by
    have hp := hpair (tierO (tk + 1) + i)
    rw [show 2 * (tierO (tk + 1) + i) = 2 * tierO (tk + 1) + 2 * i by ring, Nat.add_assoc] at hp
    rw [← hp]; exact (count_one_lt_2p16 (by omega) hi).trans_le (Nat.pow_le_pow_right (by decide) (by interval_cases tk <;> decide))
  rw [pairCompactTreeL_eq 17 hw1 hw2 hwle _ _ (tierN1 (tk + 1)) _ le_rfl hnc hfit hsum_lt]
  refine pack_congr (tierW (tk + 1)) (tierN1 (tk + 1)) fun i _ => ?_
  have hp := hpair (tierO (tk + 1) + i)
  rw [show 2 * (tierO (tk + 1) + i) = 2 * tierO (tk + 1) + 2 * i by ring, Nat.add_assoc] at hp; exact hp.symm
def coarsenPrimHistFast {tk : ℕ} (htk : tk < 3) (P : PrimHist tk)
    (c : Cache (computeCoarsenPrimFast tk P.word)) : PrimHist (tk + 1) where
  htk := by omega
  word := c.val
  hword := by rw [c.eq]; exact computeCoarsenPrimFast_eq htk P
def tierLenK (tk k : ℕ) : ℕ := tierTopBin tk + 1 - k * tierO tk
def tierPrec (tk k : ℕ) : ℕ := tierW tk * tierLenK tk k
def tierLowL : ℕ → ℕ
  | 0 => 3200000 | 1 => 1600000 | 2 => 800000 | _ => 400000
def orbitCap (tk : ℕ) : ℕ :=
  704 * (tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk)
def primMaxK : ℕ → ℕ → ℕ
  | 0, 1 => 283 | 0, 2 => 4901918 | 0, 3 => 12565014 | 0, 4 => 7720180 | 0, 5 => 2014760 | 0, 6 => 189150 | 0, 7 => 12600
  | 1, 1 => 550 | 1, 2 => 9479118 | 1, 3 => 24172227 | 1, 4 => 14746882 | 1, 5 => 3798860 | 1, 6 => 333540 | 1, 7 => 15540
  | 2, 1 => 1093 | 2, 2 => 18632409 | 2, 3 => 47378076 | 2, 4 => 28802378 | 2, 5 => 7344325 | 2, 6 => 624360 | 2, 7 => 15120
  | _, 1 => 2176 | _, 2 => 37264314 | _, 3 => 94734414 | _, 4 => 57601624 | _, 5 => 14664180 | _, 6 => 1199226 | _, _ => 18522
theorem tierDec7 {tk : ℕ} (htk : tk < 4) : Cyclo43.CycloToom.Dec7 (tierPrec tk) := by
  unfold Cyclo43.CycloToom.Dec7; interval_cases tk <;> decide
theorem packed_and_pref {w n m : ℕ} (hw : 0 < w) (hmn : m ≤ n)
    (f : ℕ → ℕ) (fit : Fits w n f) :
    packed w n f &&& ((1 <<< (w * m)) - 1) = packed w m f := by
  simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
    packed_slice_range hw (show 0 + m ≤ n by omega) f fit
private theorem packed_shr_and_pref {w n m : ℕ} (hw : 0 < w) (hmn : m + 1 ≤ n)
    (f : ℕ → ℕ) (fit : Fits w n f) :
    (packed w n f >>> w) &&& ((1 <<< (w * m)) - 1) = packed w m (fun i => f (i + 1)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  have hn : n = k + 1 := by omega
  rw [hn, Cyclo43.MomentLaw.shr_one w k f (hn ▸ fit)]
  exact packed_and_pref hw (by omega) (fun i => f (i + 1)) (fun i hi => fit (i + 1) (by omega))
private theorem boundary_edges_ok :
    (List.range 4).all (fun tk =>
      decide (Task4791Edges.edge (2 ^ tk * tierO tk) ≤ 47 ∧
        Bval < Task4791Edges.edge (2 ^ tk * (tierO tk + tierN1 tk)) ∧
        2 ^ tk * (tierO tk + tierN1 tk) < 15826944)) = true := by decide +kernel
private theorem logBin_tier_eq {tk m : ℕ} (htk : tk < 4) (hm : 0 < m) :
    logBin (tierR tk) m = logBin R524k m / 2 ^ tk := by
  have h1 := logBin_bounds (tierR tk) hm
  have h2 := logBin_bounds R524k hm
  have hmR : ((2 ^ tk : ℕ) : ℝ) * ((tierR tk : ℕ) : ℝ) = (524288 : ℝ) := by
    interval_cases tk <;> norm_num [tierR, R524k, R262k, R131k, R65k]
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := Nat.cast_pos.mpr (tierR tk).2
  have h1a := (div_le_iff₀ hR_pos).mp h1.1
  have h1b := (lt_div_iff₀ hR_pos).mp h1.2
  have h2a : (logBin R524k m : ℝ) ≤ Real.log (m : ℝ) * 524288 := (div_le_iff₀ (by norm_num)).mp h2.1
  have h2b : Real.log (m : ℝ) * 524288 < (logBin R524k m : ℝ) + 1 := (lt_div_iff₀ (by norm_num)).mp h2.2
  have h2p : (0 : ℝ) < ((2 ^ tk : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos tk)
  have hloR : ((2 ^ tk * logBin (tierR tk) m : ℕ) : ℝ) < ((logBin R524k m + 1 : ℕ) : ℝ) := by
    rw [← hmR] at h2b
    have hmul := mul_le_mul_of_nonneg_left h1a h2p.le
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith [hmul, h2b]
  have hhiR : (logBin R524k m : ℝ) < (((logBin (tierR tk) m + 1) * 2 ^ tk : ℕ) : ℝ) := by
    rw [← hmR] at h2a
    have hmul := mul_lt_mul_of_pos_left h1b h2p
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith [hmul, h2a]
  have hloN : 2 ^ tk * logBin (tierR tk) m < logBin R524k m + 1 := by exact_mod_cast hloR
  have hhiN : logBin R524k m < (logBin (tierR tk) m + 1) * 2 ^ tk := by exact_mod_cast hhiR
  have h1' : logBin (tierR tk) m ≤ logBin R524k m / 2 ^ tk :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos tk)).mpr (by rw [Nat.mul_comm]; omega)
  have h2' : logBin R524k m / 2 ^ tk < logBin (tierR tk) m + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos tk)).mpr hhiN
  omega
theorem atom_bin_bounds {tk m : ℕ} (htk : tk < 4) (h47 : 47 ≤ m) (hB : m ≤ Bval) :
    tierO tk ≤ logBin (tierR tk) m ∧ logBin (tierR tk) m < tierO tk + tierN1 tk := by
  obtain ⟨hloE, hhiE, hltE⟩ := of_decide_eq_true (List.all_eq_true.mp boundary_edges_ok tk (List.mem_range.mpr htk))
  rw [logBin_tier_eq htk (by omega)]
  have hle1 : 2 ^ tk * tierO tk ≤ 2 ^ tk * (tierO tk + tierN1 tk) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hge : 2 ^ tk * tierO tk ≤ logBin R524k m := (le_index_all (by omega) (by omega)).mp (hloE.trans h47)
  have hlt : logBin R524k m < 2 ^ tk * (tierO tk + tierN1 tk) := by
    by_contra h; have h1 := (le_index_all hltE (by omega)).mpr (Nat.not_lt.mp h); omega
  exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos tk)).mpr (by rw [Nat.mul_comm]; exact hge),
         (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos tk)).mpr (by rw [Nat.mul_comm]; exact hlt)⟩
theorem cat2_packed {W s1 s2 n1 n2 N : ℕ} {f : ℕ → ℕ} {xL xR : ℕ}
    (hs : s1 + n1 = s2) (hN : n1 + n2 = N)
    (hL : xL = packed W n1 (fun k => f (s1 + k)))
    (hR : xR = packed W n2 (fun k => f (s2 + k))) :
    xL + (xR <<< (W * n1)) = packed W N (fun k => f (s1 + k)) := by
  subst hs; subst hN; rw [hL, hR]
  have h1 : packed W n2 (fun k => f (s1 + n1 + k)) = packed W n2 (fun k => f (s1 + (n1 + k))) :=
    pack_congr W n2 fun k _ => by congr 1; omega
  rw [h1, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ W) ^ n1)]
  exact (Cyclo43.Words.split (2 ^ W) n1 n2 (fun k => f (s1 + k))).symm
private theorem slice_packed {W s N off len : ℕ} {f : ℕ → ℕ} (hW : 0 < W) (hbd : off + len ≤ N)
    (hfit : Fits W N (fun k => f (s + k))) :
    ((packed W N (fun k => f (s + k)) >>> (W * off)) &&& ((1 <<< (W * len)) - 1)) =
      packed W len (fun k => f (s + off + k)) := by
  rw [packed_slice_range hW hbd _ hfit]
  exact pack_congr W len fun k _ => by congr 1; omega
theorem b0R2_gap {bi start cnt : ℕ} (hbi : bi < 7)
    (hlo : bandStart bi ≤ start) (hhi : start + cnt ≤ bandStart bi + bandCnt bi) :
    ∀ k < cnt, sbMaxGap 0 (start + k) + 43 ≤ bandW0 bi := fun k hk => by
  interval_cases bi
  · have h : sbMaxGap 0 (320 + (start - 320 + k)) + 43 ≤ bandW0 0 :=
      band_gap0_le (bi := 0) (k := start - 320 + k) (by decide) (show start - 320 + k < 126 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 320 + (start - 320 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (446 + (start - 446 + k)) + 43 ≤ bandW0 1 :=
      band_gap0_le (bi := 1) (k := start - 446 + k) (by decide) (show start - 446 + k < 26 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 446 + (start - 446 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (472 + (start - 472 + k)) + 43 ≤ bandW0 2 :=
      band_gap0_le (bi := 2) (k := start - 472 + k) (by decide) (show start - 472 + k < 19 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 472 + (start - 472 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (491 + (start - 491 + k)) + 43 ≤ bandW0 3 :=
      band_gap0_le (bi := 3) (k := start - 491 + k) (by decide) (show start - 491 + k < 16 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 491 + (start - 491 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (507 + (start - 507 + k)) + 43 ≤ bandW0 4 :=
      band_gap0_le (bi := 4) (k := start - 507 + k) (by decide) (show start - 507 + k < 14 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 507 + (start - 507 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (521 + (start - 521 + k)) + 43 ≤ bandW0 5 :=
      band_gap0_le (bi := 5) (k := start - 521 + k) (by decide) (show start - 521 + k < 11 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 521 + (start - 521 + k) = start + k by simp [bandStart] at hlo; omega] at h
  · have h : sbMaxGap 0 (532 + (start - 532 + k)) + 43 ≤ bandW0 6 :=
      band_gap0_le (bi := 6) (k := start - 532 + k) (by decide) (show start - 532 + k < 9 by simp [bandStart, bandCnt] at hlo hhi; omega)
    rwa [show 532 + (start - 532 + k) = start + k by simp [bandStart] at hlo; omega] at h
private theorem band_gapTk_band {tk bi k : ℕ} (htk : tk < 4) (hbi : bi < 7) (hk : k < bandCnt bi) :
    1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (bandStart bi + k) ≤ bandMaxGap tk bi ∧ bandMaxGap tk bi ≤ bandW0 bi * 2 ^ tk := by
  interval_cases bi
  · exact band_gapTk_le htk (bi := 0) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 1) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 2) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 3) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 4) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 5) (k := k) (by decide) (by simpa [bandCnt] using hk)
  · exact band_gapTk_le htk (bi := 6) (k := k) (by decide) (by simpa [bandCnt] using hk)
private theorem coarsen_r1_sp {tk start cnt : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hbd : start + cnt ≤ 320) :
    ∀ k < cnt, ∀ i < 2 ^ (14 - tk + 1),
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * (i + 1)) -
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * i) ≤ 1 * 2 ^ (tk - 1) := fun k hk i hi => by
  rw [Nat.one_mul]; exact r1_gap_le_pow (tk := tk - 1) (by omega) (by omega) (by simpa [show 14 - (tk - 1) = 14 - tk + 1 by omega] using hi)
private theorem coarsen_r2_sp {tk bi start cnt : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hbi : bi < 7)
    (hlo : bandStart bi ≤ start) (hhi : start + cnt ≤ bandStart bi + bandCnt bi) :
    ∀ k < cnt, ∀ i < 2 ^ (14 - tk + 1),
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * (i + 1)) -
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * i) ≤ bandW0 bi * 2 ^ (tk - 1) := fun k hk i hi => by
  have h541 : start + k < 541 := by interval_cases bi <;> simp [bandStart, bandCnt] at hhi <;> omega
  have h1 := baseGapC_le (tk := tk - 1) (idx := start + k) (i := i) (by omega) h541
    (by simpa [show 14 - (tk - 1) = 14 - tk + 1 by omega] using hi)
  have h2 := band_gapTk_band (tk := tk - 1) (bi := bi) (k := start - bandStart bi + k) (by omega) hbi (by omega)
  rw [show bandStart bi + (start - bandStart bi + k) = start + k by omega] at h2
  exact h1.trans (h2.2.1.trans h2.2.2)
private theorem r1_sb_fit {tk : ℕ} (htk : tk < 4) : Fits 16384 320 (fun k => sbWord tk (1 * 2 ^ tk) (0 + k)) := fun k hk => by
  dsimp only; rw [Nat.zero_add]; unfold sbWord
  have hb : 1 * 2 ^ tk * 2 ^ (14 - tk) = 16384 := by rw [Nat.one_mul, ← pow_add, show tk + (14 - tk) = 14 by omega]; decide
  conv_rhs => rw [← hb]
  exact packed_lt _ _ _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by simpa only [Nat.one_mul] using r1_gap_le_pow htk hk hi)))
private theorem r2_sb_fit {tk bi : ℕ} (htk : tk < 4) (hbi : bi < 7) :
    Fits (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + k)) := fun k hk => by
  dsimp only; unfold sbWord
  have hb : bandW0 bi * 2 ^ tk * 2 ^ (14 - tk) = 16384 * bandW0 bi := by
    rw [Nat.mul_assoc, ← pow_add, show tk + (14 - tk) = 14 by omega, show (2 : ℕ) ^ 14 = 16384 by decide, Nat.mul_comm]
  conv_rhs => rw [← hb]
  have h2 := band_gapTk_band htk hbi hk
  have hlt541 : bandStart bi + k < 541 := by interval_cases bi <;> simp [bandStart, bandCnt] at hk ⊢ <;> omega
  exact packed_lt _ _ _ (fun i hi => (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) ((baseGapC_le htk hlt541 hi).trans (h2.2.1.trans h2.2.2))))
private theorem log2_le_two_mul (n : ℕ) (hn : 0 < n) : Nat.log2 n + 1 ≤ 2 * n := by
  have h1 : Nat.log2 n < n := (Nat.log2_lt hn.ne').mpr Nat.lt_two_pow_self
  omega
private theorem lt_two_pow_two_mul (n : ℕ) : n < 2 ^ (2 * n) :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
theorem coarsen_r1_slice {tk off cnt : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hbd : off + cnt ≤ 320)
    (bandPrev : ℕ) (hB : bandPrev = packed 16384 320 (fun k => sbWord (tk - 1) (1 * 2 ^ (tk - 1)) k)) :
    computeCoarsenBandL tk off cnt 1 ((bandPrev >>> (16384 * off)) &&& ((1 <<< (16384 * cnt)) - 1)) =
      packed 16384 cnt (fun k => sbWord tk (1 * 2 ^ tk) (off + k)) := by
  rw [computeCoarsenBandL_eq]
  have hprev : ((bandPrev >>> (16384 * off)) &&& ((1 <<< (16384 * cnt)) - 1)) =
      packed (16384 * 1) cnt (fun k => sbWord (tk - 1) (1 * 2 ^ (tk - 1)) (off + k)) := by
    rw [hB, Nat.mul_one]
    have h0 : packed 16384 320 (fun k => sbWord (tk - 1) (1 * 2 ^ (tk - 1)) k) =
        packed 16384 320 (fun k => sbWord (tk - 1) (1 * 2 ^ (tk - 1)) (0 + k)) := pack_congr _ _ fun _ _ => by rw [Nat.zero_add]
    rw [h0]; simpa only [Nat.zero_add] using slice_packed (W := 16384) (s := 0) (N := 320) (off := off) (len := cnt) (by decide) hbd (r1_sb_fit (by omega))
  simpa only [Nat.mul_one] using computeCoarsenBand_eq htk1 htk (by decide) (by omega) hprev (coarsen_r1_sp htk1 htk hbd)
    (log2_le_two_mul _ (by positivity)) (lt_two_pow_two_mul _)
theorem coarsen_r2_slice {tk bi off cnt : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hbi : bi < 7)
    (hbd : off + cnt ≤ bandCnt bi) (bandPrev : ℕ)
    (hB : bandPrev = packed (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord (tk - 1) (bandW0 bi * 2 ^ (tk - 1)) (bandStart bi + k))) :
    computeCoarsenBandL tk (bandStart bi + off) cnt (bandW0 bi)
      ((bandPrev >>> (16384 * bandW0 bi * off)) &&& ((1 <<< (16384 * bandW0 bi * cnt)) - 1)) =
      packed (16384 * bandW0 bi) cnt (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + off + k)) := by
  rw [computeCoarsenBandL_eq]
  have hW0 : 0 < bandW0 bi := by interval_cases bi <;> decide
  have hprev : ((bandPrev >>> (16384 * bandW0 bi * off)) &&& ((1 <<< (16384 * bandW0 bi * cnt)) - 1)) =
      packed (16384 * bandW0 bi) cnt (fun k => sbWord (tk - 1) (bandW0 bi * 2 ^ (tk - 1)) (bandStart bi + off + k)) := by
    rw [hB]; exact slice_packed (W := 16384 * bandW0 bi) (s := bandStart bi) (N := bandCnt bi) (off := off) (len := cnt) (by omega) hbd (r2_sb_fit (by omega) hbi)
  have h541 : bandStart bi + off + cnt ≤ 541 := by interval_cases bi <;> simp [bandStart, bandCnt] at hbd ⊢ <;> omega
  exact computeCoarsenBand_eq htk1 htk hW0 h541 hprev
    (coarsen_r2_sp htk1 htk hbi (by omega) (by omega))
    (log2_le_two_mul _ (Nat.mul_pos hW0 (Nat.two_pow_pos _))) (lt_two_pow_two_mul _)
theorem coarsen_r2_full {tk bi : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hbi : bi < 7) (bandPrev : ℕ)
    (hB : bandPrev = packed (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord (tk - 1) (bandW0 bi * 2 ^ (tk - 1)) (bandStart bi + k))) :
    computeCoarsenBandL tk (bandStart bi) (bandCnt bi) (bandW0 bi) bandPrev =
      packed (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + k)) := by
  rw [computeCoarsenBandL_eq]
  have hW0 : 0 < bandW0 bi := by interval_cases bi <;> decide
  have h541 : bandStart bi + bandCnt bi ≤ 541 := by interval_cases bi <;> decide
  exact computeCoarsenBand_eq htk1 htk hW0 h541 hB
    (coarsen_r2_sp htk1 htk hbi le_rfl le_rfl)
    (log2_le_two_mul _ (Nat.mul_pos hW0 (Nat.two_pow_pos _))) (lt_two_pow_two_mul _)
private theorem bandMaxGap_le :
    (List.range 4).all (fun tk => (List.range 7).all (fun bi =>
      decide (bandMaxGap tk bi ≤ 1010 * 2 ^ tk))) = true := by decide +kernel
def RootOK (tk f : ℕ) : Prop :=
  tk < 4 ∧ 9 ≤ f ∧ f % 2 = 1 ∧ f ≤ 105 ∧
  (rBitsOf f, 14 - tk) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)] ∧
  (1010 * 2 ^ tk + f - 1) / f < 128
def bandWord {tk : ℕ} (B : TierBands tk) : ℕ → ℕ
  | 0 => B.b0 | 1 => B.b1 | 2 => B.b2 | 3 => B.b3 | 4 => B.b4 | 5 => B.b5 | _ => B.b6
def edgeWord {tk : ℕ} (E : TierEdges64 tk) : ℕ → ℕ
  | 0 => E.e0 | 1 => E.e1 | 2 => E.e2 | 3 => E.e3 | 4 => E.e4 | 5 => E.e5 | _ => E.e6
private theorem bandWord_eq {tk bi : ℕ} (B : TierBands tk) (hbi : bi < 7) :
    bandWord B bi = packed (16384 * bandW0 bi) (bandCnt bi) (fun k => sbWord tk (bandW0 bi * 2 ^ tk) (bandStart bi + k)) := by
  interval_cases bi
  · exact B.h0
  · exact B.h1
  · exact B.h2
  · exact B.h3
  · exact B.h4
  · exact B.h5
  · exact B.h6
private theorem edgeWord_eq {tk bi : ℕ} (E : TierEdges64 tk) (hbi : bi < 7) :
    edgeWord E bi = packed (64 * 2 ^ (14 - tk)) (bandCnt bi) (fun k => sbEdge64 tk (bandStart bi + k)) := by
  interval_cases bi
  · exact E.h0
  · exact E.h1
  · exact E.h2
  · exact E.h3
  · exact E.h4
  · exact E.h5
  · exact E.h6
private theorem rootOK_hb128 {tk f bi : ℕ} (hR : RootOK tk f) (hbi : bi < 7) :
    (bandMaxGap tk bi + f - 1) / f < 128 := by
  have hmg := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bandMaxGap_le tk (List.mem_range.mpr hR.1)) bi (List.mem_range.mpr hbi))
  exact (Nat.div_le_div_right (by omega : bandMaxGap tk bi + f - 1 ≤ 1010 * 2 ^ tk + f - 1)).trans_lt hR.2.2.2.2.2
def r1Chunk {tk f off cnt : ℕ} (B : TierBands tk) (E : TierEdges64 tk) (hR : RootOK tk f)
    (c : CacheVal (projR1RawSub tk f off cnt B.bR1 E.eR1))
    (hpos : 0 < cnt := by decide) (hbd : off + cnt ≤ 320 := by decide) :
    BandRowsOK tk f 1 off cnt c.val :=
  c.eq.symm ▸ projR1RawSub_ok B E hR.2.1 hR.2.2.2.1 hR.2.2.2.2.1 hpos hbd
def r2Chunk {tk f bi off cnt : ℕ} (s : ℕ) (B : TierBands tk) (E : TierEdges64 tk) (hR : RootOK tk f)
    (c : CacheVal (projR2RawSub tk f bi off cnt (bandWord B bi) (edgeWord E bi)))
    (hbi : bi < 7 := by decide) (hpos : 0 < cnt := by decide)
    (hbd : off + cnt ≤ bandCnt bi := by decide) (hs : bandStart bi + off = s := by decide) :
    BandRowsOK tk f (bandSBit tk f bi) s cnt c.val :=
  hs ▸ (c.eq.symm ▸ projR2RawSub_ok hR.1 hbi hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2.1
    (rootOK_hb128 hR hbi) hpos hbd (bandWord_eq B hbi) (edgeWord_eq E hbi))
def catOK {tk f sBit s1 s2 n1 n2 : ℕ} (N : ℕ) {rL rR : List ℕ}
    (hL : BandRowsOK tk f sBit s1 n1 rL) (hR : BandRowsOK tk f sBit s2 n2 rR)
    (hs : s1 + n1 = s2 := by decide) (hN : n1 + n2 = N := by decide) :
    BandRowsOK tk f sBit s1 N (catRowsL (sBit * (1 <<< (14 - tk)) * n1) rL rR) :=
  catRowsL_ok hs hN hL hR
def expR1 {tk f : ℕ} (hR : RootOK tk f) {rows : List ℕ}
    (h : BandRowsOK tk f 1 0 320 rows)
    (c : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - tk))) rows)) :
    BandRowsOK tk f 8 0 320 c.val :=
  c.eq.symm ▸ expandR1_ok hR.1 hR.2.1 h
def expR2 {tk f bi : ℕ} (s cnt : ℕ) (hR : RootOK tk f) {rows : List ℕ}
    (h : BandRowsOK tk f (bandSBit tk f bi) s cnt rows)
    (c : CacheVal (expandRowsL (bandSBit tk f bi) (cnt * (1 <<< (14 - tk))) rows))
    (hbi : bi < 7 := by decide) (hs : bandStart bi = s := by decide) (hc : bandCnt bi = cnt := by decide) :
    BandRowsOK tk f 8 s cnt c.val := by
  subst hs; subst hc; exact c.eq.symm ▸ expandR2_ok hR.1 hbi hR.2.1 h
def castS8 {tk f bi s cnt : ℕ} {rows : List ℕ}
    (h : BandRowsOK tk f (bandSBit tk f bi) s cnt rows)
    (h8 : bandSBit tk f bi = 8 := by decide) :
    BandRowsOK tk f 8 s cnt rows :=
  h8 ▸ h
def mkRootCondC {tk f : ℕ} (hR : RootOK tk f) {rows : List ℕ}
    (hrows : BandRowsOK tk f 8 0 541 rows)
    (c : Cache (trimAndPackRowsL tk rows)) : CondHist tk f 8 :=
  mkRootHistFromRows hR.1 hR.2.1 hR.2.2.1 (fun bi hbi => rootOK_hb128 hR hbi) hrows c
def mkDivCond {tk f d bw : ℕ} (H : CondHist tk f bw)
    (hbw16 : bw ≤ 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43)
    (c : Cache (computeDivHistFast tk f d bw H.word))
    (hbw8 : 8 ≤ bw := by decide) : CondHist tk d 16 :=
  divHistFast H hbw16 hd hdf hfw c hbw8
end Task4791Tiers
