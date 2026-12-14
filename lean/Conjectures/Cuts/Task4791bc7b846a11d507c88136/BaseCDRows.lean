import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDAPI

namespace Task4791Tiers

open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.CommonBands (repeatBits)

structure CondHistRows (tk f bw : ℕ) where
  htk : tk < 4
  hf : 0 < f
  hbw : 0 < bw
  rows : List ℕ
  hlen : rows.length = (copRes f).length
  hfit : ∀ j < (copRes f).length, ∀ i < tierN1 tk,
    Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD j 0) (tierO tk + i) < 2 ^ bw
  hrow : ∀ j < (copRes f).length,
    rows.getD j 0 =
      packed bw (tierN1 tk) (fun i =>
        Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 ((copRes f).getD j 0) (tierO tk + i))

def CondHistRows.toCondHist {tk f bw : ℕ} (H : CondHistRows tk f bw) : CondHist tk f bw where
  htk := H.htk
  hf := H.hf
  hbw := H.hbw
  word := packed (bw * tierN1 tk) H.rows.length (fun j => H.rows.getD j 0)
  hfit := H.hfit
  hrow := fun j hj => by
    have hfitR : Fits (bw * tierN1 tk) H.rows.length (fun k => H.rows.getD k 0) := fun k hk => by
      dsimp only
      rw [H.hrow k (H.hlen ▸ hk)]
      exact packed_lt bw (tierN1 tk) _ (H.hfit k (H.hlen ▸ hk))
    dsimp only
    rw [packed_extract_lane_f _ hfitR (H.hlen.symm ▸ hj), H.hrow j hj]

def trimRowsL (tk : ℕ) (rows : List ℕ) : List ℕ :=
  let skipBits := 8 * tierSkip tk
  let n1Bits := 8 * tierN1 tk
  load ((1 <<< n1Bits) - 1) fun maskN1 =>
    rows.map fun r => (r >>> skipBits) &&& maskN1

def mkRootCondRowsC {tk f : ℕ} (hR : RootOK tk f) {rows : List ℕ}
    (hrows : BandRowsOK tk f 8 0 541 rows)
    (c : CacheVal (trimRowsL tk rows)) : CondHistRows tk f 8 :=
  let H := mkRootCondC hR hrows ⟨trimAndPackRowsL tk rows, (Nat.mul_one _).symm⟩
  { htk := H.htk
    hf := H.hf
    hbw := H.hbw
    rows := c.val
    hlen := by
      rw [c.eq]; unfold trimRowsL; dsimp only; rw [load_eq, List.length_map]; exact hrows.1
    hfit := H.hfit
    hrow := fun j hj => by
      have hlenT : (trimRowsL tk rows).length = (copRes f).length := by
        unfold trimRowsL; dsimp only; rw [load_eq, List.length_map]; exact hrows.1
      have hfitT : Fits (8 * tierN1 tk) (trimRowsL tk rows).length
          (fun k => (trimRowsL tk rows).getD k 0) := fun k hk => by
        dsimp only
        unfold trimRowsL at hk ⊢; dsimp only at hk ⊢; rw [load_eq] at hk ⊢
        rw [List.getD_eq_getElem _ _ hk, List.getElem_map]
        exact Nat.lt_of_le_of_lt Nat.and_le_right
          (by rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      have hpack : trimAndPackRowsL tk rows =
          packed (8 * tierN1 tk) (trimRowsL tk rows).length
            (fun k => (trimRowsL tk rows).getD k 0) := by
        unfold trimAndPackRowsL trimRowsL
        dsimp only
        rw [load_eq, load_eq, loadList_eq, packRowWordsTreeL_eq _ _ _ le_rfl]
      have hrowH := H.hrow j hj
      dsimp only [H, mkRootCondC, mkRootHistFromRows] at hrowH
      rw [hpack, packed_extract_lane_f _ hfitT (hlenT.symm ▸ hj)] at hrowH
      rw [c.eq]; exact hrowH }

def computeDivRowsFast (tk f d bw : ℕ) (rowsF : List ℕ) : List ℕ :=
  let n1 := tierN1 tk
  let csF := copRes f; let csD := copRes d
  if bw = 16 then
    csD.map fun r => sumMatchingRowsL d r csF rowsF 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (rowsF.map fun rwF => rwF &&& mEv) fun evs =>
    loadList (rowsF.map fun rwF => (rwF >>> bw) &&& mEv) fun ods =>
      csD.map fun r =>
        load (sumMatchingRowsL d r csF evs 0) fun sE =>
        load (sumMatchingRowsL d r csF ods 0) fun sO =>
        load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
        load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
          (e16 + (o16 <<< 16)) &&& fullMask

def mkDivCondRows {tk f d bw : ℕ} (H : CondHistRows tk f bw)
    (hbw_lt : bw < 16) (hd : 0 < d) (hdf : d ∣ f) (hfw : f ∣ wheel43)
    (c : CacheVal (computeDivRowsFast tk f d bw H.rows))
    (hbw8 : 8 ≤ bw := by decide) : CondHistRows tk d 16 where
  htk := H.htk
  hf := hd
  hbw := by decide
  rows := c.val
  hlen := by
    have hne : bw ≠ 16 := by omega
    rw [c.eq]; unfold computeDivRowsFast; dsimp only
    rw [ite_eq_right hne, load_eq, load_eq, loadPairList_eq, loadList_eq, loadList_eq, List.length_map]
  hfit := (divHistFast H.toCondHist (by omega) hd hdf hfw
    ⟨computeDivHistFast tk f d bw H.toCondHist.word, (Nat.mul_one _).symm⟩ hbw8).hfit
  hrow := fun j hj => by
    have hne : bw ≠ 16 := by omega
    have hbw16 : bw ≤ 16 := by omega
    let outRows := computeDivRowsFast tk f d bw H.rows
    have hlenO : outRows.length = (copRes d).length := by
      dsimp only [outRows]; unfold computeDivRowsFast; dsimp only
      rw [ite_eq_right hne, load_eq, load_eq, loadPairList_eq, loadList_eq, loadList_eq, List.length_map]
    have hfitO : Fits (16 * tierN1 tk) outRows.length (fun k => outRows.getD k 0) := fun k hk => by
      dsimp only
      dsimp only [outRows] at hk ⊢; unfold computeDivRowsFast at hk ⊢; dsimp only at hk ⊢
      rw [ite_eq_right hne, load_eq, load_eq, loadPairList_eq, loadList_eq, loadList_eq] at hk ⊢
      rw [List.getD_eq_getElem _ _ hk, List.getElem_map]
      simp only [load_eq]
      exact Nat.lt_of_le_of_lt Nat.and_le_right
        (by rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    have hevs : (H.rows.map fun rwF => rwF &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) =
        ((List.range (copRes f).length).map fun k =>
          load ((H.toCondHist.word >>> (bw * tierN1 tk * k)) &&& ((1 <<< (bw * tierN1 tk)) - 1)) fun rwF =>
            rwF &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) := by
      refine List.ext_getElem (by simp [H.hlen]) fun k h1 h2 => ?_
      have hk : k < (copRes f).length := by simp at h2; exact h2
      simp only [List.getElem_map, List.getElem_range, load_eq]
      have hrowK := (H.toCondHist.hrow k hk).trans (H.hrow k hk).symm
      rw [hrowK, List.getD_eq_getElem _ _ (H.hlen.symm ▸ hk)]
    have hods : (H.rows.map fun rwF => (rwF >>> bw) &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) =
        ((List.range (copRes f).length).map fun k =>
          load ((H.toCondHist.word >>> (bw * tierN1 tk * k)) &&& ((1 <<< (bw * tierN1 tk)) - 1)) fun rwF =>
            (rwF >>> bw) &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) := by
      refine List.ext_getElem (by simp [H.hlen]) fun k h1 h2 => ?_
      have hk : k < (copRes f).length := by simp at h2; exact h2
      simp only [List.getElem_map, List.getElem_range, load_eq]
      have hrowK := (H.toCondHist.hrow k hk).trans (H.hrow k hk).symm
      rw [hrowK, List.getD_eq_getElem _ _ (H.hlen.symm ▸ hk)]
    have hpack : computeDivHistFast tk f d bw H.toCondHist.word =
        packed (16 * tierN1 tk) outRows.length (fun k => outRows.getD k 0) := by
      unfold computeDivHistFast
      dsimp only
      rw [load_eq, ite_eq_right hne, load_eq, load_eq, loadPairList_eq, loadList_eq, loadList_eq, loadList_eq]
      rw [← hevs, ← hods, packRowWordsTreeL_eq _ _ _ le_rfl]
      have hout : (copRes d).map (fun r =>
            load (sumMatchingRowsL d r (copRes f) (H.rows.map fun rwF => rwF &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) 0) fun sE =>
            load (sumMatchingRowsL d r (copRes f) (H.rows.map fun rwF => (rwF >>> bw) &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) 0) fun sO =>
            load (spreadTreeL 17 (2 * bw) 32 (mkSpreadMasksL 17 (2 * bw) 32) (((tierN1 tk + 1) / 2 + 131071) / 131072) (((tierN1 tk + 1) / 2 + 131071) / 131072) sE) fun e16 =>
            load (spreadTreeL 17 (2 * bw) 32 (mkSpreadMasksL 17 (2 * bw) 32) (((tierN1 tk + 1) / 2 + 131071) / 131072) (((tierN1 tk + 1) / 2 + 131071) / 131072) sO) fun o16 =>
              (e16 + (o16 <<< 16)) &&& ((1 <<< (16 * tierN1 tk)) - 1)) = outRows := by
        dsimp only [outRows]; unfold computeDivRowsFast; dsimp only
        rw [ite_eq_right hne, load_eq, load_eq, loadPairList_eq, loadList_eq, loadList_eq]
      rw [hout]
    have hrowD := computeDivHistFast_row_eq H.toCondHist hbw8 hbw16 hd hdf hfw j hj
    dsimp only at hrowD
    rw [hpack, packed_extract_lane_f _ hfitO (hlenO.symm ▸ hj)] at hrowD
    rw [c.eq]; exact hrowD


def buildOrbitInputRowsSM (tk f bw : ℕ) (rows : List ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    List (Bool × ℕ) :=
  let n1 := tierN1 tk; let w := tierW tk
  let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
  let cops := copRes f
  let cols := cops.map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  let biasC := 1 <<< 15
  load ((1 <<< (w * n1)) - 1) fun fullMask =>
  load (repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
  load (repeatBits w2 nHalf biasC) fun bHalf =>
  load (repeatBits w n1 biasC) fun biasW =>
  loadPairList (mkSpreadMasksL 17 w2 (2 * w)) fun sm =>
  loadList (rows.map fun rw => rw &&& mEv) fun evs =>
  loadList (rows.map fun rw => (rw >>> bw) &&& mEv) fun ods =>
    (List.range S.d).map fun r =>
      loadPair (accumPosNegL r (evs.zip cols) 0 0) fun accE =>
      loadPair (accumPosNegL r (ods.zip cols) 0 0) fun accO =>
      load (bHalf + accE.1 - accE.2) fun uE =>
      load (bHalf + accO.1 - accO.2) fun uO =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uE) fun sE =>
      load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uO) fun sO =>
      load ((sE + (sO <<< w)) &&& fullMask) fun sFull =>
        if biasW ≤ sFull then (false, sFull - biasW) else (true, biasW - sFull)

theorem buildOrbitInputRowsSM_eq {tk f bw : ℕ} (H : CondHistRows tk f bw)
    (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    buildOrbitInputRowsSM tk f bw H.rows S ind = buildOrbitInputSM tk f bw H.toCondHist.word S ind := by
  unfold buildOrbitInputRowsSM buildOrbitInputSM
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map, Function.comp_def]
  have hevs : (H.rows.map fun rw => rw &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) =
      ((List.range (copRes f).length).map fun j =>
        ((H.toCondHist.word >>> (bw * tierN1 tk * j)) &&& ((1 <<< (bw * tierN1 tk)) - 1)) &&&
          repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) := by
    refine List.ext_getElem (by simp [H.hlen]) fun j h1 h2 => ?_
    have hj : j < (copRes f).length := by simp at h2; exact h2
    simp only [List.getElem_map, List.getElem_range]
    have hrowJ := (H.toCondHist.hrow j hj).trans (H.hrow j hj).symm
    rw [hrowJ, List.getD_eq_getElem _ _ (H.hlen.symm ▸ hj)]
  have hods : (H.rows.map fun rw => (rw >>> bw) &&& repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) =
      ((List.range (copRes f).length).map fun j =>
        (((H.toCondHist.word >>> (bw * tierN1 tk * j)) &&& ((1 <<< (bw * tierN1 tk)) - 1)) >>> bw) &&&
          repeatBits (2 * bw) ((tierN1 tk + 1) / 2) ((1 <<< bw) - 1)) := by
    refine List.ext_getElem (by simp [H.hlen]) fun j h1 h2 => ?_
    have hj : j < (copRes f).length := by simp at h2; exact h2
    simp only [List.getElem_map, List.getElem_range]
    have hrowJ := (H.toCondHist.hrow j hj).trans (H.hrow j hj).symm
    rw [hrowJ, List.getD_eq_getElem _ _ (H.hlen.symm ▸ hj)]
  rw [hevs, hods]


private theorem biasStep_sum_m {st Q base e B : ℕ} (hst : st = 1 ∨ st = 2) (hbQ : base ≤ Q) (i : ℕ) :
    let s := biasStep st Q base e B
    s.1 + total (fun b => s.2.1 + st * (b * s.2.2)) i =
      ∑ b ∈ range (Q + st * i), (b + e) * (if base ≤ b then B else 0) := by
  intro s; induction i with
  | zero =>
    dsimp only [s, biasStep]; simp only [total, range_zero, sum_empty, Nat.add_zero, Nat.mul_zero]
    conv_rhs => rw [show Q = base + (Q - base) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ range base, (x + e) * (if base ≤ x then B else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [show ¬ base ≤ x by have := mem_range.mp hx; omega]
    rw [hz, Nat.zero_add]
    calc B * ((Q - base) * (base + e) + (Q - base) * (Q - base - 1) / 2)
        = B * (∑ _t ∈ range (Q - base), (base + e) + ∑ t ∈ range (Q - base), t) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
      _ = ∑ t ∈ range (Q - base), B * ((base + e) + t) := by rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [ite_eq_left (Nat.le_add_right _ _)]; ring
  | succ i ih =>
    have hsucc : total (fun b => s.2.1 + st * (b * s.2.2)) (i + 1) =
        total (fun b => s.2.1 + st * (b * s.2.2)) i + (s.2.1 + st * (i * s.2.2)) := Finset.sum_range_succ _ i
    rw [hsucc, ← Nat.add_assoc, ih]; dsimp only [s, biasStep]
    rcases hst with rfl | rfl
    · rw [show Q + 1 * (i + 1) = (Q + 1 * i) + 1 by ring, Finset.sum_range_succ, ite_eq_left (by omega : base ≤ Q + 1 * i)]; ring
    · rw [show Q + 2 * (i + 1) = (Q + 2 * i) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ite_eq_left (by omega : base ≤ Q + 2 * i), ite_eq_left (by omega : base ≤ Q + 2 * i + 1)]; ring

private theorem biasCombMod_eq {tk W m m1 cc c0 c1 : ℕ} (htk : tk < 4) (hW : 0 < W)
    (hm : m = (cc + tierModS tk - 1) / tierModS tk) (hm1 : m1 = cc / tierModS tk)
    (hc0 : c0 = (cc + tierModS tk) / tierModS tk) (hc1 : c1 = (cc + tierModS tk - 1) / tierModS tk)
    (hcc4 : tk = 3 → cc % 4 = 1)
    (hcnt : ∀ r < tierModS tk, tierModCnt tk r = if tk = 3 then (if r < 2 then m else m1) else (if r = 0 then c0 else c1))
    (f : ℕ → ℕ) (low cY cC : ℕ)
    (hsum : ∀ i ≤ cc, low + total (fun b => cY + tierStride tk * (b * cC)) i = f i)
    (hcapF : f cc < 2 ^ W - 1) :
    ∀ r < tierModS tk,
      (biasCombMod tk W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
        ((1 <<< (W * c0)) - 1) ((1 <<< (W * c1)) - 1)
        (repeatBits W (m + 1) 1) (repeatBits W m 1) (repeatBits W m1 1)
        (packed W m (fun j => j)) (packed W m1 (fun j => j)) low cY cC).getD r 0 =
      packed W (tierModCnt tk r) (fun j => f (tierModS tk * j + r)) := by
  intro r hr
  let y : ℕ → ℕ := fun b => cY + tierStride tk * (b * cC)
  have hlow_lt : low + total y cc < 2 ^ W := by have := hsum cc le_rfl; dsimp only [y]; omega
  have hsmall : total y cc < 2 ^ W - 1 := by have := hsum cc le_rfl; dsimp only [y]; omega
  have ho_m : repeatBits W m 1 = packed W m (fun _ => 1) := repeatBits_packed hW
  have ho_m1 : repeatBits W m1 1 = packed W m1 (fun _ => 1) := repeatBits_packed hW
  unfold biasCombMod; simp only [load_eq]
  by_cases htk3 : tk = 3
  · subst htk3
    have hst1 : tierStride 3 = 1 := rfl
    have hS4 : tierModS 3 = 4 := rfl
    have hmod := hcc4 rfl
    rw [hS4] at hm hm1 hr
    rw [ite_eq_left rfl, ho_m, ho_m1]
    simp only [scale_pack, pack_add, Nat.mul_one]
    have hy0 : packed W m (fun j => cY + 4 * cC * j) = packed W m (fun j => y (4 * j)) :=
      pack_congr W m fun j _ => by dsimp only [y]; rw [hst1]; ring
    have hy1 : packed W m1 (fun j => cY + cC + 4 * cC * j) = packed W m1 (fun j => y (4 * j + 1)) :=
      pack_congr W m1 fun j _ => by dsimp only [y]; rw [hst1]; ring
    have hy2 : packed W m1 (fun j => cY + 2 * cC + 4 * cC * j) = packed W m1 (fun j => y (4 * j + 2)) :=
      pack_congr W m1 fun j _ => by dsimp only [y]; rw [hst1]; ring
    have hy3 : packed W m1 (fun j => cY + 3 * cC + 4 * cC * j) = packed W m1 (fun j => y (4 * j + 3)) :=
      pack_congr W m1 fun j _ => by dsimp only [y]; rw [hst1]; ring
    rw [hy0, hy1, hy2, hy3]
    have hcore := combMod4_core hW (m := m) (m1 := m1) (cc := cc) (by omega) (by omega) low y hsmall hlow_lt
    have hres : _ = [packed W m (fun j => low + total y (4 * j)),
                     packed W m (fun j => low + total y (4 * j + 1)),
                     packed W m1 (fun j => low + total y (4 * j + 2)),
                     packed W m1 (fun j => low + total y (4 * j + 3))] :=
      congrArg₂ List.cons hcore.1 (congrArg₂ List.cons hcore.2.1 (congrArg₂ List.cons hcore.2.2.1 (congrArg₂ List.cons hcore.2.2.2 rfl)))
    rw [hres, hcnt r hr, hS4]
    interval_cases r <;> (
      simp only [ite_true, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact pack_congr W _ fun j hj => hsum _ (by omega))
  · have htk_lt3 : tk < 3 := by omega
    have hst2 : tierStride tk = 2 := by interval_cases tk <;> decide
    have hS2 : tierModS tk = 2 := by unfold tierModS; rw [ite_eq_right htk3]
    rw [hS2] at hm hm1 hc0 hc1
    rw [ite_eq_right htk3, ho_m, ho_m1]
    simp only [scale_pack, pack_add, Nat.mul_one]
    have hy0 : packed W m (fun j => cY + 4 * cC * j) = packed W m (fun j => y (2 * j)) :=
      pack_congr W m fun j _ => by dsimp only [y]; rw [hst2]; ring
    have hy1 : packed W m1 (fun j => cY + 2 * cC + 4 * cC * j) = packed W m1 (fun j => y (2 * j + 1)) :=
      pack_congr W m1 fun j _ => by dsimp only [y]; rw [hst2]; ring
    rw [hy0, hy1]
    rw [show cc + 2 - 1 = cc + 1 by omega] at hm hc1
    have hcore := combMod2_core hW hm hm1 hc0 hc1 low y hsmall hlow_lt
    have hres : _ = [packed W c0 (fun j => low + total y (2 * j)),
                     packed W c1 (fun j => low + total y (2 * j + 1))] :=
      congrArg₂ List.cons hcore.1 (congrArg₂ List.cons hcore.2 rfl)
    rw [hres, hcnt r hr, ite_eq_right htk3]; rw [hS2] at hr ⊢
    interval_cases r <;> (
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact pack_congr W _ fun j hj => hsum _ (by omega))

theorem computeBiasModWith_eq {tk : ℕ} (htk : tk < 4) :
    let W := tierModW tk; let m := tierModM tk; let m1 := tierModM1 tk
    let bm := computeBiasModWith tk W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
      ((1 <<< (W * tierModCnt tk 0)) - 1) ((1 <<< (W * tierModCnt tk 1)) - 1)
      (repeatBits W (m + 1) 1) (repeatBits W m 1) (repeatBits W m1 1) (mkFastMasksL (tierModD tk) W)
    let J := fun i => tierJ0 tk + tierStride tk * i
    let loB := fun k i => ∑ b ∈ range (J i + 1 - k), b * biasFn tk k b
    let hiB := fun k i => ∑ b ∈ range (J i + 1), (b + k) * biasFn tk k b
    let bpLF := fun i => 420 * loB 1 i + 140 * loB 3 i + 84 * loB 5 i + 60 * loB 7 i
    let bnLF := fun i => 210 * hiB 2 i + 105 * hiB 4 i + 70 * hiB 6 i
    let bpHF := fun i => 420 * hiB 1 i + 140 * hiB 3 i + 84 * hiB 5 i + 60 * hiB 7 i
    let bnHF := fun i => 210 * loB 2 i + 105 * loB 4 i + 70 * loB 6 i
    ∀ r < tierModS tk,
      bm.1.getD r 0 = packed W (tierModCnt tk r) (fun j => bpLF (tierModS tk * j + r)) ∧
      bm.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => bnLF (tierModS tk * j + r)) ∧
      bm.2.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => bpHF (tierModS tk * j + r)) ∧
      bm.2.2.2.getD r 0 = packed W (tierModCnt tk r) (fun j => bnHF (tierModS tk * j + r)) := by
  intro W m m1 bm J loB hiB bpLF bnLF bpHF bnHF
  have hW : 0 < W := by dsimp only [W, tierModW]; interval_cases tk <;> decide
  have hD : m ≤ 2 ^ tierModD tk := by dsimp only [m, tierModM, tierModS, tierModD]; interval_cases tk <;> decide
  have hcapW : orbitCap tk < 2 ^ W - 1 := by dsimp only [W, tierModW]; interval_cases tk <;> decide
  have hst : tierStride tk = 1 ∨ tierStride tk = 2 := by interval_cases tk <;> decide
  have h7o : 7 * tierO tk + 7 ≤ tierJ0 tk + 1 := by interval_cases tk <;> decide
  have hB1 : 1 <<< (tierW tk - 1) = 2 ^ (tierW tk - 1) := Nat.one_shiftLeft _
  have hcap_all := (biasWords_spec htk).2
  have hcc_lt : tierCC tk < tierNC tk := by unfold tierNC; omega
  have hfw0 : fastWithV2 (mkFastMasksL (tierModD tk) W) (repeatBits W m 1) = packed W m (fun j => j) := by
    rw [fastWithV2_eq, mkFastMasksL_eq_m, fastWith_eq (tierModD tk) W _ hW, repeatBits_packed hW,
      fast_ok hW hD _ (fun _ _ => by have := Nat.two_pow_pos W; omega)]
    exact pack_congr W m fun j _ => Nat.mul_one j
  have hfw1 : packed W m (fun j => j) &&& ((1 <<< (W * m1)) - 1) =
      packed W m1 (fun j => j) := by
    exact packed_and_pref_l hW (by dsimp only [m, m1, tierModM, tierModM1, tierModS]; interval_cases tk <;> decide) _
      (fun j hj => by
        have hmW : m < 2 ^ W := by dsimp only [m, W, tierModM, tierModS, tierModW]; interval_cases tk <;> decide
        omega)
  have hbc : ∀ (f : ℕ → ℕ) (low cY cC : ℕ),
      (∀ i ≤ tierCC tk, low + total (fun b => cY + tierStride tk * (b * cC)) i = f i) →
      f (tierCC tk) ≤ orbitCap tk →
      let res := biasCombMod tk W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
        ((1 <<< (W * tierModCnt tk 0)) - 1) ((1 <<< (W * tierModCnt tk 1)) - 1)
        (repeatBits W (m + 1) 1) (repeatBits W m 1) (repeatBits W m1 1)
        (packed W m (fun j => j)) (packed W m1 (fun j => j)) low cY cC
      ∀ r < tierModS tk, res.getD r 0 = packed W (tierModCnt tk r) (fun j => f (tierModS tk * j + r)) :=
    fun f low cY cC hsum hcapF =>
      biasCombMod_eq htk hW rfl rfl
        (by dsimp only [tierModCnt, tierModS, tierNC]; interval_cases tk <;> decide)
        (by dsimp only [tierModCnt, tierModS, tierNC]; interval_cases tk <;> decide)
        (fun h => by subst h; decide)
        (fun r hr => by
          dsimp only [m, m1, tierModM, tierModM1, tierModCnt, tierModS, tierNC] at hr ⊢
          interval_cases tk
          · have : r < 2 := hr; interval_cases r <;> decide
          · have : r < 2 := hr; interval_cases r <;> decide
          · have : r < 2 := hr; interval_cases r <;> decide
          · have : r < 4 := hr; interval_cases r <;> decide)
        f low cY cC hsum (lt_of_le_of_lt hcapF hcapW)
  have hS : ∀ k Q e i, k * tierO tk ≤ Q →
      let s := biasStep (tierStride tk) Q (k * tierO tk) e (2 ^ (tierW tk - 1))
      s.1 + total (fun b => s.2.1 + tierStride tk * (b * s.2.2)) i =
        ∑ b ∈ range (Q + tierStride tk * i), (b + e) * biasFn tk k b := fun k Q e i hle =>
    biasStep_sum_m hst hle i
  have hle_k : ∀ k, k ≤ 7 → k * tierO tk ≤ tierJ0 tk + 1 - 7 := fun k hk => by
    have := Nat.mul_le_mul_right (tierO tk) hk; omega
  have hcomb4_sum : ∀ Q1 Q3 Q5 Q7 e1 e3 e5 e7 i,
      1 * tierO tk ≤ Q1 → 3 * tierO tk ≤ Q3 → 5 * tierO tk ≤ Q5 → 7 * tierO tk ≤ Q7 →
      let s1 := biasStep (tierStride tk) Q1 (1 * tierO tk) e1 (2 ^ (tierW tk - 1))
      let s3 := biasStep (tierStride tk) Q3 (3 * tierO tk) e3 (2 ^ (tierW tk - 1))
      let s5 := biasStep (tierStride tk) Q5 (5 * tierO tk) e5 (2 ^ (tierW tk - 1))
      let s7 := biasStep (tierStride tk) Q7 (7 * tierO tk) e7 (2 ^ (tierW tk - 1))
      (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1) +
        total (fun b => (420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1) +
          tierStride tk * (b * (420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2))) i =
      420 * (∑ b ∈ range (Q1 + tierStride tk * i), (b + e1) * biasFn tk 1 b) +
      140 * (∑ b ∈ range (Q3 + tierStride tk * i), (b + e3) * biasFn tk 3 b) +
       84 * (∑ b ∈ range (Q5 + tierStride tk * i), (b + e5) * biasFn tk 5 b) +
       60 * (∑ b ∈ range (Q7 + tierStride tk * i), (b + e7) * biasFn tk 7 b) := by
    intro Q1 Q3 Q5 Q7 e1 e3 e5 e7 i h1 h3 h5 h7 s1 s3 s5 s7
    rw [← hS 1 Q1 e1 i h1, ← hS 3 Q3 e3 i h3, ← hS 5 Q5 e5 i h5, ← hS 7 Q7 e7 i h7]
    have hsplit : total (fun b => (420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1) +
        tierStride tk * (b * (420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2))) i =
        420 * total (fun b => s1.2.1 + tierStride tk * (b * s1.2.2)) i +
        140 * total (fun b => s3.2.1 + tierStride tk * (b * s3.2.2)) i +
         84 * total (fun b => s5.2.1 + tierStride tk * (b * s5.2.2)) i +
         60 * total (fun b => s7.2.1 + tierStride tk * (b * s7.2.2)) i := by
      simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]; dsimp only [s1, s3, s5, s7]; ring
  have hcomb3_sum : ∀ Q2 Q4 Q6 e2 e4 e6 i,
      2 * tierO tk ≤ Q2 → 4 * tierO tk ≤ Q4 → 6 * tierO tk ≤ Q6 →
      let s2 := biasStep (tierStride tk) Q2 (2 * tierO tk) e2 (2 ^ (tierW tk - 1))
      let s4 := biasStep (tierStride tk) Q4 (4 * tierO tk) e4 (2 ^ (tierW tk - 1))
      let s6 := biasStep (tierStride tk) Q6 (6 * tierO tk) e6 (2 ^ (tierW tk - 1))
      (210 * s2.1 + 105 * s4.1 + 70 * s6.1) +
        total (fun b => (210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1) +
          tierStride tk * (b * (210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2))) i =
      210 * (∑ b ∈ range (Q2 + tierStride tk * i), (b + e2) * biasFn tk 2 b) +
      105 * (∑ b ∈ range (Q4 + tierStride tk * i), (b + e4) * biasFn tk 4 b) +
       70 * (∑ b ∈ range (Q6 + tierStride tk * i), (b + e6) * biasFn tk 6 b) := by
    intro Q2 Q4 Q6 e2 e4 e6 i h2 h4 h6 s2 s4 s6
    rw [← hS 2 Q2 e2 i h2, ← hS 4 Q4 e4 i h4, ← hS 6 Q6 e6 i h6]
    have hsplit : total (fun b => (210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1) +
        tierStride tk * (b * (210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2))) i =
        210 * total (fun b => s2.2.1 + tierStride tk * (b * s2.2.2)) i +
        105 * total (fun b => s4.2.1 + tierStride tk * (b * s4.2.2)) i +
         70 * total (fun b => s6.2.1 + tierStride tk * (b * s6.2.2)) i := by
      simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]; dsimp only [s2, s4, s6]; ring
  dsimp only [bm]; unfold computeBiasModWith; simp only [load_eq, loadList_eq, hfw0, hfw1, hB1]
  intro r hr; refine ⟨?_, ?_, ?_, ?_⟩
  · exact hbc bpLF _ _ _ (fun i _ => by
      rw [hcomb4_sum (tierJ0 tk + 1 - 1) (tierJ0 tk + 1 - 3) (tierJ0 tk + 1 - 5) (tierJ0 tk + 1 - 7) 0 0 0 0 i
        (by have := hle_k 1 (by decide); omega) (by have := hle_k 3 (by decide); omega)
        (by have := hle_k 5 (by decide); omega) (by have := hle_k 7 (by decide); omega)]
      dsimp only [bpLF, loB, J]; simp only [Nat.add_zero]
      rw [show tierJ0 tk + 1 - 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 1 by omega,
        show tierJ0 tk + 1 - 3 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 3 by omega,
        show tierJ0 tk + 1 - 5 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 5 by omega,
        show tierJ0 tk + 1 - 7 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 7 by omega])
      (hcap_all (tierCC tk) hcc_lt).1 r hr
  · exact hbc bnLF _ _ _ (fun i _ => by
      rw [hcomb3_sum (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1) 2 4 6 i
        (by have := hle_k 2 (by decide); omega) (by have := hle_k 4 (by decide); omega)
        (by have := hle_k 6 (by decide); omega)]
      dsimp only [bnLF, hiB, J]
      rw [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.1 r hr
  · exact hbc bpHF _ _ _ (fun i _ => by
      rw [hcomb4_sum (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1) 1 3 5 7 i
        (by have := hle_k 1 (by decide); omega) (by have := hle_k 3 (by decide); omega)
        (by have := hle_k 5 (by decide); omega) (by have := hle_k 7 (by decide); omega)]
      dsimp only [bpHF, hiB, J]
      rw [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.2.1 r hr
  · exact hbc bnHF _ _ _ (fun i _ => by
      rw [hcomb3_sum (tierJ0 tk + 1 - 2) (tierJ0 tk + 1 - 4) (tierJ0 tk + 1 - 6) 0 0 0 i
        (by have := hle_k 2 (by decide); omega) (by have := hle_k 4 (by decide); omega)
        (by have := hle_k 6 (by decide); omega)]
      dsimp only [bnHF, loB, J]; simp only [Nat.add_zero]
      rw [show tierJ0 tk + 1 - 2 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 2 by omega,
        show tierJ0 tk + 1 - 4 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 4 by omega,
        show tierJ0 tk + 1 - 6 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 6 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.2.2 r hr

private theorem combMod2_eq_combineS {tk : ℕ} (htk : tk < 3)
    (qm low : ℕ) (C R : ℕ → ℕ) (hC : ∀ b < tierCC tk, C b < 2 ^ tierModW tk)
    (hlow_lt : low + total (fun b => qm * C b + R b + 2 * (b * C b)) (tierCC tk) < 2 ^ tierModW tk - 1) :
    let W := tierModW tk; let cc := tierCC tk; let m := tierModM tk; let m1 := tierModM1 tk
    let cr := (packed W m (fun j => C (2 * j)), packed W m1 (fun j => C (2 * j + 1)),
               packed W m (fun j => R (2 * j)), packed W m1 (fun j => R (2 * j + 1)))
    let res := combMod2 W qm m ((1 <<< (W * tierModCnt tk 0)) - 1) ((1 <<< (W * tierModCnt tk 1)) - 1)
      (repeatBits W (m + 1) 1) (mkFastMasksL (tierModD tk) W) low cr
    let q128 := combineSWithV2 2 cc (repeatBits 128 (cc + 1) 1) (mkFastMasksL (tierD tk) 128)
      low (packed 128 cc (fun b => qm * C b + R b)) (packed 128 cc C)
    ∀ r < 2, res.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (2 * j + r) q128) := by
  intro W cc m m1 cr res q128
  let y : ℕ → ℕ := fun b => qm * C b + R b + 2 * (b * C b)
  have hlow_y : low + total y cc < 2 ^ W - 1 := hlow_lt
  have hW : 0 < W := by dsimp only [W, tierModW]; interval_cases tk <;> decide
  have hW128 : W ≤ 128 := by dsimp only [W, tierModW]; interval_cases tk <;> decide
  have hD : m ≤ 2 ^ tierModD tk := by dsimp only [m, tierModM, tierModS, tierModD]; interval_cases tk <;> decide
  have hD128 : cc ≤ 2 ^ tierD tk := by dsimp only [cc]; interval_cases tk <;> decide
  have hpowW : 2 ^ W ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hW128
  have hq128 : q128 = packed 128 (cc + 1) (fun i => low + total y i) :=
    combineSWithV2_packed (st := 2) (cc := cc) (D := tierD tk) hD128 low _ _
      (fun b hb => (hC b hb).trans_le hpowW) (by dsimp only [y] at hlow_y; omega)
  have hfit128 : Fits 128 (cc + 1) (fun i => low + total y i) := fun i hi => by
    dsimp only; have := total_mono y (show i ≤ cc by omega); omega
  have hm_eq : m = (cc + 1) / 2 := by dsimp only [m, cc, tierModM, tierModS]; interval_cases tk <;> decide
  have hm1_eq : m1 = cc / 2 := by dsimp only [m1, cc, tierModM1, tierModS]; interval_cases tk <;> decide
  have hc0_eq : tierModCnt tk 0 = (cc + 2) / 2 := by dsimp only [cc, tierModCnt, tierModS, tierNC]; interval_cases tk <;> decide
  have hc1_eq : tierModCnt tk 1 = (cc + 1) / 2 := by dsimp only [cc, tierModCnt, tierModS, tierNC]; interval_cases tk <;> decide
  have hy0 : qm * cr.1 + cr.2.2.1 + 4 * fastWithV2 (mkFastMasksL (tierModD tk) W) cr.1 = packed W m (fun j => y (2 * j)) := by
    dsimp only [cr]
    rw [fastWithV2_eq, mkFastMasksL_eq_m, fastWith_eq (tierModD tk) W _ hW,
      fast_ok hW hD _ (fun j hj => hC _ (by omega)), scale_pack, scale_pack, pack_add, pack_add]
    exact pack_congr W m fun j _ => by dsimp only [y]; ring
  have hy1 : qm * cr.2.1 + cr.2.2.2 + 2 * cr.2.1 + 4 * fastWithV2 (mkFastMasksL (tierModD tk) W) cr.2.1 = packed W m1 (fun j => y (2 * j + 1)) := by
    dsimp only [cr]
    rw [fastWithV2_eq, mkFastMasksL_eq_m, fastWith_eq (tierModD tk) W _ hW,
      fast_ok hW ((show m1 ≤ m by omega).trans hD) _ (fun j hj => hC _ (by omega)),
      scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
    exact pack_congr W m1 fun j _ => by dsimp only [y]; ring
  have hcore := combMod2_core hW hm_eq hm1_eq hc0_eq hc1_eq low y (by omega) (by omega)
  have hres : res = [packed W (tierModCnt tk 0) (fun j => low + total y (2 * j)),
                     packed W (tierModCnt tk 1) (fun j => low + total y (2 * j + 1))] := by
    dsimp only [res]; unfold combMod2; simp only [load_eq]; rw [hy0, hy1]
    exact congrArg₂ List.cons hcore.1 (congrArg₂ List.cons hcore.2 rfl)
  intro r hr; rw [hres, hq128]
  interval_cases r
  · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine pack_congr W _ fun j hj => ?_
    rw [lane_packed 128 (cc + 1) _ hfit128, ite_eq_left (by omega), Nat.add_zero]
  · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine pack_congr W _ fun j hj => ?_
    rw [lane_packed 128 (cc + 1) _ hfit128, ite_eq_left (by omega)]

private theorem pairQuad4_eq {w W L m m1 a1 a3 a5 a7 b1 b3 b5 b7 : ℕ}
    (hW : 0 < W) (hmL : m ≤ L) (hm1L : m1 ≤ L)
    (hB : (a1 + a3 + a5 + a7) * (2 * 2 ^ w) < 2 ^ W)
    (hR : (2 * (b1 + b3 + b5 + b7) + (a1 + a3 + a5 + a7)) * 2 ^ w < 2 ^ W)
    (u10 u11 u12 u13 u30 u31 u32 u33 u50 u51 u52 u53 u70 u71 u72 u73 : ℕ → ℕ)
    (f1 f3 f5 f7 : ℕ → ℕ)
    (hlt : ∀ j < L,
      u10 j < 2 ^ w ∧ u11 j < 2 ^ w ∧ u12 j < 2 ^ w ∧ u13 j < 2 ^ w ∧
      u30 j < 2 ^ w ∧ u31 j < 2 ^ w ∧ u32 j < 2 ^ w ∧ u33 j < 2 ^ w ∧
      u50 j < 2 ^ w ∧ u51 j < 2 ^ w ∧ u52 j < 2 ^ w ∧ u53 j < 2 ^ w ∧
      u70 j < 2 ^ w ∧ u71 j < 2 ^ w ∧ u72 j < 2 ^ w ∧ u73 j < 2 ^ w)
    (heq0 : ∀ j < m, u10 j = f1 (4 * j) ∧ u11 j = f1 (4 * j + 1) ∧
                     u30 j = f3 (4 * j) ∧ u31 j = f3 (4 * j + 1) ∧
                     u50 j = f5 (4 * j) ∧ u51 j = f5 (4 * j + 1) ∧
                     u70 j = f7 (4 * j) ∧ u71 j = f7 (4 * j + 1))
    (heq1 : ∀ j < m1, u12 j = f1 (4 * j + 2) ∧ u13 j = f1 (4 * j + 3) ∧
                      u32 j = f3 (4 * j + 2) ∧ u33 j = f3 (4 * j + 3) ∧
                      u52 j = f5 (4 * j + 2) ∧ u53 j = f5 (4 * j + 3) ∧
                      u72 j = f7 (4 * j + 2) ∧ u73 j = f7 (4 * j + 3)) :
    let C := fun b => a1 * cnt2 f1 b + a3 * cnt2 f3 b + a5 * cnt2 f5 b + a7 * cnt2 f7 b
    let R := fun b => b1 * cnt2 f1 b + b3 * cnt2 f3 b + b5 * cnt2 f5 b + b7 * cnt2 f7 b +
      a1 * delta2 f1 b + a3 * delta2 f3 b + a5 * delta2 f5 b + a7 * delta2 f7 b
    pairQuad4 ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) a1 a3 a5 a7 b1 b3 b5 b7
      (packed W L u10, packed W L u11, packed W L u12, packed W L u13)
      (packed W L u30, packed W L u31, packed W L u32, packed W L u33)
      (packed W L u50, packed W L u51, packed W L u52, packed W L u53)
      (packed W L u70, packed W L u71, packed W L u72, packed W L u73) =
      (packed W m (fun j => C (2 * j)), packed W m1 (fun j => C (2 * j + 1)),
       packed W m (fun j => R (2 * j)), packed W m1 (fun j => R (2 * j + 1))) := by
  intro C R; unfold pairQuad4; simp only [load_eq, scale_pack, pack_add]
  have hfC0 : Fits W L (fun j => a1 * (u10 j + u11 j) + a3 * (u30 j + u31 j) + a5 * (u50 j + u51 j) + a7 * (u70 j + u71 j)) := fun j hj => by
    dsimp only; have h := hlt j hj
    have h1 := Nat.mul_le_mul_left a1 (show u10 j + u11 j ≤ 2 * 2 ^ w by omega)
    have h3 := Nat.mul_le_mul_left a3 (show u30 j + u31 j ≤ 2 * 2 ^ w by omega)
    have h5 := Nat.mul_le_mul_left a5 (show u50 j + u51 j ≤ 2 * 2 ^ w by omega)
    have h7 := Nat.mul_le_mul_left a7 (show u70 j + u71 j ≤ 2 * 2 ^ w by omega)
    have hs : a1 * (2 * 2 ^ w) + a3 * (2 * 2 ^ w) + a5 * (2 * 2 ^ w) + a7 * (2 * 2 ^ w) = (a1 + a3 + a5 + a7) * (2 * 2 ^ w) := by ring
    omega
  have hfC1 : Fits W L (fun j => a1 * (u12 j + u13 j) + a3 * (u32 j + u33 j) + a5 * (u52 j + u53 j) + a7 * (u72 j + u73 j)) := fun j hj => by
    dsimp only; have h := hlt j hj
    have h1 := Nat.mul_le_mul_left a1 (show u12 j + u13 j ≤ 2 * 2 ^ w by omega)
    have h3 := Nat.mul_le_mul_left a3 (show u32 j + u33 j ≤ 2 * 2 ^ w by omega)
    have h5 := Nat.mul_le_mul_left a5 (show u52 j + u53 j ≤ 2 * 2 ^ w by omega)
    have h7 := Nat.mul_le_mul_left a7 (show u72 j + u73 j ≤ 2 * 2 ^ w by omega)
    have hs : a1 * (2 * 2 ^ w) + a3 * (2 * 2 ^ w) + a5 * (2 * 2 ^ w) + a7 * (2 * 2 ^ w) = (a1 + a3 + a5 + a7) * (2 * 2 ^ w) := by ring
    omega
  have hfR0 : Fits W L (fun j => b1 * (u10 j + u11 j) + b3 * (u30 j + u31 j) + b5 * (u50 j + u51 j) + b7 * (u70 j + u71 j) +
      a1 * u11 j + a3 * u31 j + a5 * u51 j + a7 * u71 j) := fun j hj => by
    dsimp only; have h := hlt j hj
    have hb1 := Nat.mul_le_mul_left b1 (show u10 j + u11 j ≤ 2 * 2 ^ w by omega)
    have hb3 := Nat.mul_le_mul_left b3 (show u30 j + u31 j ≤ 2 * 2 ^ w by omega)
    have hb5 := Nat.mul_le_mul_left b5 (show u50 j + u51 j ≤ 2 * 2 ^ w by omega)
    have hb7 := Nat.mul_le_mul_left b7 (show u70 j + u71 j ≤ 2 * 2 ^ w by omega)
    have ha1 := Nat.mul_le_mul_left a1 (show u11 j ≤ 2 ^ w by omega)
    have ha3 := Nat.mul_le_mul_left a3 (show u31 j ≤ 2 ^ w by omega)
    have ha5 := Nat.mul_le_mul_left a5 (show u51 j ≤ 2 ^ w by omega)
    have ha7 := Nat.mul_le_mul_left a7 (show u71 j ≤ 2 ^ w by omega)
    have hs : b1 * (2 * 2 ^ w) + b3 * (2 * 2 ^ w) + b5 * (2 * 2 ^ w) + b7 * (2 * 2 ^ w) +
        a1 * 2 ^ w + a3 * 2 ^ w + a5 * 2 ^ w + a7 * 2 ^ w = (2 * (b1 + b3 + b5 + b7) + (a1 + a3 + a5 + a7)) * 2 ^ w := by ring
    omega
  have hfR1 : Fits W L (fun j => b1 * (u12 j + u13 j) + b3 * (u32 j + u33 j) + b5 * (u52 j + u53 j) + b7 * (u72 j + u73 j) +
      a1 * u13 j + a3 * u33 j + a5 * u53 j + a7 * u73 j) := fun j hj => by
    dsimp only; have h := hlt j hj
    have hb1 := Nat.mul_le_mul_left b1 (show u12 j + u13 j ≤ 2 * 2 ^ w by omega)
    have hb3 := Nat.mul_le_mul_left b3 (show u32 j + u33 j ≤ 2 * 2 ^ w by omega)
    have hb5 := Nat.mul_le_mul_left b5 (show u52 j + u53 j ≤ 2 * 2 ^ w by omega)
    have hb7 := Nat.mul_le_mul_left b7 (show u72 j + u73 j ≤ 2 * 2 ^ w by omega)
    have ha1 := Nat.mul_le_mul_left a1 (show u13 j ≤ 2 ^ w by omega)
    have ha3 := Nat.mul_le_mul_left a3 (show u33 j ≤ 2 ^ w by omega)
    have ha5 := Nat.mul_le_mul_left a5 (show u53 j ≤ 2 ^ w by omega)
    have ha7 := Nat.mul_le_mul_left a7 (show u73 j ≤ 2 ^ w by omega)
    have hs : b1 * (2 * 2 ^ w) + b3 * (2 * 2 ^ w) + b5 * (2 * 2 ^ w) + b7 * (2 * 2 ^ w) +
        a1 * 2 ^ w + a3 * 2 ^ w + a5 * 2 ^ w + a7 * 2 ^ w = (2 * (b1 + b3 + b5 + b7) + (a1 + a3 + a5 + a7)) * 2 ^ w := by ring
    omega
  rw [packed_and_pref_l hW hmL _ hfC0, packed_and_pref_l hW hm1L _ hfC1,
      packed_and_pref_l hW hmL _ hfR0, packed_and_pref_l hW hm1L _ hfR1]
  refine Prod.ext (pack_congr W m fun j hj => ?_) (Prod.ext (pack_congr W m1 fun j hj => ?_)
    (Prod.ext (pack_congr W m fun j hj => ?_) (pack_congr W m1 fun j hj => ?_)))
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := heq0 j hj; dsimp only [C, cnt2]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, show 2 * (2 * j) = 4 * j by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := heq1 j hj; dsimp only [C, cnt2]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, show 2 * (2 * j + 1) = 4 * j + 2 by ring, show 4 * j + 2 + 1 = 4 * j + 3 by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := heq0 j hj; dsimp only [R, cnt2, delta2]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, show 2 * (2 * j) = 4 * j by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := heq1 j hj; dsimp only [R, cnt2, delta2]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, show 2 * (2 * j + 1) = 4 * j + 2 by ring, show 4 * j + 2 + 1 = 4 * j + 3 by ring]

private theorem pairQuad3_eq {w W L m m1 a2 a4 a6 b2 b4 b6 : ℕ}
    (hW : 0 < W) (hmL : m ≤ L) (hm1L : m1 ≤ L)
    (hB : (a2 + a4 + a6) * (2 * 2 ^ w) < 2 ^ W)
    (hR : (2 * (b2 + b4 + b6) + (a2 + a4 + a6)) * 2 ^ w < 2 ^ W)
    (u20 u21 u22 u23 u40 u41 u42 u43 u60 u61 u62 u63 : ℕ → ℕ)
    (f2 f4 f6 : ℕ → ℕ)
    (hlt : ∀ j < L,
      u20 j < 2 ^ w ∧ u21 j < 2 ^ w ∧ u22 j < 2 ^ w ∧ u23 j < 2 ^ w ∧
      u40 j < 2 ^ w ∧ u41 j < 2 ^ w ∧ u42 j < 2 ^ w ∧ u43 j < 2 ^ w ∧
      u60 j < 2 ^ w ∧ u61 j < 2 ^ w ∧ u62 j < 2 ^ w ∧ u63 j < 2 ^ w)
    (heq0 : ∀ j < m, u20 j = f2 (4 * j) ∧ u21 j = f2 (4 * j + 1) ∧
                     u40 j = f4 (4 * j) ∧ u41 j = f4 (4 * j + 1) ∧
                     u60 j = f6 (4 * j) ∧ u61 j = f6 (4 * j + 1))
    (heq1 : ∀ j < m1, u22 j = f2 (4 * j + 2) ∧ u23 j = f2 (4 * j + 3) ∧
                      u42 j = f4 (4 * j + 2) ∧ u43 j = f4 (4 * j + 3) ∧
                      u62 j = f6 (4 * j + 2) ∧ u63 j = f6 (4 * j + 3)) :
    let C := fun b => a2 * cnt2 f2 b + a4 * cnt2 f4 b + a6 * cnt2 f6 b
    let R := fun b => b2 * cnt2 f2 b + b4 * cnt2 f4 b + b6 * cnt2 f6 b +
      a2 * delta2 f2 b + a4 * delta2 f4 b + a6 * delta2 f6 b
    pairQuad3 ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1) a2 a4 a6 b2 b4 b6
      (packed W L u20, packed W L u21, packed W L u22, packed W L u23)
      (packed W L u40, packed W L u41, packed W L u42, packed W L u43)
      (packed W L u60, packed W L u61, packed W L u62, packed W L u63) =
      (packed W m (fun j => C (2 * j)), packed W m1 (fun j => C (2 * j + 1)),
       packed W m (fun j => R (2 * j)), packed W m1 (fun j => R (2 * j + 1))) := by
  intro C R; unfold pairQuad3; simp only [load_eq, scale_pack, pack_add]
  have hfC0 : Fits W L (fun j => a2 * (u20 j + u21 j) + a4 * (u40 j + u41 j) + a6 * (u60 j + u61 j)) := fun j hj => by
    dsimp only; have h := hlt j hj
    have h2 := Nat.mul_le_mul_left a2 (show u20 j + u21 j ≤ 2 * 2 ^ w by omega)
    have h4 := Nat.mul_le_mul_left a4 (show u40 j + u41 j ≤ 2 * 2 ^ w by omega)
    have h6 := Nat.mul_le_mul_left a6 (show u60 j + u61 j ≤ 2 * 2 ^ w by omega)
    have hs : a2 * (2 * 2 ^ w) + a4 * (2 * 2 ^ w) + a6 * (2 * 2 ^ w) = (a2 + a4 + a6) * (2 * 2 ^ w) := by ring
    omega
  have hfC1 : Fits W L (fun j => a2 * (u22 j + u23 j) + a4 * (u42 j + u43 j) + a6 * (u62 j + u63 j)) := fun j hj => by
    dsimp only; have h := hlt j hj
    have h2 := Nat.mul_le_mul_left a2 (show u22 j + u23 j ≤ 2 * 2 ^ w by omega)
    have h4 := Nat.mul_le_mul_left a4 (show u42 j + u43 j ≤ 2 * 2 ^ w by omega)
    have h6 := Nat.mul_le_mul_left a6 (show u62 j + u63 j ≤ 2 * 2 ^ w by omega)
    have hs : a2 * (2 * 2 ^ w) + a4 * (2 * 2 ^ w) + a6 * (2 * 2 ^ w) = (a2 + a4 + a6) * (2 * 2 ^ w) := by ring
    omega
  have hfR0 : Fits W L (fun j => b2 * (u20 j + u21 j) + b4 * (u40 j + u41 j) + b6 * (u60 j + u61 j) +
      a2 * u21 j + a4 * u41 j + a6 * u61 j) := fun j hj => by
    dsimp only; have h := hlt j hj
    have hb2 := Nat.mul_le_mul_left b2 (show u20 j + u21 j ≤ 2 * 2 ^ w by omega)
    have hb4 := Nat.mul_le_mul_left b4 (show u40 j + u41 j ≤ 2 * 2 ^ w by omega)
    have hb6 := Nat.mul_le_mul_left b6 (show u60 j + u61 j ≤ 2 * 2 ^ w by omega)
    have ha2 := Nat.mul_le_mul_left a2 (show u21 j ≤ 2 ^ w by omega)
    have ha4 := Nat.mul_le_mul_left a4 (show u41 j ≤ 2 ^ w by omega)
    have ha6 := Nat.mul_le_mul_left a6 (show u61 j ≤ 2 ^ w by omega)
    have hs : b2 * (2 * 2 ^ w) + b4 * (2 * 2 ^ w) + b6 * (2 * 2 ^ w) +
        a2 * 2 ^ w + a4 * 2 ^ w + a6 * 2 ^ w = (2 * (b2 + b4 + b6) + (a2 + a4 + a6)) * 2 ^ w := by ring
    omega
  have hfR1 : Fits W L (fun j => b2 * (u22 j + u23 j) + b4 * (u42 j + u43 j) + b6 * (u62 j + u63 j) +
      a2 * u23 j + a4 * u43 j + a6 * u63 j) := fun j hj => by
    dsimp only; have h := hlt j hj
    have hb2 := Nat.mul_le_mul_left b2 (show u22 j + u23 j ≤ 2 * 2 ^ w by omega)
    have hb4 := Nat.mul_le_mul_left b4 (show u42 j + u43 j ≤ 2 * 2 ^ w by omega)
    have hb6 := Nat.mul_le_mul_left b6 (show u62 j + u63 j ≤ 2 * 2 ^ w by omega)
    have ha2 := Nat.mul_le_mul_left a2 (show u23 j ≤ 2 ^ w by omega)
    have ha4 := Nat.mul_le_mul_left a4 (show u43 j ≤ 2 ^ w by omega)
    have ha6 := Nat.mul_le_mul_left a6 (show u63 j ≤ 2 ^ w by omega)
    have hs : b2 * (2 * 2 ^ w) + b4 * (2 * 2 ^ w) + b6 * (2 * 2 ^ w) +
        a2 * 2 ^ w + a4 * 2 ^ w + a6 * 2 ^ w = (2 * (b2 + b4 + b6) + (a2 + a4 + a6)) * 2 ^ w := by ring
    omega
  rw [packed_and_pref_l hW hmL _ hfC0, packed_and_pref_l hW hm1L _ hfC1,
      packed_and_pref_l hW hmL _ hfR0, packed_and_pref_l hW hm1L _ hfR1]
  refine Prod.ext (pack_congr W m fun j hj => ?_) (Prod.ext (pack_congr W m1 fun j hj => ?_)
    (Prod.ext (pack_congr W m fun j hj => ?_) (pack_congr W m1 fun j hj => ?_)))
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := heq0 j hj; dsimp only [C, cnt2]
    rw [e1, e2, e3, e4, e5, e6, show 2 * (2 * j) = 4 * j by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := heq1 j hj; dsimp only [C, cnt2]
    rw [e1, e2, e3, e4, e5, e6, show 2 * (2 * j + 1) = 4 * j + 2 by ring, show 4 * j + 2 + 1 = 4 * j + 3 by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := heq0 j hj; dsimp only [R, cnt2, delta2]
    rw [e1, e2, e3, e4, e5, e6, show 2 * (2 * j) = 4 * j by ring]
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := heq1 j hj; dsimp only [R, cnt2, delta2]
    rw [e1, e2, e3, e4, e5, e6, show 2 * (2 * j + 1) = 4 * j + 2 by ring, show 4 * j + 2 + 1 = 4 * j + 3 by ring]

set_option maxHeartbeats 1200000 in
theorem momentPipeModWith_eq_lanes_st2 {tk : ℕ} (htk : tk < 3) (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let w := tierW tk; let W := tierModW tk; let cc := tierCC tk
    let m := tierModM tk; let m1 := tierModM1 tk; let nc14 := (cc + 16383) / 16384
    let sw := if tierStride tk = 1 then w else 2 * w
    let q128 := momentPipeFastV2With tk w nc14 (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1))
      (repeatBits (2 * w) cc ((1 <<< w) - 1)) (repeatBits 128 (cc + 1) 1) ((1 <<< (128 * cc)) - 1)
      (mkSpreadMasksL 14 sw 128) (mkFastMasksL (tierD tk) 128) x1 x2 x3 x4 x5 x6 x7
    let qMod := momentPipeModWith tk w W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
      ((1 <<< (W * tierModCnt tk 0)) - 1) ((1 <<< (W * tierModCnt tk 1)) - 1)
      (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (repeatBits W (m + 2) ((1 <<< w) - 1))
      (repeatBits W (m + 1) 1) (mkFastMasksL (tierModD tk) W) x1 x2 x3 x4 x5 x6 x7
    ∀ r < tierModS tk,
      qMod.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.1) ∧
      qMod.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.1) ∧
      qMod.2.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.1) ∧
      qMod.2.2.2.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.2) := by
  intro w W cc m m1 nc14 sw q128 qMod
  obtain ⟨hlowPL_bd, hlowNL_bd, hlowPH_bd, hlowNH_bd, htot_cap, htot_bd⟩ :=
    momentPipeMod_low_bounds (by omega : tk < 4) x1 x2 x3 x4 x5 x6 x7
  set Q := tierJ0 tk + 1; set o := tierO tk
  have hw : 17 ≤ w := by dsimp only [w]; interval_cases tk <;> decide
  have hw2 : 2 * w < 128 := by dsimp only [w]; interval_cases tk <;> decide
  have hW_pos : 0 < W := by dsimp only [W, tierModW]; interval_cases tk <;> decide
  have hQ : 7 ≤ Q := by dsimp only [Q]; interval_cases tk <;> decide
  have hko : ∀ k, 1 ≤ k → k ≤ 7 → k * o ≤ Q - k := fun k hk1 hk7 => by
    have : 7 * o ≤ Q - 7 := by dsimp only [Q, o]; interval_cases tk <;> decide
    have := Nat.mul_le_mul_right o hk7; omega
  have hst2 : tierStride tk = 2 := by interval_cases tk <;> decide
  have hst_ne : ¬ tierStride tk = 1 := by omega
  have htk_ne3 : ¬ tk = 3 := by omega
  have hsw : sw = 2 * w := by simp [sw, hst2]
  have hS2 : tierModS tk = 2 := by unfold tierModS; rw [ite_eq_right htk_ne3]
  have hnc14 : cc ≤ 2 ^ 14 * nc14 := by dsimp only [cc, nc14]; interval_cases tk <;> decide
  have h2cc4L : 2 * cc + 7 ≤ 4 * (m + 2) := by dsimp only [cc, m, tierModM, tierModS]; interval_cases tk <;> decide
  have hm1_le : m1 ≤ m := by dsimp only [m, m1, tierModM, tierModM1, tierModS]; interval_cases tk <;> decide
  have hm_cc : ∀ j < m, 4 * j + 1 < 2 * cc := fun j hj => by
    have : 2 * m ≤ cc + 1 := by dsimp only [m, cc, tierModM, tierModS]; interval_cases tk <;> decide
    omega
  have hm1_cc : ∀ j < m1, 4 * j + 3 < 2 * cc := fun j hj => by
    have : 2 * m1 ≤ cc := by dsimp only [m1, cc, tierModM1, tierModS]; interval_cases tk <;> decide
    omega
  have h8k : 8000 * 2 ^ w < 2 ^ W := by dsimp only [w, W, tierModW]; interval_cases tk <;> decide
  have h1408W : 1408 * 2 ^ w < 2 ^ tierModW tk := by dsimp only [W] at h8k; omega
  have hpow2w : 8000 * 2 ^ w < 2 ^ (2 * w) := by dsimp only [w]; interval_cases tk <;> decide
  have hsl : ∀ len off x, streamLenF w len off 0 x = packed w len (zl w off 0 x) := fun len off x => by
    unfold streamLenF; rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact streamLen_eq (by omega) len off 0 x
  have hps : ∀ Q' base x, pairStream2 w cc (repeatBits (2 * w) cc ((1 <<< w) - 1)) Q' base x =
      (packed (2 * w) cc (cnt2 (zl w (Q' - base) (base - Q') x)),
       packed (2 * w) cc (delta2 (zl w (Q' - base) (base - Q') x))) := fun Q' base x => by
    unfold pairStream2 streamLenF; simp only [load_eq]; rw [repeatBits_mask (show 0 < 2 * w by omega)]
    have hsl' : ((x >>> (w * (Q' - base))) <<< (w * (base - Q'))) &&& ((1 <<< (w * (2 * cc))) - 1) =
        packed w (2 * cc) (zl w (Q' - base) (base - Q') x) := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]; exact streamLen_eq (by omega) (2 * cc) _ _ x
    have hfg : Fits w (2 * cc) (zl w (Q' - base) (base - Q') x) := fun _ _ => zl_lt w _ _ x _
    rw [hsl',
        show packed w (2 * cc) (zl w (Q' - base) (base - Q') x) &&& mask (2 * w) cc w =
          packed (2 * w) cc (fun b => zl w (Q' - base) (base - Q') x (2 * b)) from by
          simpa [evens, Cyclo43.Words.slice] using evens_eq (by omega) _ hfg,
        show (packed w (2 * cc) (zl w (Q' - base) (base - Q') x) >>> w) &&& mask (2 * w) cc w =
          packed (2 * w) cc (fun b => zl w (Q' - base) (base - Q') x (2 * b + 1)) from by
          simpa [odds, Cyclo43.Words.slice] using odds_eq (by omega) _ hfg, pack_add]; rfl
  have hcnt_lt : ∀ Q' base x b, cnt2 (zl w (Q' - base) (base - Q') x) b < 2 * 2 ^ w := fun Q' base x b => by
    have := zl_lt w (Q' - base) (base - Q') x (2 * b); have := zl_lt w (Q' - base) (base - Q') x (2 * b + 1); unfold cnt2; omega
  have hdel_lt : ∀ Q' base x b, delta2 (zl w (Q' - base) (base - Q') x) b < 2 ^ w := fun Q' base x b =>
    zl_lt w (Q' - base) (base - Q') x (2 * b + 1)
  have hsp14 : ∀ f, Fits (2 * w) cc f →
      spreadTreeL 14 (2 * w) 128 (mkSpreadMasks 14 (2 * w) 128) nc14 nc14 (packed (2 * w) cc f) = packed 128 cc f :=
    fun f hf => spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 cc f le_rfl hnc14 hf
  have hsl4 : ∀ k x, 1 ≤ k → k ≤ 7 →
      slice4 w (repeatBits W (m + 2) ((1 <<< w) - 1)) (streamLenF w (2 * cc + k) (Q - k - k * o) 0 x) =
        (packed W (m + 2) (fun j => if 4 * j < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j) else 0),
         packed W (m + 2) (fun j => if 4 * j + 1 < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j + 1) else 0),
         packed W (m + 2) (fun j => if 4 * j + 2 < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j + 2) else 0),
         packed W (m + 2) (fun j => if 4 * j + 3 < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j + 3) else 0)) := fun k x hk1 hk7 => by
    rw [hsl (2 * cc + k) _ x]; exact slice4_packed (by omega) (by omega) _ (fun _ _ => zl_lt w _ _ x _)
  have hzl_hi : ∀ k x b, 1 ≤ k → k ≤ 7 → zl w (Q - k * o) (k * o - Q) x b = zl w (Q - k - k * o) 0 x (b + k) := fun k x b hk1 hk7 => by
    have hko' := hko k hk1 hk7
    rw [Nat.sub_eq_zero_of_le (show k * o ≤ Q by omega)]; unfold zl; simp only [Nat.sub_zero, Nat.zero_le, ite_true]; congr 1; omega
  have hzl_lo : ∀ k x b, 1 ≤ k → k ≤ 7 → zl w (Q - k - k * o) (k * o - (Q - k)) x b = zl w (Q - k - k * o) 0 x b := fun k x b hk1 hk7 => by
    rw [Nat.sub_eq_zero_of_le (hko k hk1 hk7)]
  have hg_lt : ∀ k x t, (if t < 2 * cc + k then zl w (Q - k - k * o) 0 x t else 0) < 2 ^ w := fun k x t => by
    split_ifs; exact zl_lt w _ _ x t; exact Nat.two_pow_pos w
  have h2w_W : 2 ^ w < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by dsimp only [w, W, tierModW]; omega)
  have hsh : ∀ k x (hk1 : 1 ≤ k) (hk7 : k ≤ 7),
      ∃ u0 u1 u2 u3 : ℕ → ℕ,
        (∀ j < m + 2, u0 j < 2 ^ w ∧ u1 j < 2 ^ w ∧ u2 j < 2 ^ w ∧ u3 j < 2 ^ w) ∧
        (∀ j < m, u0 j = zl w (Q - k * o) (k * o - Q) x (4 * j) ∧ u1 j = zl w (Q - k * o) (k * o - Q) x (4 * j + 1)) ∧
        (∀ j < m1, u2 j = zl w (Q - k * o) (k * o - Q) x (4 * j + 2) ∧ u3 j = zl w (Q - k * o) (k * o - Q) x (4 * j + 3)) ∧
        shiftQuad W k (slice4 w (repeatBits W (m + 2) ((1 <<< w) - 1)) (streamLenF w (2 * cc + k) (Q - k - k * o) 0 x)) =
          (packed W (m + 2) u0, packed W (m + 2) u1, packed W (m + 2) u2, packed W (m + 2) u3) := fun k x hk1 hk7 => by
    rw [hsl4 k x hk1 hk7]
    obtain ⟨u0, u1, u2, u3, hle, heq, hsq⟩ := shiftQuad_pad (W := W) (L := m + 2) (by omega) hk7
      (fun t => if t < 2 * cc + k then zl w (Q - k - k * o) 0 x t else 0) (fun t _ => (hg_lt k x t).trans h2w_W)
    refine ⟨u0, u1, u2, u3, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hsq⟩
    · obtain ⟨a, b, c, d⟩ := hle j hj
      exact ⟨lt_of_le_of_lt a (hg_lt k x _), lt_of_le_of_lt b (hg_lt k x _),
             lt_of_le_of_lt c (hg_lt k x _), lt_of_le_of_lt d (hg_lt k x _)⟩
    · have hlt := hm_cc j hj; obtain ⟨h0, h1, _, _⟩ := heq j (by omega)
      rw [h0, h1, ite_eq_left (by omega), ite_eq_left (by omega), hzl_hi k x _ hk1 hk7, hzl_hi k x _ hk1 hk7]
      exact ⟨rfl, by congr 1; omega⟩
    · have hlt := hm1_cc j hj; obtain ⟨_, _, h2, h3⟩ := heq j (by omega)
      rw [h2, h3, ite_eq_left (by omega), ite_eq_left (by omega), hzl_hi k x _ hk1 hk7, hzl_hi k x _ hk1 hk7]
      exact ⟨by congr 1; omega, by congr 1; omega⟩
  have hlo_eq0 : ∀ k x j, 1 ≤ k → k ≤ 7 → 4 * j < 2 * cc →
      (if 4 * j < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j) else 0) =
        zl w (Q - k - k * o) (k * o - (Q - k)) x (4 * j) := fun k x j hk1 hk7 hlt => by
    rw [ite_eq_left (by omega), hzl_lo k x _ hk1 hk7]
  have hlo_eq : ∀ k x j a, 1 ≤ k → k ≤ 7 → 4 * j + a < 2 * cc →
      (if 4 * j + a < 2 * cc + k then zl w (Q - k - k * o) 0 x (4 * j + a) else 0) =
        zl w (Q - k - k * o) (k * o - (Q - k)) x (4 * j + a) := fun k x j a hk1 hk7 hlt => by
    rw [ite_eq_left (by omega), hzl_lo k x _ hk1 hk7]
  dsimp only [q128, qMod]; unfold momentPipeModWith momentPipeFastV2With; dsimp only
  simp only [load_eq, loadPair_eq, loadQuad_eq, loadList_eq]
  rw [ite_eq_right hst_ne, ite_eq_right hst_ne, hsw, mkSpreadMasksL_eq]
  rw [hps (Q - 1) (1 * o) x1, hps (Q - 3) (3 * o) x3, hps (Q - 5) (5 * o) x5, hps (Q - 7) (7 * o) x7,
      hps Q (2 * o) x2, hps Q (4 * o) x4, hps Q (6 * o) x6,
      hps Q (1 * o) x1, hps Q (3 * o) x3, hps Q (5 * o) x5, hps Q (7 * o) x7,
      hps (Q - 2) (2 * o) x2, hps (Q - 4) (4 * o) x4, hps (Q - 6) (6 * o) x6]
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
  intro r hr; rw [hS2] at hr ⊢; refine ⟨?_, ?_, ?_, ?_⟩
  · let f1 := zl w (Q - 1 - 1 * o) (1 * o - (Q - 1)) x1; let f3 := zl w (Q - 3 - 3 * o) (3 * o - (Q - 3)) x3
    let f5 := zl w (Q - 5 - 5 * o) (5 * o - (Q - 5)) x5; let f7 := zl w (Q - 7 - 7 * o) (7 * o - (Q - 7)) x7
    let C := fun b => 420 * cnt2 f1 b + 140 * cnt2 f3 b + 84 * cnt2 f5 b + 60 * cnt2 f7 b
    let R := fun b => 2520 * cnt2 f1 b + 560 * cnt2 f3 b + 168 * cnt2 f5 b + 0 * cnt2 f7 b +
      420 * delta2 f1 b + 140 * delta2 f3 b + 84 * delta2 f5 b + 60 * delta2 f7 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := hcnt_lt (Q - 1) (1 * o) x1 b; have := hcnt_lt (Q - 3) (3 * o) x3 b
      have := hcnt_lt (Q - 5) (5 * o) x5 b; have := hcnt_lt (Q - 7) (7 * o) x7 b; dsimp only [C, f1, f3, f5, f7]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := hcnt_lt (Q - 1) (1 * o) x1 b; have := hcnt_lt (Q - 3) (3 * o) x3 b; have := hcnt_lt (Q - 5) (5 * o) x5 b
      have := hdel_lt (Q - 1) (1 * o) x1 b; have := hdel_lt (Q - 3) (3 * o) x3 b; have := hdel_lt (Q - 5) (5 * o) x5 b; have := hdel_lt (Q - 7) (7 * o) x7 b
      dsimp only [R, f1, f3, f5, f7]; omega
    rw [pairQuad4_eq (L := m + 2) hW_pos (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 f3 f5 f7
          (fun _ _ => ⟨hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 1 x1 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _, hg_lt 3 x3 _,
                       hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 5 x5 _, hg_lt 7 x7 _, hg_lt 7 x7 _, hg_lt 7 x7 _, hg_lt 7 x7 _⟩)
          (fun j hj => have hlt := hm_cc j hj; ⟨hlo_eq0 1 x1 j (by decide) (by decide) (by omega), hlo_eq 1 x1 j 1 (by decide) (by decide) (by omega),
            hlo_eq0 3 x3 j (by decide) (by decide) (by omega), hlo_eq 3 x3 j 1 (by decide) (by decide) (by omega),
            hlo_eq0 5 x5 j (by decide) (by decide) (by omega), hlo_eq 5 x5 j 1 (by decide) (by decide) (by omega),
            hlo_eq0 7 x7 j (by decide) (by decide) (by omega), hlo_eq 7 x7 j 1 (by decide) (by decide) (by omega)⟩)
          (fun j hj => have hlt := hm1_cc j hj; ⟨hlo_eq 1 x1 j 2 (by decide) (by decide) (by omega), hlo_eq 1 x1 j 3 (by decide) (by decide) (by omega),
            hlo_eq 3 x3 j 2 (by decide) (by decide) (by omega), hlo_eq 3 x3 j 3 (by decide) (by decide) (by omega),
            hlo_eq 5 x5 j 2 (by decide) (by decide) (by omega), hlo_eq 5 x5 j 3 (by decide) (by decide) (by omega),
            hlo_eq 7 x7 j 2 (by decide) (by decide) (by omega), hlo_eq 7 x7 j 3 (by decide) (by decide) (by omega)⟩)]
    simp only [scale_pack, pack_add]
    rw [hsp14 _ (fun b hb => (hC_bd b hb).trans_lt (by omega)),
        hsp14 _ (fun b hb => by have := hR_bd b hb; dsimp only [R, f1, f3, f5, f7] at this; rw [Nat.zero_mul, Nat.add_zero] at this; omega), scale_pack, pack_add]
    have hReq : packed 128 cc (fun b => (Q - 7) * C b + (2520 * cnt2 f1 b + 560 * cnt2 f3 b + 168 * cnt2 f5 b +
        420 * delta2 f1 b + 140 * delta2 f3 b + 84 * delta2 f5 b + 60 * delta2 f7 b)) =
        packed 128 cc (fun b => (Q - 7) * C b + R b) := pack_congr 128 cc fun b _ => by dsimp only [R]; ring
    rw [hReq]
    exact combMod2_eq_combineS htk (Q - 7) _ C R (fun b hb => (hC_bd b hb).trans_lt h1408W)
      (by have := htot_bd (Q - 7) C R (by omega) hC_bd hR_bd; rw [hst2] at this; exact (Nat.add_le_add hlowPL_bd this).trans_lt htot_cap) r hr
  · let f2 := zl w (Q - 2 * o) (2 * o - Q) x2; let f4 := zl w (Q - 4 * o) (4 * o - Q) x4; let f6 := zl w (Q - 6 * o) (6 * o - Q) x6
    let C := fun b => 210 * cnt2 f2 b + 105 * cnt2 f4 b + 70 * cnt2 f6 b
    let R := fun b => 420 * cnt2 f2 b + 420 * cnt2 f4 b + 420 * cnt2 f6 b +
      210 * delta2 f2 b + 105 * delta2 f4 b + 70 * delta2 f6 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := hcnt_lt Q (2 * o) x2 b; have := hcnt_lt Q (4 * o) x4 b; have := hcnt_lt Q (6 * o) x6 b; dsimp only [C, f2, f4, f6]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := hcnt_lt Q (2 * o) x2 b; have := hcnt_lt Q (4 * o) x4 b; have := hcnt_lt Q (6 * o) x6 b
      have := hdel_lt Q (2 * o) x2 b; have := hdel_lt Q (4 * o) x4 b; have := hdel_lt Q (6 * o) x6 b; dsimp only [R, f2, f4, f6]; omega
    rw [pairQuad3_eq (L := m + 2) hW_pos (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ f2 f4 f6
          (fun j hj => ⟨(hl2 j hj).1, (hl2 j hj).2.1, (hl2 j hj).2.2.1, (hl2 j hj).2.2.2,
                        (hl4 j hj).1, (hl4 j hj).2.1, (hl4 j hj).2.2.1, (hl4 j hj).2.2.2,
                        (hl6 j hj).1, (hl6 j hj).2.1, (hl6 j hj).2.2.1, (hl6 j hj).2.2.2⟩)
          (fun j hj => ⟨(he20 j hj).1, (he20 j hj).2, (he40 j hj).1, (he40 j hj).2, (he60 j hj).1, (he60 j hj).2⟩)
          (fun j hj => ⟨(he21 j hj).1, (he21 j hj).2, (he41 j hj).1, (he41 j hj).2, (he61 j hj).1, (he61 j hj).2⟩)]
    have hR2w : 420 * (packed (2 * w) cc (cnt2 f2) + packed (2 * w) cc (cnt2 f4) + packed (2 * w) cc (cnt2 f6)) +
        210 * packed (2 * w) cc (delta2 f2) + 105 * packed (2 * w) cc (delta2 f4) + 70 * packed (2 * w) cc (delta2 f6) =
        packed (2 * w) cc R := by rw [Nat.mul_add, Nat.mul_add]; simp only [scale_pack, pack_add]; rfl
    rw [hR2w]; simp only [scale_pack, pack_add]
    rw [hsp14 _ (fun b hb => (hC_bd b hb).trans_lt (by omega)), hsp14 _ (fun b hb => (hR_bd b hb).trans_lt hpow2w),
        scale_pack, pack_add]
    exact combMod2_eq_combineS htk Q _ C R (fun b hb => (hC_bd b hb).trans_lt h1408W)
      (by have := htot_bd Q C R le_rfl hC_bd hR_bd; rw [hst2] at this; exact (Nat.add_le_add hlowNL_bd this).trans_lt htot_cap) r hr
  · let f1 := zl w (Q - 1 * o) (1 * o - Q) x1; let f3 := zl w (Q - 3 * o) (3 * o - Q) x3
    let f5 := zl w (Q - 5 * o) (5 * o - Q) x5; let f7 := zl w (Q - 7 * o) (7 * o - Q) x7
    let C := fun b => 420 * cnt2 f1 b + 140 * cnt2 f3 b + 84 * cnt2 f5 b + 60 * cnt2 f7 b
    let R := fun b => 420 * cnt2 f1 b + 420 * cnt2 f3 b + 420 * cnt2 f5 b + 420 * cnt2 f7 b +
      420 * delta2 f1 b + 140 * delta2 f3 b + 84 * delta2 f5 b + 60 * delta2 f7 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := hcnt_lt Q (1 * o) x1 b; have := hcnt_lt Q (3 * o) x3 b
      have := hcnt_lt Q (5 * o) x5 b; have := hcnt_lt Q (7 * o) x7 b; dsimp only [C, f1, f3, f5, f7]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := hcnt_lt Q (1 * o) x1 b; have := hcnt_lt Q (3 * o) x3 b; have := hcnt_lt Q (5 * o) x5 b; have := hcnt_lt Q (7 * o) x7 b
      have := hdel_lt Q (1 * o) x1 b; have := hdel_lt Q (3 * o) x3 b; have := hdel_lt Q (5 * o) x5 b; have := hdel_lt Q (7 * o) x7 b
      dsimp only [R, f1, f3, f5, f7]; omega
    rw [pairQuad4_eq (L := m + 2) hW_pos (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 f3 f5 f7
          (fun j hj => ⟨(hl1 j hj).1, (hl1 j hj).2.1, (hl1 j hj).2.2.1, (hl1 j hj).2.2.2,
                        (hl3 j hj).1, (hl3 j hj).2.1, (hl3 j hj).2.2.1, (hl3 j hj).2.2.2,
                        (hl5 j hj).1, (hl5 j hj).2.1, (hl5 j hj).2.2.1, (hl5 j hj).2.2.2,
                        (hl7 j hj).1, (hl7 j hj).2.1, (hl7 j hj).2.2.1, (hl7 j hj).2.2.2⟩)
          (fun j hj => ⟨(he10 j hj).1, (he10 j hj).2, (he30 j hj).1, (he30 j hj).2, (he50 j hj).1, (he50 j hj).2, (he70 j hj).1, (he70 j hj).2⟩)
          (fun j hj => ⟨(he11 j hj).1, (he11 j hj).2, (he31 j hj).1, (he31 j hj).2, (he51 j hj).1, (he51 j hj).2, (he71 j hj).1, (he71 j hj).2⟩)]
    have hR2w : 420 * (packed (2 * w) cc (cnt2 f1) + packed (2 * w) cc (cnt2 f3) + packed (2 * w) cc (cnt2 f5) + packed (2 * w) cc (cnt2 f7)) +
        420 * packed (2 * w) cc (delta2 f1) + 140 * packed (2 * w) cc (delta2 f3) + 84 * packed (2 * w) cc (delta2 f5) + 60 * packed (2 * w) cc (delta2 f7) =
        packed (2 * w) cc R := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; simp only [scale_pack, pack_add]; rfl
    rw [hR2w]; simp only [scale_pack, pack_add]
    rw [hsp14 _ (fun b hb => (hC_bd b hb).trans_lt (by omega)), hsp14 _ (fun b hb => (hR_bd b hb).trans_lt hpow2w),
        scale_pack, pack_add]
    exact combMod2_eq_combineS htk Q _ C R (fun b hb => (hC_bd b hb).trans_lt h1408W)
      (by have := htot_bd Q C R le_rfl hC_bd hR_bd; rw [hst2] at this; exact (Nat.add_le_add hlowPH_bd this).trans_lt htot_cap) r hr
  · let f2 := zl w (Q - 2 - 2 * o) (2 * o - (Q - 2)) x2; let f4 := zl w (Q - 4 - 4 * o) (4 * o - (Q - 4)) x4
    let f6 := zl w (Q - 6 - 6 * o) (6 * o - (Q - 6)) x6
    let C := fun b => 210 * cnt2 f2 b + 105 * cnt2 f4 b + 70 * cnt2 f6 b
    let R := fun b => 840 * cnt2 f2 b + 210 * cnt2 f4 b + 0 * cnt2 f6 b +
      210 * delta2 f2 b + 105 * delta2 f4 b + 70 * delta2 f6 b
    have hC_bd : ∀ b < cc, C b ≤ 1408 * 2 ^ w := fun b _ => by
      have := hcnt_lt (Q - 2) (2 * o) x2 b; have := hcnt_lt (Q - 4) (4 * o) x4 b; have := hcnt_lt (Q - 6) (6 * o) x6 b; dsimp only [C, f2, f4, f6]; omega
    have hR_bd : ∀ b < cc, R b ≤ 8000 * 2 ^ w := fun b _ => by
      have := hcnt_lt (Q - 2) (2 * o) x2 b; have := hcnt_lt (Q - 4) (4 * o) x4 b
      have := hdel_lt (Q - 2) (2 * o) x2 b; have := hdel_lt (Q - 4) (4 * o) x4 b; have := hdel_lt (Q - 6) (6 * o) x6 b; dsimp only [R, f2, f4, f6]; omega
    rw [pairQuad3_eq (L := m + 2) hW_pos (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ f2 f4 f6
          (fun _ _ => ⟨hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 2 x2 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _, hg_lt 4 x4 _,
                       hg_lt 6 x6 _, hg_lt 6 x6 _, hg_lt 6 x6 _, hg_lt 6 x6 _⟩)
          (fun j hj => have hlt := hm_cc j hj; ⟨hlo_eq0 2 x2 j (by decide) (by decide) (by omega), hlo_eq 2 x2 j 1 (by decide) (by decide) (by omega),
            hlo_eq0 4 x4 j (by decide) (by decide) (by omega), hlo_eq 4 x4 j 1 (by decide) (by decide) (by omega),
            hlo_eq0 6 x6 j (by decide) (by decide) (by omega), hlo_eq 6 x6 j 1 (by decide) (by decide) (by omega)⟩)
          (fun j hj => have hlt := hm1_cc j hj; ⟨hlo_eq 2 x2 j 2 (by decide) (by decide) (by omega), hlo_eq 2 x2 j 3 (by decide) (by decide) (by omega),
            hlo_eq 4 x4 j 2 (by decide) (by decide) (by omega), hlo_eq 4 x4 j 3 (by decide) (by decide) (by omega),
            hlo_eq 6 x6 j 2 (by decide) (by decide) (by omega), hlo_eq 6 x6 j 3 (by decide) (by decide) (by omega)⟩)]
    simp only [scale_pack, pack_add]
    rw [hsp14 _ (fun b hb => (hC_bd b hb).trans_lt (by omega)),
        hsp14 _ (fun b hb => by have := hR_bd b hb; dsimp only [R, f2, f4, f6] at this; rw [Nat.zero_mul, Nat.add_zero] at this; omega), scale_pack, pack_add]
    have hReq : packed 128 cc (fun b => (Q - 6) * C b + (840 * cnt2 f2 b + 210 * cnt2 f4 b +
        210 * delta2 f2 b + 105 * delta2 f4 b + 70 * delta2 f6 b)) =
        packed 128 cc (fun b => (Q - 6) * C b + R b) := pack_congr 128 cc fun b _ => by dsimp only [R]; ring
    rw [hReq]
    exact combMod2_eq_combineS htk (Q - 6) _ C R (fun b hb => (hC_bd b hb).trans_lt h1408W)
      (by have := htot_bd (Q - 6) C R (by omega) hC_bd hR_bd; rw [hst2] at this; exact (Nat.add_le_add hlowNH_bd this).trans_lt htot_cap) r hr

theorem momentPipeModWith_eq_lanes {tk : ℕ} (htk : tk < 4) (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let w := tierW tk; let W := tierModW tk; let cc := tierCC tk
    let m := tierModM tk; let m1 := tierModM1 tk; let nc14 := (cc + 16383) / 16384
    let sw := if tierStride tk = 1 then w else 2 * w
    let q128 := momentPipeFastV2With tk w nc14 (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1))
      (repeatBits (2 * w) cc ((1 <<< w) - 1)) (repeatBits 128 (cc + 1) 1) ((1 <<< (128 * cc)) - 1)
      (mkSpreadMasksL 14 sw 128) (mkFastMasksL (tierD tk) 128) x1 x2 x3 x4 x5 x6 x7
    let qMod := momentPipeModWith tk w W m ((1 <<< (W * m)) - 1) ((1 <<< (W * m1)) - 1)
      ((1 <<< (W * tierModCnt tk 0)) - 1) ((1 <<< (W * tierModCnt tk 1)) - 1)
      (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (repeatBits W (m + 2) ((1 <<< w) - 1))
      (repeatBits W (m + 1) 1) (mkFastMasksL (tierModD tk) W) x1 x2 x3 x4 x5 x6 x7
    ∀ r < tierModS tk,
      qMod.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.1) ∧
      qMod.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.1) ∧
      qMod.2.2.1.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.1) ∧
      qMod.2.2.2.getD r 0 = packed W (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.2) := by
  by_cases h3 : tk = 3
  · subst h3; exact momentPipeModWith_eq_lanes_st1 x1 x2 x3 x4 x5 x6 x7
  · exact momentPipeModWith_eq_lanes_st2 (by omega) x1 x2 x3 x4 x5 x6 x7

def compactTreeL (g w1 w2 : ℕ) (cm : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then applyCompactL cm x
    else
      let mid := nc / 2; let blk := 1 <<< g
      load (x &&& ((1 <<< (w1 * blk * mid)) - 1)) fun xL =>
      load (x >>> (w1 * blk * mid)) fun xR =>
      load (compactTreeL g w1 w2 cm fuel mid xL) fun yL =>
      load (compactTreeL g w1 w2 cm fuel (nc - mid) xR) fun yR =>
        yL + (yR <<< (w2 * blk * mid))

theorem compactTreeL_eq (g : ℕ) {w1 w2 : ℕ} (hw2 : 0 < w2) (hw : w2 ≤ w1) :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 2 ^ g * nc → Fits w2 len f →
      compactTreeL g w1 w2 (mkCompactMasksL g w1 w2) fuel nc (packed w1 len f) = packed w2 len f
  | 0, nc, len, _, hnf, hln, _ => by
    have h0 : nc = 0 := by omega
    subst h0; have hl0 : len = 0 := by omega
    subst hl0; simp [compactTreeL, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit => by
    have hw1 : 0 < w1 := by omega
    have hfit1 : Fits w1 len f := fun i hi => (hfit i hi).trans_le (Nat.pow_le_pow_right (by decide) hw)
    unfold compactTreeL
    by_cases h0 : nc = 0
    · subst h0; have hl0 : len = 0 := by omega
      subst hl0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1; rw [ite_eq_left rfl, applyCompactL_eq, mkCompactMasksL_eq]
        have hlen_le : len ≤ 2 ^ g := by rw [Nat.mul_one] at hln; exact hln
        rw [packed_pad_zero w1 len (2 ^ g) hlen_le f, packed_pad_zero w2 len (2 ^ g) hlen_le f]
        exact applyCompactMasks_eq g w1 w2 hw2 hw _ fun i _ => by split_ifs with h; exact hfit i h; exact Nat.two_pow_pos w2
      · rw [ite_eq_right h1, load_eq, load_eq, load_eq, load_eq, show (1 <<< g) = 2 ^ g by rw [Nat.one_shiftLeft]]
        set mid := nc / 2; set blk := 2 ^ g
        have hblk : 0 < blk := Nat.two_pow_pos g
        have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
        have hmlt : mid < nc := Nat.div_lt_self (by omega) (by decide)
        by_cases hle : blk * mid ≤ len
        · have hlo : packed w1 len f &&& ((1 <<< (w1 * blk * mid)) - 1) = packed w1 (blk * mid) f := by
            rw [Nat.mul_assoc]; exact packed_and_pref_l hw1 hle f hfit1
          have hhi : packed w1 len f >>> (w1 * blk * mid) = packed w1 (len - blk * mid) (fun i => f (blk * mid + i)) := by
            have h1' := packed_shr_k (w := w1) (k := blk * mid) (n := len - blk * mid) f (by rw [Nat.add_sub_of_le hle]; exact hfit1)
            rw [Nat.add_sub_of_le hle, ← Nat.mul_assoc] at h1'; exact h1'
          have hln' : len ≤ blk * nc := hln
          rw [hlo, hhi,
            compactTreeL_eq g hw2 hw fuel mid (blk * mid) f (by omega) le_rfl (fun i hi => hfit i (by omega)),
            compactTreeL_eq g hw2 hw fuel (nc - mid) (len - blk * mid) (fun i => f (blk * mid + i)) (by omega)
              (by change len - blk * mid ≤ blk * (nc - mid); rw [Nat.mul_sub_left_distrib]; omega) (fun i hi => hfit (blk * mid + i) (by omega))]
          rw [Nat.shiftLeft_eq, Nat.mul_assoc w2 blk mid, pow_mul]
          have hsp := Cyclo43.Words.split (2 ^ w2) (blk * mid) (len - blk * mid) f
          rw [Nat.add_sub_of_le hle] at hsp; unfold packed; rw [hsp]; ring
        · have hlt : len < blk * mid := by omega
          have hlo : packed w1 len f &&& ((1 <<< (w1 * blk * mid)) - 1) = packed w1 len f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
            have hlt1 := packed_lt w1 len f hfit1
            exact hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left w1 hlt.le))
          have hhi : packed w1 len f >>> (w1 * blk * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
            have hlt1 := packed_lt w1 len f hfit1
            exact hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left w1 hlt.le))
          have hz : packed w1 0 (fun _ => 0) = 0 := by simp [packed, word]
          rw [hlo, hhi, ← hz,
            compactTreeL_eq g hw2 hw fuel mid len f (by omega) hlt.le hfit,
            compactTreeL_eq g hw2 hw fuel (nc - mid) 0 (fun _ => 0) (by omega) (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))]
          simp [packed, word]

def subLensModGo (S r off : ℕ) : List ℕ → List ℕ
  | [] => []
  | len :: rest => ((off + len + S - 1 - r) / S - (off + S - 1 - r) / S) :: subLensModGo S r (off + len) rest

def subLensMod (tk r : ℕ) : List ℕ := subLensModGo (tierModS tk) r 0 (tierLens tk)

private theorem subLensModGo_len (S r : ℕ) : ∀ off lens, (subLensModGo S r off lens).length = lens.length
  | _, [] => rfl
  | off, len :: rest => by simp [subLensModGo, subLensModGo_len S r (off + len) rest]

private theorem subLensModGo_sum {S r : ℕ} (hS : 0 < S) (hr : r < S) :
    ∀ off lens, (subLensModGo S r off lens).sum = (off + lens.sum + S - 1 - r) / S - (off + S - 1 - r) / S
  | _, [] => by simp [subLensModGo]
  | off, len :: rest => by
    simp only [subLensModGo, List.sum_cons, subLensModGo_sum hS hr (off + len) rest]
    have h1 : (off + S - 1 - r) / S ≤ (off + len + S - 1 - r) / S := Nat.div_le_div_right (by omega)
    have h2 : (off + len + S - 1 - r) / S ≤ (off + len + rest.sum + S - 1 - r) / S := Nat.div_le_div_right (by omega)
    rw [show off + (len + rest.sum) + S - 1 - r = off + len + rest.sum + S - 1 - r by omega]; omega

private theorem bandOf_subLensModGo {S r : ℕ} (hS : 0 < S) (hr : r < S) :
    ∀ off lens j, off ≤ S * ((off + S - 1 - r) / S) + r →
      bandOf (subLensModGo S r off lens) j = bandOf lens (S * ((off + S - 1 - r) / S + j) + r - off)
  | _, [], _, _ => rfl
  | off, len :: rest, j, hoff => by
    set q0 := (off + S - 1 - r) / S; set q1 := (off + len + S - 1 - r) / S
    have hq0_le : q0 ≤ q1 := Nat.div_le_div_right (by omega)
    have hq1_ge : off + len ≤ S * q1 + r := by
      have hdm : S * q1 + (off + len + S - 1 - r) % S = off + len + S - 1 - r := Nat.div_add_mod _ S
      have hml := Nat.mod_lt (off + len + S - 1 - r) hS; omega
    have hiff : j < q1 - q0 ↔ S * (q0 + j) + r - off < len := by
      constructor
      · intro hj
        have hlt : q0 + j + 1 ≤ q1 := by omega
        have hmul := Nat.mul_le_mul_left S hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hdm : S * q1 ≤ off + len + S - 1 - r := by
          have := Nat.div_mul_le_self (off + len + S - 1 - r) S; rw [Nat.mul_comm] at this; exact this
        have hq0j : S * q0 ≤ S * (q0 + j) := Nat.mul_le_mul_left S (Nat.le_add_right q0 j)
        omega
      · intro hlt
        have hle : S * (q0 + j + 1) ≤ off + len + S - 1 - r := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hdiv : q0 + j + 1 ≤ q1 := (Nat.le_div_iff_mul_le hS).mpr (Nat.mul_comm (q0 + j + 1) S ▸ hle)
        omega
    unfold subLensModGo bandOf
    by_cases hj : j < q1 - q0
    · rw [ite_eq_left hj, ite_eq_left (hiff.mp hj)]
    · rw [ite_eq_right hj, ite_eq_right (fun h => hj (hiff.mpr h))]
      rw [bandOf_subLensModGo hS hr (off + len) rest (j - (q1 - q0)) hq1_ge]
      congr 2; have h1 : q1 + (j - (q1 - q0)) = q0 + j := by omega
      rw [h1]; omega

private theorem bandOf_subLensMod {tk r : ℕ} (_htk : tk < 4) (hr : r < tierModS tk) (j : ℕ) :
    bandOf (subLensMod tk r) j = bandOf (tierLens tk) (tierModS tk * j + r) := by
  have hS : 0 < tierModS tk := by unfold tierModS; split_ifs <;> decide
  have hq0 : (0 + tierModS tk - 1 - r) / tierModS tk = 0 := Nat.div_eq_of_lt (by omega)
  have h := bandOf_subLensModGo hS hr 0 (tierLens tk) j (Nat.zero_le _)
  unfold subLensMod; rw [h, hq0, Nat.zero_add, Nat.sub_zero]

def computeWbsMod (tk sw : ℕ) : List (List ℕ) :=
  let S := tierModS tk; let W := tierModW tk; let w1 := 128 * S
  let cnt0 := tierModCnt tk 0; let nc := (cnt0 + 16383) / 16384
  load sw fun sw =>
  load (repeatBits w1 cnt0 ((1 <<< 24) - 1)) fun mStride =>
  loadTripleList (mkCompactMasksL 14 w1 W) fun cm =>
    (List.range S).map fun r =>
      load ((sw >>> (128 * r)) &&& mStride) fun masked =>
      load (compactTreeL 14 w1 W cm nc nc masked) fun comp =>
        sliceBands W comp 0 (subLensMod tk r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbsMod0 : CacheVal (computeWbsMod 0 cSqrt524k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbsMod1 : CacheVal (computeWbsMod 1 cSqrt262k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbsMod2 : CacheVal (computeWbsMod 2 cSqrt131k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbsMod3 : CacheVal (computeWbsMod 3 cSqrt65k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl

noncomputable def wbsModValOf : ℕ → List (List ℕ)
  | 0 => cWbsMod0.val
  | 1 => cWbsMod1.val
  | 2 => cWbsMod2.val
  | _ => cWbsMod3.val

private theorem packed_group2 {w L : ℕ} (g : ℕ → ℕ) :
    packed w (2 * L) g = packed (2 * w) L (fun j => g (2 * j) + g (2 * j + 1) * 2 ^ w) := by
  induction L with
  | zero => simp [packed, word]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    unfold packed word at ih ⊢
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : (2 ^ (2 * w)) ^ k = (2 ^ w) ^ (2 * k) := by rw [← pow_mul, ← pow_mul]; ring_nf
    rw [hp, pow_succ]; ring

private theorem packed_group4_r {w L : ℕ} (g : ℕ → ℕ) :
    packed w (4 * L) g =
      packed (4 * w) L (fun j => g (4 * j) + g (4 * j + 1) * 2 ^ w + g (4 * j + 2) * 2 ^ (2 * w) + g (4 * j + 3) * 2 ^ (3 * w)) := by
  induction L with
  | zero => simp [packed, word]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by ring
    unfold packed word at ih ⊢
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hp : (2 ^ (4 * w)) ^ k = (2 ^ w) ^ (4 * k) := by rw [← pow_mul, ← pow_mul]; ring_nf
    have h1 : (2 ^ w) ^ (4 * k + 1) = (2 ^ w) ^ (4 * k) * 2 ^ w := by rw [pow_succ]
    have h2 : (2 ^ w) ^ (4 * k + 2) = (2 ^ w) ^ (4 * k) * 2 ^ (2 * w) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have h3 : (2 ^ w) ^ (4 * k + 3) = (2 ^ w) ^ (4 * k) * 2 ^ (3 * w) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hp, show 4 * k + 1 + 1 = 4 * k + 2 by ring, show 4 * k + 2 + 1 = 4 * k + 3 by ring, h1, h2, h3]; ring

private theorem stitchBands_sliceBands {nodeW N : ℕ} (hw : 0 < nodeW) (W : ℕ → ℕ) (fit : Fits nodeW N W) :
    ∀ (lens ths : List ℕ) (off : ℕ), off + lens.sum ≤ N → ths.length = lens.length →
      stitchBands nodeW lens (sliceBands nodeW (packed nodeW N W) off lens) ths =
        packed nodeW lens.sum (fun i => ths.getD (bandOf lens i) 0 * W (off + i))
  | [], [], _, _, _ => by simp [stitchBands, packed, word]
  | len :: rest, th :: ths, off, hbd, hth => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hth
    simp only [List.sum_cons] at hbd ⊢
    unfold sliceBands stitchBands
    rw [packed_slice_range hw (by omega) W fit,
        stitchBands_sliceBands hw W fit rest ths (off + len) (by omega) hth,
        scale_pack, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ nodeW) ^ len)]
    have hsp := Cyclo43.Words.split (2 ^ nodeW) len rest.sum (fun i => (th :: ths).getD (bandOf (len :: rest) i) 0 * W (off + i))
    unfold packed; rw [hsp]; congr 1
    · exact pack_congr nodeW len fun j hj => by simp [bandOf, hj, List.getD]
    · congr 1; exact pack_congr nodeW rest.sum fun j _ => by
        dsimp only [bandOf]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]
        simp only [List.getD, Nat.add_comm 1, List.getElem?_cons_succ]

theorem stitchWbsMod_eq {tk : ℕ} (htk : tk < 4) {thetas : List ℕ}
    (hth : thetas.length = (tierLens tk).length) (r : ℕ) (hr : r < tierModS tk) :
    stitchBandsF (tierModW tk) (subLensMod tk r) ((wbsModValOf tk).getD r []) thetas =
      packed (tierModW tk) (tierModCnt tk r)
        (fun j => thetas.getD (bandOf (tierLens tk) (tierModS tk * j + r)) 0 * sqrtFn tk (tierModS tk * j + r)) := by
  have hwbs_eq : wbsModValOf tk = computeWbsMod tk (sqrtValOf tk) := by
    interval_cases tk
    · exact cWbsMod0.eq
    · exact cWbsMod1.eq
    · exact cWbsMod2.eq
    · exact cWbsMod3.eq
  have hS_pos : 0 < tierModS tk := by unfold tierModS; split_ifs <;> decide
  have hW_pos : 0 < tierModW tk := by unfold tierModW; interval_cases tk <;> decide
  have hW_le : tierModW tk ≤ 128 * tierModS tk := by unfold tierModW tierModS; interval_cases tk <;> decide
  have hnc : tierModCnt tk r ≤ 2 ^ 14 * ((tierModCnt tk 0 + 16383) / 16384) := by
    have hle : tierModCnt tk r ≤ tierModCnt tk 0 := Nat.div_le_div_right (by omega)
    have h0 : tierModCnt tk 0 ≤ 2 ^ 14 * ((tierModCnt tk 0 + 16383) / 16384) := by
      unfold tierModCnt tierModS tierNC; interval_cases tk <;> decide
    exact hle.trans h0
  have hsq_lt24 : ∀ i < tierNC tk, sqrtFn tk i < 2 ^ 24 := fun i hi =>
    (sqrtFn_le_cap htk (by unfold tierNC at hi; omega)).trans_lt (by decide)
  have hsq_ltW : ∀ i < tierNC tk, sqrtFn tk i < 2 ^ tierModW tk := fun i hi =>
    (hsq_lt24 i hi).trans (Nat.pow_lt_pow_right (by decide) (by unfold tierModW; interval_cases tk <;> decide))
  set S := tierModS tk; set W := tierModW tk; set cnt0 := tierModCnt tk 0
  let g0 : ℕ → ℕ := fun t => if t < tierNC tk then sqrtFn tk t else 0
  have hg0_24 : ∀ t, g0 t < 2 ^ 24 := fun t => by dsimp only [g0]; split_ifs with h; exact hsq_lt24 t h; decide
  have hNC_le : tierNC tk ≤ S * cnt0 := by
    dsimp only [S, cnt0, tierModCnt, tierModS, tierNC]; interval_cases tk <;> decide
  have hmask : (sqrtValOf tk >>> (128 * r)) &&& repeatBits (128 * S) cnt0 ((1 <<< 24) - 1) =
      packed (128 * S) (tierModCnt tk r) (fun j => sqrtFn tk (S * j + r)) := by
    rw [sqrtW_eq tk htk, repeatBits_mask (by omega : 0 < 128 * S), packed_pad_zero 128 (tierNC tk) (S * cnt0) hNC_le]
    have hpad_cnt : packed (128 * S) cnt0 (fun j => g0 (S * j + r)) =
        packed (128 * S) (tierModCnt tk r) (fun j => sqrtFn tk (S * j + r)) := by
      rw [packed_pad_zero (128 * S) (tierModCnt tk r) cnt0 (Nat.div_le_div_right (by omega))]
      refine pack_congr (128 * S) cnt0 fun j _ => ?_
      dsimp only [g0]
      by_cases hlt : S * j + r < tierNC tk
      · have hj : j < tierModCnt tk r := by
          change j + 1 ≤ (tierNC tk + S - 1 - r) / S
          have h1 : (j + 1) * S ≤ tierNC tk + S - 1 - r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j S]; omega
          exact (Nat.le_div_iff_mul_le hS_pos).mpr h1
        rw [ite_eq_left hlt, ite_eq_left hj]
      · have hj : ¬ j < tierModCnt tk r := by
          intro h; have h1 : (j + 1) * S ≤ tierNC tk + S - 1 - r := (Nat.le_div_iff_mul_le hS_pos).mp h
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j S] at h1; omega
        rw [ite_eq_right hlt, ite_eq_right hj]
    rw [← hpad_cnt]
    by_cases htk3 : tk = 3
    · subst htk3
      have hS4 : S = 4 := rfl
      rw [hS4, packed_group4_r]
      have hfit4 : Fits (4 * 128) cnt0 (fun j => g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128)) :=
        fun j _ => by
          dsimp only
          have ha : g0 (4 * j) < 2 ^ 128 := (hg0_24 _).trans (by decide)
          have hb : g0 (4 * j + 1) < 2 ^ 128 := (hg0_24 _).trans (by decide)
          have hc : g0 (4 * j + 2) < 2 ^ 128 := (hg0_24 _).trans (by decide)
          have hd : g0 (4 * j + 3) < 2 ^ 128 := (hg0_24 _).trans (by decide)
          have h1 : g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 < 2 ^ (2 * 128) := by
            have := Nat.mul_le_mul_right (2 ^ 128) hb; rw [Nat.succ_mul] at this
            have hp : 2 ^ (2 * 128) = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
            omega
          have h2 : g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) < 2 ^ (3 * 128) := by
            have := Nat.mul_le_mul_right (2 ^ (2 * 128)) hc; rw [Nat.succ_mul] at this
            have hp : 2 ^ (3 * 128) = 2 ^ 128 * 2 ^ (2 * 128) := by rw [← pow_add]
            omega
          have := Nat.mul_le_mul_right (2 ^ (3 * 128)) hd; rw [Nat.succ_mul] at this
          have hp : 2 ^ (4 * 128) = 2 ^ 128 * 2 ^ (3 * 128) := by rw [← pow_add]
          omega
      rw [show 128 * 4 = 4 * 128 by decide]
      change Cyclo43.Words.slice (4 * 128) cnt0 (128 * r) 24 _ = _
      rw [slice_eq (by decide) (128 * r) 24 _ hfit4 (by dsimp only [S] at hr; omega)]
      refine pack_congr (4 * 128) cnt0 fun j _ => ?_
      have p128 : (0 : ℕ) < 2 ^ 128 := by decide
      have ha : g0 (4 * j) < 2 ^ 128 := (hg0_24 _).trans (by decide)
      have hb : g0 (4 * j + 1) < 2 ^ 128 := (hg0_24 _).trans (by decide)
      have hc : g0 (4 * j + 2) < 2 ^ 128 := (hg0_24 _).trans (by decide)
      have hsr : ∀ s < 4, (g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128)) >>> (128 * s) % 2 ^ 24 =
          if s = 0 then g0 (4 * j) else if s = 1 then g0 (4 * j + 1) else if s = 2 then g0 (4 * j + 2) else g0 (4 * j + 3) := by
        intro s hs
        have hp2 : 2 ^ (2 * 128) = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
        have hp3 : 2 ^ (3 * 128) = 2 ^ 128 * 2 ^ (2 * 128) := by rw [← pow_add]
        have h0 : g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128) =
            g0 (4 * j) + (g0 (4 * j + 1) + g0 (4 * j + 2) * 2 ^ 128 + g0 (4 * j + 3) * 2 ^ (2 * 128)) * 2 ^ 128 := by
          rw [hp3, hp2]; ring
        have hd1 : (g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128)) >>> 128 =
            g0 (4 * j + 1) + (g0 (4 * j + 2) + g0 (4 * j + 3) * 2 ^ 128) * 2 ^ 128 := by
          rw [Nat.shiftRight_eq_div_pow, h0, Nat.add_mul_div_right _ _ p128, Nat.div_eq_of_lt ha, Nat.zero_add, hp2]; ring
        have hd2 : (g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128)) >>> 256 =
            g0 (4 * j + 2) + g0 (4 * j + 3) * 2 ^ 128 := by
          rw [show (256 : ℕ) = 128 + 128 by decide, Nat.shiftRight_add, hd1, Nat.shiftRight_eq_div_pow,
              Nat.add_mul_div_right _ _ p128, Nat.div_eq_of_lt hb, Nat.zero_add]
        have hd3 : (g0 (4 * j) + g0 (4 * j + 1) * 2 ^ 128 + g0 (4 * j + 2) * 2 ^ (2 * 128) + g0 (4 * j + 3) * 2 ^ (3 * 128)) >>> 384 =
            g0 (4 * j + 3) := by
          rw [show (384 : ℕ) = 256 + 128 by decide, Nat.shiftRight_add, hd2, Nat.shiftRight_eq_div_pow,
              Nat.add_mul_div_right _ _ p128, Nat.div_eq_of_lt hc, Nat.zero_add]
        have h24_128 : 2 ^ 128 = 2 ^ 104 * 2 ^ 24 := by rw [← pow_add]
        by_cases h0s : s = 0
        · subst h0s; simp only [Nat.mul_zero, Nat.shiftRight_zero, ite_true]
          rw [h0, h24_128, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg0_24 _)]
        · by_cases h1s : s = 1
          · subst h1s; simp only [Nat.mul_one, h0s, ite_false, ite_true]
            rw [hd1, h24_128, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg0_24 _)]
          · by_cases h2s : s = 2
            · subst h2s; simp only [show 128 * 2 = 256 by decide, h0s, h1s, ite_false, ite_true]
              rw [hd2, h24_128, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg0_24 _)]
            · have h3s : s = 3 := by omega
              subst h3s; simp only [show 128 * 3 = 384 by decide, h0s, h1s, h2s, ite_false]
              rw [hd3, Nat.mod_eq_of_lt (hg0_24 _)]
      have hr4 : r < 4 := by change r < S at hr; rw [hS4] at hr; exact hr
      have hsr' := hsr r hr4
      interval_cases r <;> simpa using hsr'
    · have hS2 : S = 2 := by dsimp only [S, tierModS]; rw [ite_eq_right htk3]
      rw [hS2, packed_group2]
      have hfit2 : Fits (2 * 128) cnt0 (fun j => g0 (2 * j) + g0 (2 * j + 1) * 2 ^ 128) := fun j _ => by
        dsimp only
        have ha : g0 (2 * j) < 2 ^ 128 := (hg0_24 _).trans (by decide)
        have hb : g0 (2 * j + 1) < 2 ^ 128 := (hg0_24 _).trans (by decide)
        have := Nat.mul_le_mul_right (2 ^ 128) hb; rw [Nat.succ_mul] at this
        have hp : 2 ^ (2 * 128) = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
        omega
      rw [show 128 * 2 = 2 * 128 by decide]
      change Cyclo43.Words.slice (2 * 128) cnt0 (128 * r) 24 _ = _
      rw [slice_eq (by decide) (128 * r) 24 _ hfit2 (by dsimp only [S] at hr; omega)]
      refine pack_congr (2 * 128) cnt0 fun j _ => ?_
      have h24_128 : 2 ^ 128 = 2 ^ 104 * 2 ^ 24 := by rw [← pow_add]
      have ha : g0 (2 * j) < 2 ^ 128 := (hg0_24 _).trans (by decide)
      have hr2 : r < 2 := by change r < S at hr; rw [hS2] at hr; exact hr
      interval_cases r
      · simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero]
        rw [h24_128, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg0_24 _)]
      · simp only [Nat.mul_one]
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128),
            Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt (hg0_24 _)]
  have hidx_nc : ∀ j < tierModCnt tk r, S * j + r < tierNC tk := fun j hj => by
    have h1 : (j + 1) * S ≤ tierNC tk + S - 1 - r := (Nat.le_div_iff_mul_le hS_pos).mp hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j S] at h1; omega
  have hcomp : compactTreeL 14 (128 * S) W (mkCompactMasksL 14 (128 * S) W)
      ((cnt0 + 16383) / 16384) ((cnt0 + 16383) / 16384)
      ((sqrtValOf tk >>> (128 * r)) &&& repeatBits (128 * S) cnt0 ((1 <<< 24) - 1)) =
      packed W (tierModCnt tk r) (fun j => sqrtFn tk (S * j + r)) := by
    rw [hmask]
    exact compactTreeL_eq 14 hW_pos hW_le _ _ _ _ le_rfl hnc fun j hj => hsq_ltW _ (hidx_nc j hj)
  have hsum_sub : (subLensMod tk r).sum = tierModCnt tk r := by
    unfold subLensMod; rw [subLensModGo_sum hS_pos hr, Nat.zero_add]
    have hsum_tl : (tierLens tk).sum = tierNC tk := by interval_cases tk <;> decide
    rw [hsum_tl, show (0 + S - 1 - r) / S = 0 from Nat.div_eq_of_lt (by omega), Nat.sub_zero]; rfl
  rw [stitchBandsF_eq, hwbs_eq]; unfold computeWbsMod
  simp only [load_eq, loadTripleList_eq]
  rw [List.getD_eq_getElem _ _ (by simp [S, hr]), List.getElem_map, List.getElem_range, hcomp]
  have hst := stitchBands_sliceBands hW_pos (fun j => sqrtFn tk (S * j + r))
    (fun j hj => hsq_ltW _ (hidx_nc j hj))
    (subLensMod tk r) thetas 0 (by rw [Nat.zero_add, hsum_sub]) (by rw [hth, subLensMod, subLensModGo_len])
  rw [hst, hsum_sub]
  exact pack_congr W (tierModCnt tk r) fun j _ => by rw [Nat.zero_add, bandOf_subLensMod htk hr j]

structure QuadMod where
  pL : List ℕ
  nL : List ℕ
  pH : List ℕ
  nH : List ℕ

def loadQuadMod {α : Type} (q : QuadMod) (k : QuadMod → α) : α :=
  loadList q.pL fun pL => loadList q.nL fun nL => loadList q.pH fun pH => loadList q.nH fun nH =>
    k ⟨pL, nL, pH, nH⟩

theorem loadQuadMod_eq {α : Type} (q : QuadMod) (k : QuadMod → α) : loadQuadMod q k = k q := by
  cases q; unfold loadQuadMod; simp only [loadList_eq]

def loadQuadModList {α : Type} : List QuadMod → (List QuadMod → α) → α
  | [], k => k []
  | q :: qs, k => loadQuadMod q fun q' => loadQuadModList qs fun qs' => k (q' :: qs')

theorem loadQuadModList_eq {α : Type} : ∀ (qs : List QuadMod) (k : List QuadMod → α),
    loadQuadModList qs k = k qs
  | [], _ => rfl
  | q :: qs, k => by unfold loadQuadModList; rw [loadQuadMod_eq, loadQuadModList_eq]

structure ModCtx where
  w : ℕ
  W : ℕ
  m : ℕ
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
  maskM0 : ℕ
  maskM1 : ℕ
  maskC0 : ℕ
  maskC1 : ℕ
  mLow : ℕ
  maskS4 : ℕ
  oW : ℕ
  fm : List (ℕ × ℕ)
  os : List ℕ
  bias : QuadMod

def withModCtx {α : Type} (tk : ℕ) (k : ModCtx → α) : α :=
  let w := tierW tk; let W := tierModW tk; let S := tierModS tk
  let m := tierModM tk; let m1 := tierModM1 tk; let b := 1 <<< (w - 1)
  load ((1 <<< tierPrec tk 1) - 1) fun p1 => load ((1 <<< tierPrec tk 2) - 1) fun p2 =>
  load ((1 <<< tierPrec tk 3) - 1) fun p3 => load ((1 <<< tierPrec tk 4) - 1) fun p4 =>
  load ((1 <<< tierPrec tk 5) - 1) fun p5 => load ((1 <<< tierPrec tk 6) - 1) fun p6 =>
  load ((1 <<< tierPrec tk 7) - 1) fun p7 =>
  load (repeatBits w (tierLenK tk 1) b) fun bs1 =>
  load (bs1 &&& p2) fun bs2 => load (bs1 &&& p3) fun bs3 =>
  load (bs1 &&& p4) fun bs4 => load (bs1 &&& p5) fun bs5 =>
  load (bs1 &&& p6) fun bs6 => load (bs1 &&& p7) fun bs7 =>
  load ((1 <<< (W * m)) - 1) fun maskM0 =>
  load ((1 <<< (W * m1)) - 1) fun maskM1 =>
  load ((1 <<< (W * tierModCnt tk 0)) - 1) fun maskC0 =>
  load ((1 <<< (W * tierModCnt tk 1)) - 1) fun maskC1 =>
  load (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBits W (m + 2) ((1 <<< w) - 1)) fun m4 =>
  load (repeatBits W (m + 1) 1) fun oW =>
  load (repeatBits W m 1) fun o_m =>
  load (repeatBits W m1 1) fun o_m1 =>
  loadPairList (mkFastMasksL (tierModD tk) W) fun fm =>
  loadList ((List.range S).map fun r => repeatBits W (tierModCnt tk r) 1) fun os =>
  let bm := computeBiasModWith tk W m maskM0 maskM1 maskC0 maskC1 oW o_m o_m1 fm
  loadQuadMod ⟨bm.1, bm.2.1, bm.2.2.1, bm.2.2.2⟩ fun bias =>
    k ⟨w, W, m, p1, p2, p3, p4, p5, p6, p7, bs1, bs2, bs3, bs4, bs5, bs6, bs7,
       maskM0, maskM1, maskC0, maskC1, mLow, m4, oW, fm, os, bias⟩

def mkModCtx (tk : ℕ) : ModCtx := withModCtx tk id

theorem withModCtx_eq {α : Type} (tk : ℕ) (k : ModCtx → α) : withModCtx tk k = k (mkModCtx tk) := by
  unfold mkModCtx withModCtx; simp only [load_eq, loadPairList_eq, loadList_eq, loadQuadMod_eq, id]

def quadAtModWith (tk : ℕ) (ctx : ModCtx) (tw : Tower7SM) (r : ℕ) : QuadMod :=
  load (biasA1SM ctx.m1 ctx.bs1 (tw.p1.getD r (false, 0))) fun x1 =>
  load ((tw.p2.getD r 0 + ctx.bs2) &&& ctx.m2) fun x2 =>
  load ((tw.p3.getD r 0 + ctx.bs3) &&& ctx.m3) fun x3 =>
  load ((tw.p4.getD r 0 + ctx.bs4) &&& ctx.m4) fun x4 =>
  load ((tw.p5.getD r 0 + ctx.bs5) &&& ctx.m5) fun x5 =>
  load ((tw.p6.getD r 0 + ctx.bs6) &&& ctx.m6) fun x6 =>
  load ((tw.p7.getD r 0 + ctx.bs7) &&& ctx.m7) fun x7 =>
    let q := momentPipeModWith tk ctx.w ctx.W ctx.m ctx.maskM0 ctx.maskM1 ctx.maskC0 ctx.maskC1
      ctx.mLow ctx.maskS4 ctx.oW ctx.fm x1 x2 x3 x4 x5 x6 x7
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩

def orbitRowModOKF (W S cap maxTh : ℕ) (os thrWs : List ℕ)
    (qs : List QuadMod) (bias : QuadMod) (row : List ℤ) : Bool :=
  let factor := listL1 row + row.sum.natAbs
  if decide (factor * cap + maxTh * 3350000 < 1 <<< (W - 1)) then
    (List.range S).all fun r =>
      let o := os.getD r 0; let thrW := thrWs.getD r 0
      let pL := qs.map fun q => q.pL.getD r 0
      let nL := qs.map fun q => q.nL.getD r 0
      let pH := qs.map fun q => q.pH.getD r 0
      let nH := qs.map fun q => q.nH.getD r 0
      loadPair (rowCombWF pL nL (bias.pL.getD r 0) (bias.nL.getD r 0) row) fun cL =>
      loadPair (rowCombWF pH nH (bias.pH.getD r 0) (bias.nH.getD r 0) row) fun cH =>
        allLeWithO W o cL.1 (cL.2 + thrW) && allLeWithO W o cL.2 (cL.1 + thrW) &&
        allLeWithO W o cH.1 (cH.2 + thrW) && allLeWithO W o cH.2 (cH.1 + thrW)
  else false

private theorem rowCombFn_comp (pf nf : ℕ → ℕ → ℕ) (bpf bnf : ℕ → ℕ) (row : List ℤ) (h : ℕ → ℕ) (j : ℕ) :
    rowCombFn (fun k t => pf k (h t)) (fun k t => nf k (h t)) (fun t => bpf (h t)) (fun t => bnf (h t)) row j =
      rowCombFn pf nf bpf bnf row (h j) := by
  unfold rowCombFn; rfl

theorem quadAtModWith_eq_lanes {tk : ℕ} (htk : tk < 4) (tw : Tower7SM) (k : ℕ) :
    let qM := quadAtModWith tk (mkModCtx tk) tw k
    let q128 := quadAtSMWith tk (mkQuadCtx tk) tw k
    ∀ r < tierModS tk,
      qM.pL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.1) ∧
      qM.nL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.1) ∧
      qM.pH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.1) ∧
      qM.nH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => lane 128 (tierModS tk * j + r) q128.2.2.2) := by
  unfold quadAtModWith quadAtSMWith mkModCtx mkQuadCtx withModCtx withQuadCtx
  dsimp only; simp only [load_eq, loadPairList_eq, loadList_eq, loadQuadMod_eq, id]
  exact momentPipeModWith_eq_lanes htk _ _ _ _ _ _ _

private theorem orbitCap_lt_128 {tk : ℕ} (htk : tk < 4) : orbitCap tk < 2 ^ 128 := by
  interval_cases tk <;> decide

theorem orbitRowModOKF_sound {tk f bw : ℕ} (H : CondHist tk f bw) (hbw8 : 8 ≤ bw) (hbw25 : bw ≤ 25)
    (hfw : f ∣ wheel43) (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true) (hHW : HalfWBound tk)
    {row : List ℤ} {thetas : List ℕ}
    (hth : thetas.length = (tierLens tk).length) (hrow_len : row.length = S.d)
    (hok :
      let ctx := mkModCtx tk
      let tw := buildTower7SM S tk (buildOrbitInputSM tk f bw H.word S ind)
      let thrWs := (List.range (tierModS tk)).map fun r => stitchBandsF (tierModW tk) (subLensMod tk r) ((wbsModValOf tk).getD r []) thetas
      let qs := (List.range S.d).map fun k => quadAtModWith tk ctx tw k
      orbitRowModOKF (tierModW tk) (tierModS tk) (orbitCap tk) (listMax thetas) ctx.os thrWs qs ctx.bias row = true) :
    let O := mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
    ∀ i < (tierOf tk).nodeCount,
      (1 : ℤ) * |((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
          ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf (bwOf tk).lens i) 0 : ℤ) * ((bwOf tk).W i : ℤ) ∧
      (1 : ℤ) * |((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
          ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf (bwOf tk).lens i) 0 : ℤ) * ((bwOf tk).W i : ℤ) := by
  intro O
  have htk := H.htk
  have hS_pos : 0 < tierModS tk := by unfold tierModS; split_ifs <;> decide
  have hW2 : 2 ≤ tierModW tk := by unfold tierModW; interval_cases tk <;> decide
  have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
  have hnc : (tierOf tk).nodeCount = tierNC tk := by interval_cases tk <;> rfl
  have hlen_bw : (bwOf tk).lens = tierLens tk := by interval_cases tk <;> rfl
  have hW_bw : (bwOf tk).W = sqrtFn tk := by interval_cases tk <;> rfl
  have hcap_O : O.cap = orbitCap tk := rfl
  set tw := buildTower7SM S tk (buildOrbitInputSM tk f bw H.word S ind)
  have hqs_eq : (List.range S.d).map (quadAtSMWith tk (mkQuadCtx tk) tw) = computeOrbitQuads tk f bw H.word S ind := by
    rw [← computeOrbitQuadsSM_eq htk f bw H.word S hv ind]
    unfold computeOrbitQuadsSM computeQuadsFromTowerSM
    simp only [loadBoolNatList_eq, loadTower7SM_eq, withQuadCtx_eq]; rfl
  have hq128_eq : ∀ k < S.d,
      (quadAtSMWith tk (mkQuadCtx tk) tw k).1 = packed 128 (tierNC tk) (O.pL_fn k) ∧
      (quadAtSMWith tk (mkQuadCtx tk) tw k).2.1 = packed 128 (tierNC tk) (O.nL_fn k) ∧
      (quadAtSMWith tk (mkQuadCtx tk) tw k).2.2.1 = packed 128 (tierNC tk) (O.pH_fn k) ∧
      (quadAtSMWith tk (mkQuadCtx tk) tw k).2.2.2 = packed 128 (tierNC tk) (O.nH_fn k) := fun k hk => by
    have hpL := O.pL_eq k hk; have hnL := O.nL_eq k hk; have hpH := O.pH_eq k hk; have hnH := O.nH_eq k hk
    rw [hnw, hnc] at hpL hnL hpH hnH
    have hget : ∀ (f' : (ℕ × ℕ × ℕ × ℕ) → ℕ),
        ((computeOrbitQuads tk f bw H.word S ind).map f').getD k 0 = f' (quadAtSMWith tk (mkQuadCtx tk) tw k) := fun f' => by
      rw [← hqs_eq, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_map, List.getElem_range]
    exact ⟨(hget (·.1)).symm.trans hpL, (hget (·.2.1)).symm.trans hnL,
           (hget (·.2.2.1)).symm.trans hpH, (hget (·.2.2.2)).symm.trans hnH⟩
  have hcap128 : orbitCap tk < 2 ^ 128 := orbitCap_lt_128 htk
  have hidx_nc : ∀ r < tierModS tk, ∀ j < tierModCnt tk r, tierModS tk * j + r < tierNC tk := fun r _ j hj => by
    have h1 : (j + 1) * tierModS tk ≤ tierNC tk + tierModS tk - 1 - r := (Nat.le_div_iff_mul_le hS_pos).mp hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j (tierModS tk)] at h1; omega
  have hqM_eq : ∀ r < tierModS tk, ∀ k < S.d,
      (quadAtModWith tk (mkModCtx tk) tw k).pL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.pL_fn k (tierModS tk * j + r)) ∧
      (quadAtModWith tk (mkModCtx tk) tw k).nL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.nL_fn k (tierModS tk * j + r)) ∧
      (quadAtModWith tk (mkModCtx tk) tw k).pH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.pH_fn k (tierModS tk * j + r)) ∧
      (quadAtModWith tk (mkModCtx tk) tw k).nH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.nH_fn k (tierModS tk * j + r)) := by
    intro r hr k hk
    have hL := quadAtModWith_eq_lanes htk tw k r hr
    have hQ := hq128_eq k hk
    have hfit : ∀ (fn : ℕ → ℕ), (∀ i < tierNC tk, fn i ≤ orbitCap tk) → Fits 128 (tierNC tk) fn :=
      fun fn hle i hi => (hle i hi).trans_lt hcap128
    have hidx : ∀ j < tierModCnt tk r, tierModS tk * j + r < tierNC tk := hidx_nc r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hL.1, hQ.1]; exact pack_congr _ _ fun j hj => by
        rw [lane_packed 128 _ _ (hfit _ fun i hi => O.pL_le k hk i (hnc.symm ▸ hi)), ite_eq_left (hidx j hj)]
    · rw [hL.2.1, hQ.2.1]; exact pack_congr _ _ fun j hj => by
        rw [lane_packed 128 _ _ (hfit _ fun i hi => O.nL_le k hk i (hnc.symm ▸ hi)), ite_eq_left (hidx j hj)]
    · rw [hL.2.2.1, hQ.2.2.1]; exact pack_congr _ _ fun j hj => by
        rw [lane_packed 128 _ _ (hfit _ fun i hi => O.pH_le k hk i (hnc.symm ▸ hi)), ite_eq_left (hidx j hj)]
    · rw [hL.2.2.2, hQ.2.2.2]; exact pack_congr _ _ fun j hj => by
        rw [lane_packed 128 _ _ (hfit _ fun i hi => O.nH_le k hk i (hnc.symm ▸ hi)), ite_eq_left (hidx j hj)]
  have hbias_eq : ∀ r < tierModS tk,
      (mkModCtx tk).bias.pL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.bpL_fn (tierModS tk * j + r)) ∧
      (mkModCtx tk).bias.nL.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.bnL_fn (tierModS tk * j + r)) ∧
      (mkModCtx tk).bias.pH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.bpH_fn (tierModS tk * j + r)) ∧
      (mkModCtx tk).bias.nH.getD r 0 = packed (tierModW tk) (tierModCnt tk r) (fun j => O.bnH_fn (tierModS tk * j + r)) := by
    intro r hr
    unfold mkModCtx withModCtx; dsimp only; simp only [load_eq, loadPairList_eq, loadList_eq, loadQuadMod_eq, id]
    exact computeBiasModWith_eq htk r hr
  have hos_eq : ∀ r < tierModS tk, (mkModCtx tk).os.getD r 0 = repeatBits (tierModW tk) (tierModCnt tk r) 1 := fun r hr => by
    unfold mkModCtx withModCtx; dsimp only; simp only [load_eq, loadPairList_eq, loadList_eq, loadQuadMod_eq, id]
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
  dsimp only at hok; unfold orbitRowModOKF at hok; dsimp only at hok
  split_ifs at hok with hfit
  simp only [decide_eq_true_eq, Nat.one_shiftLeft] at hfit
  simp only [List.all_eq_true, List.mem_range, loadPair_eq, Bool.and_eq_true] at hok
  intro i hi
  have hi_nc : i < tierNC tk := hnc ▸ hi
  set r := i % tierModS tk; set j := i / tierModS tk
  have hr : r < tierModS tk := Nat.mod_lt i hS_pos
  have hj : j < tierModCnt tk r := by
    change j + 1 ≤ (tierNC tk + tierModS tk - 1 - r) / tierModS tk
    have hdm : tierModS tk * j + r = i := Nat.div_add_mod i (tierModS tk)
    have h1 : (j + 1) * tierModS tk ≤ tierNC tk + tierModS tk - 1 - r := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j (tierModS tk)]; omega
    exact (Nat.le_div_iff_mul_le hS_pos).mpr h1
  have hij : tierModS tk * j + r = i := Nat.div_add_mod i (tierModS tk)
  obtain ⟨⟨⟨hL1, hL2⟩, hH1⟩, hH2⟩ := hok r hr
  have hthr_get : ((List.range (tierModS tk)).map fun r => stitchBandsF (tierModW tk) (subLensMod tk r) ((wbsModValOf tk).getD r []) thetas).getD r 0 =
      packed (tierModW tk) (tierModCnt tk r) (fun j => thetas.getD (bandOf (tierLens tk) (tierModS tk * j + r)) 0 * sqrtFn tk (tierModS tk * j + r)) := by
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
    exact stitchWbsMod_eq htk hth r hr
  rw [hos_eq r hr, hthr_get] at hL1 hL2 hH1 hH2
  simp only [rowCombWF_eq, allLeWithO_rep_eq hW2] at hL1 hL2 hH1 hH2
  have hcL := rowCombW_eq (w := tierModW tk) (len := tierModCnt tk r) (row := row)
    (ps := ((List.range S.d).map fun k => quadAtModWith tk (mkModCtx tk) tw k).map fun q => q.pL.getD r 0)
    (ns := ((List.range S.d).map fun k => quadAtModWith tk (mkModCtx tk) tw k).map fun q => q.nL.getD r 0)
    (by simp [hrow_len]) (by simp [hrow_len])
    (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hrow_len ▸ hk]), List.getElem_map, List.getElem_map, List.getElem_range]; exact (hqM_eq r hr k (hrow_len ▸ hk)).1)
    (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hrow_len ▸ hk]), List.getElem_map, List.getElem_map, List.getElem_range]; exact (hqM_eq r hr k (hrow_len ▸ hk)).2.1)
    (hbias_eq r hr).1 (hbias_eq r hr).2.1
  have hcH := rowCombW_eq (w := tierModW tk) (len := tierModCnt tk r) (row := row)
    (ps := ((List.range S.d).map fun k => quadAtModWith tk (mkModCtx tk) tw k).map fun q => q.pH.getD r 0)
    (ns := ((List.range S.d).map fun k => quadAtModWith tk (mkModCtx tk) tw k).map fun q => q.nH.getD r 0)
    (by simp [hrow_len]) (by simp [hrow_len])
    (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hrow_len ▸ hk]), List.getElem_map, List.getElem_map, List.getElem_range]; exact (hqM_eq r hr k (hrow_len ▸ hk)).2.2.1)
    (fun k hk => by rw [List.getD_eq_getElem _ _ (by simp [hrow_len ▸ hk]), List.getElem_map, List.getElem_map, List.getElem_range]; exact (hqM_eq r hr k (hrow_len ▸ hk)).2.2.2)
    (hbias_eq r hr).2.2.1 (hbias_eq r hr).2.2.2
  rw [hcL, pack_add] at hL1 hL2; rw [hcH, pack_add] at hH1 hH2
  have hidx : ∀ t < tierModCnt tk r, tierModS tk * t + r < (tierOf tk).nodeCount := fun t ht => by
    rw [hnc]; exact hidx_nc r hr t ht
  have hL_le : ∀ t < tierModCnt tk r,
      (rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row (tierModS tk * t + r)).1 ≤ (listL1 row + row.sum.natAbs) * orbitCap tk ∧
      (rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row (tierModS tk * t + r)).2 ≤ (listL1 row + row.sum.natAbs) * orbitCap tk :=
    fun t ht => rowCombFn_le (fun k hk => O.pL_le k (hrow_len ▸ hk) _ (hidx t ht))
      (fun k hk => O.nL_le k (hrow_len ▸ hk) _ (hidx t ht)) (O.bpL_le _ (hidx t ht)) (O.bnL_le _ (hidx t ht))
  have hH_le : ∀ t < tierModCnt tk r,
      (rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row (tierModS tk * t + r)).1 ≤ (listL1 row + row.sum.natAbs) * orbitCap tk ∧
      (rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row (tierModS tk * t + r)).2 ≤ (listL1 row + row.sum.natAbs) * orbitCap tk :=
    fun t ht => rowCombFn_le (fun k hk => O.pH_le k (hrow_len ▸ hk) _ (hidx t ht))
      (fun k hk => O.nH_le k (hrow_len ▸ hk) _ (hidx t ht)) (O.bpH_le _ (hidx t ht)) (O.bnH_le _ (hidx t ht))
  have hthr_le : ∀ t < tierModCnt tk r,
      thetas.getD (bandOf (tierLens tk) (tierModS tk * t + r)) 0 * sqrtFn tk (tierModS tk * t + r) ≤ listMax thetas * 3350000 :=
    fun t ht => Nat.mul_le_mul (le_listMax thetas _) (sqrtFn_le_cap htk (by have := hidx t ht; rw [hnc] at this; unfold tierNC at this; omega))
  have hl1 := of_allLe hW2 (fun t ht => by rw [rowCombFn_comp]; have := (hL_le t ht).1; omega)
    (fun t ht => by rw [rowCombFn_comp]; have := (hL_le t ht).2; have := hthr_le t ht; omega) hL1 hj
  have hl2 := of_allLe hW2 (fun t ht => by rw [rowCombFn_comp]; have := (hL_le t ht).2; omega)
    (fun t ht => by rw [rowCombFn_comp]; have := (hL_le t ht).1; have := hthr_le t ht; omega) hL2 hj
  have hh1 := of_allLe hW2 (fun t ht => by rw [rowCombFn_comp]; have := (hH_le t ht).1; omega)
    (fun t ht => by rw [rowCombFn_comp]; have := (hH_le t ht).2; have := hthr_le t ht; omega) hH1 hj
  have hh2 := of_allLe hW2 (fun t ht => by rw [rowCombFn_comp]; have := (hH_le t ht).2; omega)
    (fun t ht => by rw [rowCombFn_comp]; have := (hH_le t ht).1; have := hthr_le t ht; omega) hH2 hj
  simp only [rowCombFn_comp, hij] at hl1 hl2 hh1 hh2
  rw [hlen_bw, hW_bw, one_mul, one_mul]
  constructor
  · have h1 : ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) ≤
        ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ) + (thetas.getD (bandOf (tierLens tk) i) 0 : ℤ) * (sqrtFn tk i : ℤ) := by exact_mod_cast hl1
    have h2 : ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ) ≤
        ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) + (thetas.getD (bandOf (tierLens tk) i) 0 : ℤ) * (sqrtFn tk i : ℤ) := by exact_mod_cast hl2
    rw [abs_le]; constructor <;> linarith
  · have h1 : ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) ≤
        ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ) + (thetas.getD (bandOf (tierLens tk) i) 0 : ℤ) * (sqrtFn tk i : ℤ) := by exact_mod_cast hh1
    have h2 : ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ) ≤
        ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) + (thetas.getD (bandOf (tierLens tk) i) 0 : ℤ) * (sqrtFn tk i : ℤ) := by exact_mod_cast hh2
    rw [abs_le]; constructor <;> linarith

def checkOrbitEnvFromTwMod (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (wbsMod : List (List ℕ))
    (tw : Tower7SM) (rows : List (List ℤ)) (thetaRows : List (List ℕ)) : Bool :=
  let Sm := tierModS tk; let W := tierModW tk; let lens := tierLens tk; let cap := orbitCap tk
  loadTower7SM tw fun tw =>
  withModCtx tk fun ctx =>
  loadQuadModList ((List.range S.d).map fun k => quadAtModWith tk ctx tw k) fun qs =>
    decide (rows.length = thetaRows.length) &&
    (List.range rows.length).all fun r =>
      let row := rows.getD r []; let thetas := thetaRows.getD r []
      loadList ((List.range Sm).map fun j => stitchBandsF W (subLensMod tk j) (wbsMod.getD j []) thetas) fun thrWs =>
        decide (thetas.length = lens.length ∧ row.length = S.d) &&
        orbitRowModOKF W Sm cap (listMax thetas) ctx.os thrWs qs ctx.bias row

def checkOrbitEnvUniformFromTwMod (tk : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (wbsMod : List (List ℕ))
    (tw : Tower7SM) (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let Sm := tierModS tk; let W := tierModW tk; let lens := tierLens tk; let cap := orbitCap tk
  loadList ((List.range Sm).map fun j => stitchBandsF W (subLensMod tk j) (wbsMod.getD j []) thetas) fun thrWs =>
  loadTower7SM tw fun tw =>
  withModCtx tk fun ctx =>
  loadQuadModList ((List.range S.d).map fun k => quadAtModWith tk ctx tw k) fun qs =>
    decide (thetas.length = lens.length) &&
    rows.all fun row =>
      decide (row.length = S.d) &&
      orbitRowModOKF W Sm cap (listMax thetas) ctx.os thrWs qs ctx.bias row

def checkOrbitEnvModRaw (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (ind : ℕ → ℕ)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ)) : Bool :=
  loadBoolNatList (buildOrbitInputSM tk f bw Hword S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
    checkOrbitEnvFromTwMod tk S wbsMod tw rows thetaRows

def checkOrbitEnvUniformModRaw (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (ind : ℕ → ℕ)
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  loadBoolNatList (buildOrbitInputSM tk f bw Hword S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
    checkOrbitEnvUniformFromTwMod tk S wbsMod tw rows thetas

def checkBlockMod (tk d : ℕ) (wbsMod : List (List ℕ)) (tw : Tower7SM)
    (coords : List ℕ) (blockRows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let Sm := tierModS tk; let W := tierModW tk; let cap := orbitCap tk
  loadList ((List.range Sm).map fun j => stitchBandsF W (subLensMod tk j) (wbsMod.getD j []) thetas) fun thrWs =>
  withModCtx tk fun ctx =>
  loadQuadModList (coords.map fun k => quadAtModWith tk ctx tw k) fun qvals =>
    let pairs := coords.zip qvals
    let lookup (k : ℕ) : QuadMod :=
      match pairs.find? (fun p => p.1 == k) with
      | some p => p.2
      | none => ⟨[], [], [], []⟩
    let qs := (List.range d).map lookup
    blockRows.all fun row =>
      decide (row.length = d) &&
      orbitRowModOKF W Sm cap (listMax thetas) ctx.os thrWs qs ctx.bias row

def checkOrbitEnvBlocksPureMod (tk f bw : ℕ) (Hword : ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (ind : ℕ → ℕ)
    (blocks : List (List ℕ × List (List ℤ))) (thetas : List ℕ) : Bool :=
  let Sm := tierModS tk; let W := tierModW tk; let cap := orbitCap tk
  loadList ((List.range Sm).map fun j => stitchBandsF W (subLensMod tk j) (wbsMod.getD j []) thetas) fun thrWs =>
  loadBoolNatList (buildOrbitInputSM tk f bw Hword S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
  withModCtx tk fun ctx =>
    blocks.all fun blk =>
      loadQuadModList (blk.1.map fun k => quadAtModWith tk ctx tw k) fun qvals =>
        let pairs := blk.1.zip qvals
        let lookup (k : ℕ) : QuadMod :=
          match pairs.find? (fun p => p.1 == k) with
          | some p => p.2
          | none => ⟨[], [], [], []⟩
        let qs := (List.range S.d).map lookup
        blk.2.all fun row =>
          decide (row.length = S.d) &&
          orbitRowModOKF W Sm cap (listMax thetas) ctx.os thrWs qs ctx.bias row

def mkEnvOrbitMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ))
    (hok : checkOrbitEnvModRaw tk f bw H.word S (wbsModValOf tk) ind rows thetaRows = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk where
  f := f; S := S; ind := ind; rows := rows; thetaRows := thetaRows
  sound := fun hHW => by
    let O := mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
    unfold checkOrbitEnvModRaw checkOrbitEnvFromTwMod at hok
    simp only [loadBoolNatList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq, loadList_eq,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨hlen, hall⟩ := hok
    refine ⟨O, rfl, rfl, rfl, hlen, fun r hr => ?_⟩
    obtain ⟨⟨hth, hrl⟩, hrow⟩ := hall r hr
    exact ⟨hrl, orbitRowModOKF_sound H hbw8 hbw25 hfw S hv L ind hhom hHW hth hrl hrow⟩

def mkEnvOrbitUniformMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hok : checkOrbitEnvUniformModRaw tk f bw H.word S (wbsModValOf tk) ind rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk where
  f := f; S := S; ind := ind; rows := rows; thetaRows := List.replicate rows.length thetas
  sound := fun hHW => by
    let O := mkOrbitDataFromQuads H hbw8 hbw25 hfw S hv L ind hhom hHW (computeOrbitQuads tk f bw H.word S ind) rfl
    unfold checkOrbitEnvUniformModRaw checkOrbitEnvUniformFromTwMod at hok
    simp only [loadBoolNatList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq, loadList_eq,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨hth, hall⟩ := hok
    refine ⟨O, rfl, rfl, rfl, (List.length_replicate ..).symm, fun r hr => ?_⟩
    have hmem : rows.getD r [] ∈ rows := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hrl, hrow⟩ := hall (rows.getD r []) hmem
    have hrep : (List.replicate rows.length thetas).getD r [] = thetas := by simp [List.getD, hr]
    rw [hrep]; exact ⟨hrl, orbitRowModOKF_sound H hbw8 hbw25 hfw S hv L ind hhom hHW hth hrl hrow⟩

def mkEnvOrbitFromTwMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInputSM tk f bw H.word S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val)) (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val)) (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val)) (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetaRows : List (List ℕ))
    (tw : Tower7SM) (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hok : checkOrbitEnvFromTwMod tk S (wbsModValOf tk) tw rows thetaRows = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitMod H hbw25 hfw S hv L ind hhom rows thetaRows (by
    have htw : tw = buildTower7SM S tk (buildOrbitInputSM tk f bw H.word S ind) := by
      rw [htwDef, c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq, c1.eq]
      unfold buildTower7SM; simp only [loadBoolNatList_eq, loadList_eq]
    unfold checkOrbitEnvModRaw; simp only [loadBoolNatList_eq, loadTower7SM_eq, ← htw]; exact hok) hbw8

def mkEnvOrbitUniformFromTwMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInputSM tk f bw H.word S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val)) (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val)) (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val)) (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ)
    (tw : Tower7SM) (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hok : checkOrbitEnvUniformFromTwMod tk S (wbsModValOf tk) tw rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniformMod H hbw25 hfw S hv L ind hhom rows thetas (by
    have htw : tw = buildTower7SM S tk (buildOrbitInputSM tk f bw H.word S ind) := by
      rw [htwDef, c7.eq, c6.eq, c5.eq, c4.eq, c3.eq, c2.eq, c1.eq]
      unfold buildTower7SM; simp only [loadBoolNatList_eq, loadList_eq]
    unfold checkOrbitEnvUniformModRaw; simp only [loadBoolNatList_eq, loadTower7SM_eq, ← htw]; exact hok) hbw8

private theorem checkOrbitEnvUniformFromTwMod_of_blocks {tk : ℕ} (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (tw : Tower7SM)
    (rows : List (List ℤ)) (thetas : List ℕ) (blocks : List (List ℕ × List (List ℤ)))
    (hth : thetas.length = (tierLens tk).length)
    (hcov : blocksCoverOK S.d rows blocks = true)
    (hblks : ∀ blk ∈ blocks, checkBlockMod tk S.d wbsMod tw blk.1 blk.2 thetas = true) :
    checkOrbitEnvUniformFromTwMod tk S wbsMod tw rows thetas = true := by
  unfold blocksCoverOK at hcov
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range] at hcov
  obtain ⟨hmem_row, hsupp⟩ := hcov
  unfold checkOrbitEnvUniformFromTwMod
  simp only [loadList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq, Bool.and_eq_true, decide_eq_true_eq, hth, true_and, List.all_eq_true]
  intro row hrow
  obtain ⟨blk, hblk_mem, hrow_blk⟩ := hmem_row row hrow
  have hcb := hblks blk hblk_mem
  unfold checkBlockMod at hcb
  simp only [loadList_eq, withModCtx_eq, loadQuadModList_eq, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcb
  obtain ⟨hrow_len, hok_row⟩ := hcb row hrow_blk
  refine ⟨hrow_len, ?_⟩
  have hzero : ∀ k < row.length, row.getD k 0 ≠ 0 → k ∈ blk.1 := fun k hk hne => by
    rcases (hsupp blk hblk_mem row hrow_blk).2 k (hrow_len ▸ hk) with h | h
    · exact h
    · exact absurd h hne
  set fQ : ℕ → QuadMod := fun k => quadAtModWith tk (mkModCtx tk) tw k
  have hcomb_eq : ∀ (f1 f2 : QuadMod → ℕ) (bp bn : ℕ),
      rowCombWF (((List.range S.d).map fun k => match (blk.1.zip (blk.1.map fQ)).find? (fun p => p.1 == k) with | some p => p.2 | none => ⟨[], [], [], []⟩).map f1)
                (((List.range S.d).map fun k => match (blk.1.zip (blk.1.map fQ)).find? (fun p => p.1 == k) with | some p => p.2 | none => ⟨[], [], [], []⟩).map f2) bp bn row =
      rowCombWF (((List.range S.d).map fQ).map f1) (((List.range S.d).map fQ).map f2) bp bn row := fun f1 f2 bp bn => by
    unfold rowCombWF; simp only [loadPair_eq]
    rw [rowCombGoF_congr row _ _ (((List.range S.d).map fQ).map f1) (((List.range S.d).map fQ).map f2) 0 0
      (by simp [hrow_len]) (by simp [hrow_len]) (by simp [hrow_len]) (by simp [hrow_len]) fun k hk hne => by
        have hkS : k < S.d := hrow_len ▸ hk
        have hkm : k ∈ blk.1 := hzero k hk hne
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkS, Option.map_some, Option.getD_some,
          find_zip_map fQ blk.1 k hkm, and_self]]
  unfold orbitRowModOKF at hok_row ⊢
  dsimp only at hok_row ⊢
  split_ifs at hok_row ⊢
  simp only [List.all_eq_true, loadPair_eq] at hok_row ⊢
  intro r hr
  have hrr := hok_row r hr
  rw [← hcomb_eq (fun q => q.pL.getD r 0) (fun q => q.nL.getD r 0),
      ← hcomb_eq (fun q => q.pH.getD r 0) (fun q => q.nH.getD r 0)]
  exact hrr

def mkEnvOrbitBlocksMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInputSM tk f bw H.word S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val)) (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val)) (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val)) (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ) (blocks : List (List ℕ × List (List ℤ)))
    (hth : thetas.length = (tierLens tk).length) (hcov : blocksCoverOK S.d rows blocks = true)
    (tw : Tower7SM) (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hblks : ∀ blk ∈ blocks, checkBlockMod tk S.d (wbsModValOf tk) tw blk.1 blk.2 thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniformFromTwMod H hbw25 hfw S hv L ind hhom c1 c2 c3 c4 c5 c6 c7 rows thetas tw htwDef
    (checkOrbitEnvUniformFromTwMod_of_blocks S (wbsModValOf tk) tw rows thetas blocks hth hcov hblks) hbw8

def mkEnvOrbitBlocksPureMod {tk f bw : ℕ} (H : CondHist tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetas : List ℕ) (blocks : List (List ℕ × List (List ℤ)))
    (hth : thetas.length = (tierLens tk).length) (hcov : blocksCoverOK S.d rows blocks = true)
    (hok : checkOrbitEnvBlocksPureMod tk f bw H.word S (wbsModValOf tk) ind blocks thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniformMod H hbw25 hfw S hv L ind hhom rows thetas (by
    unfold checkOrbitEnvBlocksPureMod at hok
    simp only [loadList_eq, loadBoolNatList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq, List.all_eq_true] at hok
    unfold checkOrbitEnvUniformModRaw; simp only [loadBoolNatList_eq, loadTower7SM_eq]
    exact checkOrbitEnvUniformFromTwMod_of_blocks S (wbsModValOf tk) _ rows thetas blocks hth hcov fun blk hblk => by
      unfold checkBlockMod; simp only [loadList_eq, withModCtx_eq, loadQuadModList_eq, List.all_eq_true]
      exact hok blk hblk) hbw8

def checkOrbitEnvUniformRowsModRaw (tk f bw : ℕ) (rowsH : List ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (ind : ℕ → ℕ) (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  loadBoolNatList (buildOrbitInputRowsSM tk f bw rowsH S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
    checkOrbitEnvUniformFromTwMod tk S wbsMod tw rows thetas

def checkOrbitEnvBlocksPureRowsMod (tk f bw : ℕ) (rowsH : List ℕ) (S : Cyclo43.CycloToom.CycloSpec)
    (wbsMod : List (List ℕ)) (ind : ℕ → ℕ)
    (blocks : List (List ℕ × List (List ℤ))) (thetas : List ℕ) : Bool :=
  let Sm := tierModS tk; let W := tierModW tk; let cap := orbitCap tk
  loadList ((List.range Sm).map fun j => stitchBandsF W (subLensMod tk j) (wbsMod.getD j []) thetas) fun thrWs =>
  loadBoolNatList (buildOrbitInputRowsSM tk f bw rowsH S ind) fun a1 =>
  loadTower7SM (buildTower7SM S tk a1) fun tw =>
  withModCtx tk fun ctx =>
    blocks.all fun blk =>
      loadQuadModList (blk.1.map fun k => quadAtModWith tk ctx tw k) fun qvals =>
        let pairs := blk.1.zip qvals
        let lookup (k : ℕ) : QuadMod :=
          match pairs.find? (fun p => p.1 == k) with
          | some p => p.2
          | none => ⟨[], [], [], []⟩
        let qs := (List.range S.d).map lookup
        blk.2.all fun row =>
          decide (row.length = S.d) &&
          orbitRowModOKF W Sm cap (listMax thetas) ctx.os thrWs qs ctx.bias row

def mkEnvOrbitUniformRowsMod {tk f bw : ℕ} (H : CondHistRows tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetas : List ℕ)
    (hok : checkOrbitEnvUniformRowsModRaw tk f bw H.rows S (wbsModValOf tk) ind rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniformMod H.toCondHist hbw25 hfw S hv L ind hhom rows thetas (by
    unfold checkOrbitEnvUniformRowsModRaw at hok; unfold checkOrbitEnvUniformModRaw
    simp only [loadBoolNatList_eq, loadTower7SM_eq] at hok ⊢
    rw [← buildOrbitInputRowsSM_eq H S ind]; exact hok) hbw8

def mkEnvOrbitUniformFromTwRowsMod {tk f bw : ℕ} (H : CondHistRows tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInputRowsSM tk f bw H.rows S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val)) (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val)) (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val)) (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ)
    (tw : Tower7SM) (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hok : checkOrbitEnvUniformFromTwMod tk S (wbsModValOf tk) tw rows thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitUniformFromTwMod H.toCondHist hbw25 hfw S hv L ind hhom
    ⟨c1.val, c1.eq.trans (buildOrbitInputRowsSM_eq H S ind)⟩ c2 c3 c4 c5 c6 c7 rows thetas tw htwDef hok hbw8

def mkEnvOrbitBlocksRowsMod {tk f bw : ℕ} (H : CondHistRows tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (c1 : CacheVal (buildOrbitInputRowsSM tk f bw H.rows S ind))
    (c2 : CacheVal (towerA2SM S tk c1.val)) (c3 : CacheVal (towerA3SM S tk c1.val c2.val))
    (c4 : CacheVal (towerA4 S tk c2.val)) (c5 : CacheVal (towerA5 S tk c2.val c3.val))
    (c6 : CacheVal (towerA6 S tk c3.val)) (c7 : CacheVal (towerA7 S tk c3.val c4.val))
    (rows : List (List ℤ)) (thetas : List ℕ) (blocks : List (List ℕ × List (List ℤ)))
    (hth : thetas.length = (tierLens tk).length) (hcov : blocksCoverOK S.d rows blocks = true)
    (tw : Tower7SM) (htwDef : tw = ⟨c1.val, c2.val, c3.val, c4.val, c5.val, c6.val, c7.val⟩)
    (hblks : ∀ blk ∈ blocks, checkBlockMod tk S.d (wbsModValOf tk) tw blk.1 blk.2 thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitBlocksMod H.toCondHist hbw25 hfw S hv L ind hhom
    ⟨c1.val, c1.eq.trans (buildOrbitInputRowsSM_eq H S ind)⟩ c2 c3 c4 c5 c6 c7 rows thetas blocks hth hcov tw htwDef hblks hbw8

def mkEnvOrbitBlocksPureRowsMod {tk f bw : ℕ} (H : CondHistRows tk f bw) (hbw25 : bw ≤ 25) (hfw : f ∣ wheel43)
    (S : Cyclo43.CycloToom.CycloSpec) (hv : Cyclo43.CycloToom.validSpec S = true)
    (L : ℕ) (ind : ℕ → ℕ) (hhom : homCheck S f L ind = true)
    (rows : List (List ℤ)) (thetas : List ℕ) (blocks : List (List ℕ × List (List ℤ)))
    (hth : thetas.length = (tierLens tk).length) (hcov : blocksCoverOK S.d rows blocks = true)
    (hok : checkOrbitEnvBlocksPureRowsMod tk f bw H.rows S (wbsModValOf tk) ind blocks thetas = true)
    (hbw8 : 8 ≤ bw := by decide) : EnvOrbit tk :=
  mkEnvOrbitBlocksPureMod H.toCondHist hbw25 hfw S hv L ind hhom rows thetas blocks hth hcov (by
    unfold checkOrbitEnvBlocksPureRowsMod at hok; unfold checkOrbitEnvBlocksPureMod
    simp only [loadList_eq, loadBoolNatList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq] at hok ⊢
    rw [← buildOrbitInputRowsSM_eq H S ind]; exact hok) hbw8

end Task4791Tiers
