import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01P3

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


theorem unpackModT1From72_eq {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig 0 specs)
    (n72 b0 nMax maxSpan bPageLo nPages dTile off skip0 lenB : ℕ)
    (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hfe_rng : ∀ r < lenB, b0 ≤ (off + r) / 256 ∧ (off + r) / 256 < b0 + nMax ∧
      b0 ≤ (off + r + 1) / 256 ∧ (off + r + 1) / 256 < b0 + nMax)
    (hoff_pos : ∀ r < lenB, 1 ≤ off + r)
    (hoff_pg : off = 256 * bPageLo + skip0)
    (hcov : skip0 + lenB ≤ nPages * 2 ^ (8 + dTile))
    (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (chunkMeta : List (ℕ × ℕ)) (chunkBanks : List (List ℕ))
    (hcm_len : chunkMeta.length ≤ 256)
    (hcb_len : chunkBanks.length = chunkMeta.length)
    (hcm_sum : (chunkMeta.map Prod.snd).sum = nPages)
    (hcm_pos : ∀ c < chunkMeta.length,
      0 < (chunkMeta.getD c (0, 0)).2 ∧
      (chunkMeta.getD c (0, 0)).1 = bPageLo + ((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile)
    (hcb_spec : ∀ c < chunkMeta.length,
      let (bC, nPC) := chunkMeta.getD c (0, 0)
      let bk := chunkBanks.getD c []
      bk.length = groups.length ∧
      (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + dTile),
        ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < groups.length, bk.getD idx 0 =
        word (2 ^ 72) (nPC * 2 ^ (8 + dTile)) (fun r =>
          slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (groups.getD idx []))) ∧
      (∀ r < nPC * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r)) ≤ maxSpan))
    (q baseGrp gi : ℕ) (hmem : (q, baseGrp, gi) ∈ specs)
    (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (hbij_units : ∀ i < 2 * dims.prod * h, 1 ≤ unitElem q dims h genVals i ∧ unitElem q dims h genVals i < q)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (hmod_chk : checkModPackSlots q baseGrp dims h genVals groups modGroups modSlots = true) :
    let T1 := unpackModT1From72 dTile skip0 lenB (chunkMeta.map Prod.snd) chunkBanks modGroups modSlots
    T1.length = 2 * dims.prod * h ∧
    (∀ i < 2 * dims.prod * h,
      T1.getD i 0 = word (2 ^ 27) lenB (fun r => count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r)) ∧
      ∀ r < lenB, count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r) < 256) := by
  dsimp only
  unfold unpackModT1From72
  rw [fBeq_eq, fBeq_eq, fBeq_eq, forceTables_eq, forceListF_eq, forceTablesStrict_eq]
  obtain ⟨hmg_lt, hms_len, hms_spec⟩ := checkModPackSlots_sound q baseGrp dims h genVals groups modGroups modSlots hmod_chk
  let seed := atIndex (atIndex unit 256)
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  have hrowBase : rowBase = 2 ^ (8 + dTile) := by simp [rowBase, Nat.shiftLeft_eq]
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  have hpSub_pos : 0 < pSub := by
    dsimp [pSub]; split_ifs <;> omega
  have hlenB_le_pSub : lenB ≤ 2 ^ pSub := by
    dsimp [pSub]
    by_cases h1 : lenB ≤ 1
    · rw [ite_eq_left (Nat.ble_eq.mpr h1)]; omega
    · have hb : Nat.ble lenB 1 = false := by rw [Bool.eq_false_iff]; intro hx; exact h1 (Nat.ble_eq.mp hx)
      rw [ite_eq_right (by simp [hb])]
      have h1pos : 1 ≤ lenB := by omega
      have hne0 : lenB - 1 ≠ 0 := by omega
      have hlt : lenB - 1 < 2 ^ (Nat.log2 (lenB - 1) + 1) := (Nat.log2_lt hne0).mp (Nat.lt_succ_self _)
      change lenB ≤ 2 ^ (Nat.log2 (lenB - 1) + 1)
      exact Nat.le_trans (by omega) (Nat.succ_le_of_lt hlt)
  have hsp_all : ∀ c < chunkMeta.length, ∀ r < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r + 1)) -
        clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r)) ≤ maxSpan :=
    fun c hc => (hcb_spec c hc).2.2.2
  have hc_lt255_all : ∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * bPageLo + r + 1)) -
        clampEdge (fastEdge unit seed (256 * bPageLo + r)) ≤ maxSpan := by
    have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
        pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
        ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
          pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
      intro cm
      induction cm with
      | nil => intro pos hpos; simp at hpos
      | cons p rest ih =>
        intro pos hpos
        simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
        by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
        · exact ⟨0, by simp, pos, hp_lt, by simp⟩
        · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
          refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
          omega
    intro r hr
    rw [← hcm_sum] at hr
    obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
    have hcm_c := hcm_pos c hc
    have hidx_eq : 256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [hcm_c.2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    simpa [hidx_eq] using hsp_all c hc r' hr'
  have hslot_lt6 : ∀ gIdx < groups.length, ∀ sIdx < (groups.getD gIdx []).length,
      ∀ r < nPages * 2 ^ (8 + dTile),
        let sl := (groups.getD gIdx []).getD sIdx (0, 0)
        ((batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6 := by
    intro gIdx hgIdx sIdx hsIdx r hr
    have hc0 : ∃ c < chunkMeta.length, ∃ r' < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
        256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
          pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
          ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
            pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
        intro cm
        induction cm with
        | nil => intro pos hpos; simp at hpos
        | cons p rest ih =>
          intro pos hpos
          simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
          by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
          · exact ⟨0, by simp, pos, hp_lt, by simp⟩
          · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
            refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
            omega
      rw [← hcm_sum] at hr
      obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
      refine ⟨c, hc, r', hr', ?_⟩
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [(hcm_pos c hc).2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    rcases hc0 with ⟨c, hc, r', hr', hidx_eq⟩
    rw [hidx_eq]
    have hg_mem : groups.getD gIdx [] ∈ groups := getD_mem_of_lt groups [] hgIdx
    have hsl_mem : (groups.getD gIdx []).getD sIdx (0, 0) ∈ groups.getD gIdx [] :=
      getD_mem_of_lt (groups.getD gIdx []) (0, 0) hsIdx
    exact (hcb_spec c hc).2.1 (groups.getD gIdx []) hg_mem _ hsl_mem r' hr'
  have hslot_lt72 : ∀ gIdx < groups.length, ∀ r < nPages * 2 ^ (8 + dTile),
      slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []) < 2 ^ 72 := by
    intro gIdx hgIdx r hr
    have hg_mem : groups.getD gIdx [] ∈ groups := getD_mem_of_lt groups [] hgIdx
    have hglen := (hgs _ hg_mem).1
    unfold slotRowVal
    refine lt_of_lt_of_le (packSlotVal_lt _ (256 * bPageLo + r) (groups.getD gIdx []) 0 ?_ (by omega)) ?_
    · intro sl hsl
      rcases List.getElem_of_mem hsl with ⟨sIdx, hsIdx, hget⟩
      have hgetD : (groups.getD gIdx []).getD sIdx (0, 0) = sl := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsIdx, Option.getD_some]; exact hget
      rw [← hgetD]
      exact hslot_lt6 gIdx hgIdx sIdx hsIdx r hr
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmerged_eq : ∀ gIdx < groups.length,
      mergeOneGroupSlice72 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) rowBase
        (chunkMeta.map Prod.snd) chunkBanks gIdx =
      word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
    intro gIdx hgIdx
    unfold mergeOneGroupSlice72
    rw [fBeq_eq]
    have hpairs_len : ((chunkMeta.map Prod.snd).zip chunkBanks).length ≤ 2 ^ 8 := by
      rw [List.length_zip, List.length_map, hcb_len, min_self]
      exact hcm_len.trans (by decide)
    have hmap_len : (((chunkMeta.map Prod.snd).zip chunkBanks).map fun (nP, bk) => (Nat.mul nP rowBase, bk.getD gIdx 0)).length ≤ 2 ^ 8 := by
      simpa using hpairs_len
    rw [merge72Tree_eq 8 _ hmap_len]
    have hcw := concatWord72_word rowBase (chunkMeta.map Prod.snd)
      (chunkBanks.map fun bk => bk.getD gIdx 0) (256 * bPageLo)
      (fun r => slotRowVal specs seed unit r (groups.getD gIdx []))
      (by simp [hcb_len]) fun idx hidx => by
        simp only [List.length_map] at hidx
        have hch := hcb_spec idx hidx
        have hcm_i := hcm_pos idx hidx
        rcases hcm_at : chunkMeta.getD idx (0, 0) with ⟨bC, nPC⟩
        rw [hcm_at] at hch hcm_i
        dsimp only at hch hcm_i
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : idx < chunkBanks.length),
          Option.map_some, Option.getD_some]
        have hch_get : chunkBanks[idx]'(by omega) = chunkBanks.getD idx [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < chunkBanks.length), Option.getD_some]
        have hnP_get : (chunkMeta.map Prod.snd).getD idx 0 = nPC := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hcm_at
          rw [hcm_at]
        rw [hch_get, hch.2.2.1 gIdx hgIdx, hnP_get, hrowBase]
        apply word_congr; intro r _
        rw [hcm_i.2]
        have h256 : 256 * (bPageLo + ((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) + r =
            256 * bPageLo + ((chunkMeta.map Prod.snd).take idx).sum * 2 ^ (8 + dTile) + r := by
          have hmt : (chunkMeta.map Prod.snd).take idx = (chunkMeta.take idx).map Prod.snd := by simp
          rw [hmt]
          have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
          rw [Nat.mul_add,
            show 256 * (((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take idx).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
            h256']
        rw [h256]
    have hzip_map : ∀ (ps : List ℕ) (bks : List (List ℕ)), ps.length = bks.length →
        ((ps.zip bks).map fun (nP, bk) => (Nat.mul nP rowBase, bk.getD gIdx 0)) =
        ((ps.zip (bks.map fun bk => bk.getD gIdx 0)).map fun (nP, w) => (nP * rowBase, w)) := by
      intro ps
      induction ps with
      | nil => intro bks hL; cases bks <;> simp at hL ⊢
      | cons p ps ih =>
        intro bks hL
        cases bks with
        | nil => simp at hL
        | cons bk bks =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
          simp only [List.zip_cons_cons, List.map_cons]
          exact congrArg ((p * rowBase, bk.getD gIdx 0) :: ·) (ih bks hL)
    rw [hzip_map (chunkMeta.map Prod.snd) chunkBanks (by simp [hcb_len]), hcw, hcm_sum, hrowBase]
    have hshr : Nat.shiftRight (word (2 ^ 72) (nPages * 2 ^ (8 + dTile))
        (fun r => slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []))) (Nat.mul 72 skip0) =
        word (2 ^ 72) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB)))
          (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
      change (word (2 ^ 72) (nPages * 2 ^ (8 + dTile)) _) >>> (72 * skip0) = _
      conv_lhs =>
        rw [show nPages * 2 ^ (8 + dTile) = skip0 + (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) by omega]
      rw [shiftRight_mul_word_split 72 skip0 _ _ (fun r hr => hslot_lt72 gIdx hgIdx r (by omega))]
      apply word_congr; intro r _; rw [hoff_pg, Nat.add_assoc]
    rw [hshr]
    change _ &&& ((1 <<< (72 * lenB)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix_s1 72 (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) lenB _ (by omega)
      fun r hr => by rw [hoff_pg, Nat.add_assoc]; exact hslot_lt72 gIdx hgIdx (skip0 + r) (by omega)
  let mergedWords := modGroups.map fun gIdx =>
    mergeOneGroupSlice72 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) rowBase
      (chunkMeta.map Prod.snd) chunkBanks gIdx
  refine ⟨by simp [hms_len], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hms_len ▸ hi), Option.map_some, Option.getD_some]
  have hms_get : modSlots[i]'(hms_len ▸ hi) = modSlots.getD i (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms_len ▸ hi), Option.getD_some]
  rw [hms_get]
  have hms_i := hms_spec i hi
  set a := unitElem q dims h genVals i
  set grp := baseGrp + (a - 1) / 3
  rcases hsl_p : modSlots.getD i (0, 0) with ⟨locG, sIdx⟩
  rw [hsl_p] at hms_i
  rcases hms_i with ⟨hlocG, hsIdx, hsl_eq⟩
  set gIdx := modGroups.getD locG 0
  have hgIdx_lt : gIdx < groups.length := hmg_lt _ (getD_mem_of_lt modGroups 0 hlocG)
  have ha_bd := hbij_units i hi
  obtain ⟨hq1, _, hgi_eq, hbg_le⟩ := specsContig_mem_props 0 specs hc hmem
  have hgp_lt : (a - 1) / 3 < gi := by rw [hgi_eq]; omega
  have hgi_lt : grp < 3 * n72 := by dsimp [grp]; omega
  have hcount_lt_and_eq : ∀ r < lenB,
      count q wheel B0 (logBin M) 1 a (off + r) =
        ((slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) >>> (6 * sIdx)) % 2 ^ 6 ∧
      count q wheel B0 (logBin M) 1 a (off + r) < 64 := fun r hr => by
    have hsp_r : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) ≤ maxSpan := by
      simpa [hoff_pg, Nat.add_assoc] using hc_lt255_all (skip0 + r) (by omega)
    have hcc_lt255 : ∀ b < q, cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b < 255 := fun b _ => by
      have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b (by omega)
      have hnd := Nat.div_le_of_le_mul (hsp_r.trans ((hqSpan q baseGrp gi hmem).2.trans (le_of_eq (mul_comm 253 q))))
      omega
    have hrng := hfe_rng r hr
    have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
    have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
    have hcr := cell_row_s1 B0_pos ha_bd.2 (hoff_pos r hr) hfe0 hfe1
    have hslot_val_lt6 := hslot_lt6 gIdx hgIdx_lt sIdx hsIdx (skip0 + r) (by omega)
    rw [← Nat.add_assoc, ← hoff_pg, hsl_eq] at hslot_val_lt6
    have hslot_ext := packSlotVal_extract (fun ch r =>
        ((batchCellGroupVal specs seed unit r (3 * ch) +
          2 ^ 24 * batchCellGroupVal specs seed unit r (3 * ch + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit r (3 * ch + 2)))) (off + r)
      (groups.getD gIdx []) sIdx hsIdx fun sl hsl => by
        rcases List.getElem_of_mem hsl with ⟨k, hk, hgk⟩
        have hkD : (groups.getD gIdx []).getD k (0, 0) = sl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hgk
        rw [← hkD]
        simpa [hoff_pg, Nat.add_assoc] using hslot_lt6 gIdx hgIdx_lt k hk (skip0 + r) (by omega)
    change (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (6 * sIdx)) % 2 ^ 6 = _ at hslot_ext
    rw [hsl_eq] at hslot_ext
    have hch_eq : (((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8) =
        count q wheel B0 (logBin M) 1 a (off + r) := by
      have hb_lt24 : ∀ l < 3, batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + l) < 2 ^ 24 := fun l _ =>
        batchCellGroupVal_lt specs seed unit (off + r) (3 * (grp / 3) + l) maxSpan hsp_r hqSpan
      have hgrp_eq3 : 3 * (grp / 3) + grp % 3 = grp := Nat.div_add_mod grp 3
      have hgrp_mod3 : grp % 3 < 3 := Nat.mod_lt _ (by decide)
      have hl3 : (a - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      have h24_mod := lane24_of_triple
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2))
        (grp % 3) (hb_lt24 0 (by decide)) (hb_lt24 1 (by decide)) (hb_lt24 2 (by decide)) hgrp_mod3
      have h24_eq : (if grp % 3 = 0 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3))
          else if grp % 3 = 1 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1)
          else batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) =
          batchCellGroupVal specs seed unit (off + r) grp := by
        rcases (by omega : grp % 3 = 0 ∨ grp % 3 = 1 ∨ grp % 3 = 2) with hgm | hgm | hgm
        · simp only [hgm, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; congr 1; omega
      rw [h24_eq] at h24_mod
      have hlane_sh : ((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8 =
          (batchCellGroupVal specs seed unit (off + r) grp >>> (8 * ((a - 1) % 3))) % 2 ^ 8 := by
        rw [Nat.shiftRight_add]
        simp only [Nat.shiftRight_eq_div_pow] at h24_mod ⊢
        have hsplt : 2 ^ 24 = (2 ^ 8 * 2 ^ (24 - 8 * ((a - 1) % 3) - 8)) * 2 ^ (8 * ((a - 1) % 3)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [← h24_mod, hsplt, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      rw [hlane_sh]
      unfold batchCellGroupVal
      dsimp only
      by_cases h0 : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) = 0
      · rw [ite_eq_left h0, ← hcr]
        change (0 >>> (8 * ((a - 1) % 3))) % 2 ^ 8 = cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
          (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) a
        rw [h0]; simp [cellCount]
      · rw [ite_eq_right h0]
        dsimp [grp]
        rw [(batchGroupCell_spec 0 specs hc _ _ (baseGrp + (a - 1) / 3)).2 q baseGrp gi hmem (Nat.le_add_right _ _) (by omega)]
        simp only [Nat.add_sub_cancel_left]
        dsimp only [group24]
        have hl3 : (a - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
        have ha_div_mod : 3 * ((a - 1) / 3) + (a - 1) % 3 + 1 = a := by
          have := Nat.div_add_mod (a - 1) 3; omega
        refine (lane8_of_triple _ _ _ ((a - 1) % 3) ?_ ?_ ?_ hl3).trans ?_
        · split_ifs with h1; exact (hcc_lt255 _ h1).trans (by decide); decide
        · split_ifs with h2; exact (hcc_lt255 _ h2).trans (by decide); decide
        · split_ifs with h3; exact (hcc_lt255 _ h3).trans (by decide); decide
        · rcases (by omega : (a - 1) % 3 = 0 ∨ (a - 1) % 3 = 1 ∨ (a - 1) % 3 = 2) with hm3 | hm3 | hm3
          · simp only [hm3, ↓reduceIte]
            have h1 : 3 * ((a - 1) / 3) + 1 < q := by omega
            rw [ite_eq_left h1, ← hcr]; congr 1; omega
          · simp only [hm3, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            have h2 : 3 * ((a - 1) / 3) + 1 + 1 < q := by omega
            rw [ite_eq_left h2, ← hcr]; congr 1; omega
          · simp only [hm3, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have h3 : 3 * ((a - 1) / 3) + 1 + 2 < q := by omega
            rw [ite_eq_left h3, ← hcr]; congr 1; omega
    refine ⟨(hslot_ext.trans hch_eq).symm, ?_⟩
    rw [← hch_eq]
    exact hslot_val_lt6
  refine ⟨?_, fun r hr => (hcount_lt_and_eq r hr).2.trans (by decide)⟩
  unfold unpackSlotFromTriple27
  dsimp only
  have htr_get : (mergedWords.map fun wG => unpackGroupTriples27 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 24)
      (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) wG).getD locG (0, 0, 0) =
      unpackGroupTriples27 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 24)
        (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) (mergedWords.getD locG 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [mergedWords]; exact hlocG), Option.map_some, Option.getD_some]
    have hwg_d : mergedWords[locG]'(by simp [mergedWords]; exact hlocG) = mergedWords.getD locG 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mergedWords]; exact hlocG), Option.getD_some]
    rw [hwg_d]
  have hwg_eq : mergedWords.getD locG 0 =
      word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlocG, Option.map_some, Option.getD_some]
    have hg_eq : modGroups[locG]'hlocG = gIdx := by
      dsimp only [gIdx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlocG, Option.getD_some]
    rw [hg_eq]
    exact hmerged_eq gIdx hgIdx_lt
  let Fslot : ℕ → ℕ := fun r => if r < lenB then slotRowVal specs seed unit (off + r) (groups.getD gIdx []) else 0
  have hwg_ext : word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) =
      word (2 ^ 72) (2 ^ pSub) Fslot := by
    rw [word_congr (2 ^ 72) lenB _ Fslot fun r hr => by dsimp [Fslot]; rw [ite_eq_left hr]]
    exact word_zero_tail (2 ^ 72) lenB (2 ^ pSub) Fslot hlenB_le_pSub fun k hk _ => by
      dsimp [Fslot]; rw [ite_eq_right (by omega)]
  have hFslot_lt : ∀ r < 2 ^ pSub, Fslot r < 2 ^ 72 := fun r _ => by
    dsimp [Fslot]; split_ifs with hr
    · simpa [hoff_pg, Nat.add_assoc] using hslot_lt72 gIdx hgIdx_lt (skip0 + r) (by omega)
    · positivity
  have hm24 : Bmor10797aCore.Stage1Bridge.blockMask pSub 72 24 = word (2 ^ 72) (2 ^ pSub) (fun _ => 2 ^ 24 - 1) :=
    Bmor10797aCore.Stage1Bridge.blockMask_eq pSub 72 24 (by decide) (by decide)
  have hm6_27 : Bmor10797aCore.Stage1Bridge.blockMask pSub 27 6 = word (2 ^ 27) (2 ^ pSub) (fun _ => 2 ^ 6 - 1) :=
    Bmor10797aCore.Stage1Bridge.blockMask_eq pSub 27 6 (by decide) (by decide)
  have hsIdx_lt12 : sIdx < 12 := lt_of_lt_of_le hsIdx (hgs _ (getD_mem_of_lt groups [] hgIdx_lt)).1
  rw [htr_get, hwg_eq, hwg_ext]
  set tr := unpackGroupTriples27 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 24)
    (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) (word (2 ^ 72) (2 ^ pSub) Fslot)
  have hw27_eq : (if Nat.beq (Nat.div sIdx 4) 0 then tr.1 else if Nat.beq (Nat.div sIdx 4) 1 then tr.2.1 else tr.2.2) =
      word (2 ^ 27) (2 ^ pSub) (fun r => (Fslot r >>> (24 * (sIdx / 4))) % 2 ^ 24) := by
    rcases (by omega : sIdx / 4 = 0 ∨ sIdx / 4 = 1 ∨ sIdx / 4 = 2) with hq4 | hq4 | hq4
    · have hbq0 : Nat.beq (Nat.div sIdx 4) 0 = true := by change Nat.beq (sIdx / 4) 0 = true; rw [hq4]; rfl
      rw [hbq0, if_pos rfl]; dsimp only [tr, unpackGroupTriples27]
      rw [trZBeq_eq, trZ_eq, hm24,
        show Nat.land (word (2 ^ 72) (2 ^ pSub) Fslot) (word (2 ^ 72) (2 ^ pSub) (fun _ => 2 ^ 24 - 1)) =
          word (2 ^ 72) (2 ^ pSub) (fun r => (Fslot r >>> 0) % 2 ^ 24) from by
            simpa using extractSlice_word 72 0 24 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 27 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq4, Nat.mul_zero]
    · have hbq0 : Nat.beq (Nat.div sIdx 4) 0 = false := by change Nat.beq (sIdx / 4) 0 = false; rw [hq4]; rfl
      have hbq1 : Nat.beq (Nat.div sIdx 4) 1 = true := by change Nat.beq (sIdx / 4) 1 = true; rw [hq4]; rfl
      rw [hbq0, if_neg Bool.false_ne_true, hbq1, if_pos rfl]; dsimp only [tr, unpackGroupTriples27]
      rw [trZBeq_eq, trZ_eq, hm24]
      change trim (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) (Nat.land ((word (2 ^ 72) (2 ^ pSub) Fslot) >>> 24) _) = _
      rw [extractSlice_word 72 24 24 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 27 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq4, Nat.mul_one]
    · have hbq0 : Nat.beq (Nat.div sIdx 4) 0 = false := by change Nat.beq (sIdx / 4) 0 = false; rw [hq4]; rfl
      have hbq1 : Nat.beq (Nat.div sIdx 4) 1 = false := by change Nat.beq (sIdx / 4) 1 = false; rw [hq4]; rfl
      rw [hbq0, if_neg Bool.false_ne_true, hbq1, if_neg Bool.false_ne_true]; dsimp only [tr, unpackGroupTriples27]
      rw [trZBeq_eq, trZ_eq, hm24]
      change trim (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) (Nat.land ((word (2 ^ 72) (2 ^ pSub) Fslot) >>> 48) _) = _
      rw [extractSlice_word 72 48 24 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 27 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq4]
  rw [hw27_eq, hm6_27]
  change Nat.land ((word (2 ^ 27) (2 ^ pSub) _) >>> (6 * (sIdx % 4))) _ = _
  rw [extractSlice_word 27 (6 * (sIdx % 4)) 6 (2 ^ pSub) _ (by decide)
    (by have := Nat.mod_lt sIdx (by decide : 0 < 4); omega)
    (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]
  rw [word_congr (2 ^ 27) (2 ^ pSub) _ (fun r => (Fslot r >>> (6 * sIdx)) % 2 ^ 6) fun r _ => by
    rw [extract6_of_extract24 (Fslot r) (sIdx / 4) (sIdx % 4) (Nat.mod_lt sIdx (by decide)),
      show 4 * (sIdx / 4) + sIdx % 4 = sIdx by omega]]
  have hfn_eq : (fun r => (Fslot r >>> (6 * sIdx)) % 2 ^ 6) =
      (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0) := by
    funext r
    dsimp [Fslot]
    split_ifs with hr
    · exact (hcount_lt_and_eq r hr).1.symm
    · simp
  rw [hfn_eq]
  symm
  rw [word_congr (2 ^ 27) lenB _ (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0)
    fun r hr => (ite_eq_left hr).symm]
  exact word_zero_tail (2 ^ 27) lenB (2 ^ pSub) _ hlenB_le_pSub fun k hk _ => ite_eq_right (by omega)


-- ============================================================
-- Direct 72 -> 4x18 -> 21-bit Unpacker
-- ============================================================

def unpackGroupQuads21 (mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (wG : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (trZBeq tbl21 (Nat.land wG mask18),
   trZBeq tbl21 (Nat.land (Nat.shiftRight wG 18) mask18),
   trZBeq tbl21 (Nat.land (Nat.shiftRight wG 36) mask18),
   trZBeq tbl21 (Nat.land (Nat.shiftRight wG 54) mask18))


def unpackSlotFromQuad21 (mask6_21 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ)) (locG sIdx : ℕ) : ℕ :=
  let qd := quads.getD locG (0, 0, 0, 0)
  let q3 := Nat.div sIdx 3
  let w21 :=
    if Nat.beq q3 0 then qd.1
    else if Nat.beq q3 1 then qd.2.1
    else if Nat.beq q3 2 then qd.2.2.1
    else qd.2.2.2
  Nat.land (Nat.shiftRight w21 (Nat.mul 6 (Nat.mod sIdx 3))) mask6_21


def unpackModT1From72_21 (dTile skip0 lenB : ℕ) (chunkPages : List ℕ) (chunkBanks : List (List ℕ))
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : List ℕ :=
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  @fBeq (List ℕ) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) fun maskLen72 =>
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 18) fun mask18 =>
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6) fun mask6_21 =>
  @forceTables (List ℕ) (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) fun tbl21 =>
  let mergedWords := modGroups.map fun gIdx => mergeOneGroupSlice72 skip0 maskLen72 rowBase chunkPages chunkBanks gIdx
  @forceListF (List ℕ) mergedWords fun mergedWords' =>
  let quads := mergedWords'.map fun wG => unpackGroupQuads21 mask18 tbl21 wG
  modSlots.map fun (locG, sIdx) => unpackSlotFromQuad21 mask6_21 quads locG sIdx


private theorem extract6_of_extract18 (x q3 r3 : ℕ) (hr3 : r3 < 3) :
    (((x >>> (18 * q3)) % 2 ^ 18) >>> (6 * r3)) % 2 ^ 6 = (x >>> (6 * (3 * q3 + r3))) % 2 ^ 6 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ht : t < 6
  · have h18 : 6 * r3 + t < 18 := by omega
    have hadd : 18 * q3 + (6 * r3 + t) = 6 * (3 * q3 + r3) + t := by ring
    simp [ht, h18, hadd]
  · simp [ht]


theorem unpackModT1From72_21_eq {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig 0 specs)
    (n72 b0 nMax maxSpan bPageLo nPages dTile off skip0 lenB : ℕ)
    (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hfe_rng : ∀ r < lenB, b0 ≤ (off + r) / 256 ∧ (off + r) / 256 < b0 + nMax ∧
      b0 ≤ (off + r + 1) / 256 ∧ (off + r + 1) / 256 < b0 + nMax)
    (hoff_pos : ∀ r < lenB, 1 ≤ off + r)
    (hoff_pg : off = 256 * bPageLo + skip0)
    (hcov : skip0 + lenB ≤ nPages * 2 ^ (8 + dTile))
    (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (chunkMeta : List (ℕ × ℕ)) (chunkBanks : List (List ℕ))
    (hcm_len : chunkMeta.length ≤ 256)
    (hcb_len : chunkBanks.length = chunkMeta.length)
    (hcm_sum : (chunkMeta.map Prod.snd).sum = nPages)
    (hcm_pos : ∀ c < chunkMeta.length,
      0 < (chunkMeta.getD c (0, 0)).2 ∧
      (chunkMeta.getD c (0, 0)).1 = bPageLo + ((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile)
    (hcb_spec : ∀ c < chunkMeta.length,
      let (bC, nPC) := chunkMeta.getD c (0, 0)
      let bk := chunkBanks.getD c []
      bk.length = groups.length ∧
      (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + dTile),
        ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < groups.length, bk.getD idx 0 =
        word (2 ^ 72) (nPC * 2 ^ (8 + dTile)) (fun r =>
          slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (groups.getD idx []))) ∧
      (∀ r < nPC * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r)) ≤ maxSpan))
    (q baseGrp gi : ℕ) (hmem : (q, baseGrp, gi) ∈ specs)
    (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (hbij_units : ∀ i < 2 * dims.prod * h, 1 ≤ unitElem q dims h genVals i ∧ unitElem q dims h genVals i < q)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (hmod_chk : checkModPackSlots q baseGrp dims h genVals groups modGroups modSlots = true) :
    let T1 := unpackModT1From72_21 dTile skip0 lenB (chunkMeta.map Prod.snd) chunkBanks modGroups modSlots
    T1.length = 2 * dims.prod * h ∧
    (∀ i < 2 * dims.prod * h,
      T1.getD i 0 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r)) ∧
      ∀ r < lenB, count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r) < 64) := by
  dsimp only
  unfold unpackModT1From72_21
  rw [fBeq_eq, fBeq_eq, fBeq_eq, forceTables_eq, forceListF_eq]
  obtain ⟨hmg_lt, hms_len, hms_spec⟩ := checkModPackSlots_sound q baseGrp dims h genVals groups modGroups modSlots hmod_chk
  let seed := atIndex (atIndex unit 256)
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  have hrowBase : rowBase = 2 ^ (8 + dTile) := by simp [rowBase, Nat.shiftLeft_eq]
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  have hpSub_pos : 0 < pSub := by
    dsimp [pSub]; split_ifs <;> omega
  have hlenB_le_pSub : lenB ≤ 2 ^ pSub := by
    dsimp [pSub]
    by_cases h1 : lenB ≤ 1
    · rw [ite_eq_left (Nat.ble_eq.mpr h1)]; omega
    · have hb : Nat.ble lenB 1 = false := by rw [Bool.eq_false_iff]; intro hx; exact h1 (Nat.ble_eq.mp hx)
      rw [ite_eq_right (by simp [hb])]
      have h1pos : 1 ≤ lenB := by omega
      have hne0 : lenB - 1 ≠ 0 := by omega
      have hlt : lenB - 1 < 2 ^ (Nat.log2 (lenB - 1) + 1) := (Nat.log2_lt hne0).mp (Nat.lt_succ_self _)
      change lenB ≤ 2 ^ (Nat.log2 (lenB - 1) + 1)
      exact Nat.le_trans (by omega) (Nat.succ_le_of_lt hlt)
  have hsp_all : ∀ c < chunkMeta.length, ∀ r < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r + 1)) -
        clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r)) ≤ maxSpan :=
    fun c hc => (hcb_spec c hc).2.2.2
  have hc_lt255_all : ∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * bPageLo + r + 1)) -
        clampEdge (fastEdge unit seed (256 * bPageLo + r)) ≤ maxSpan := by
    have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
        pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
        ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
          pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
      intro cm
      induction cm with
      | nil => intro pos hpos; simp at hpos
      | cons p rest ih =>
        intro pos hpos
        simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
        by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
        · exact ⟨0, by simp, pos, hp_lt, by simp⟩
        · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
          refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
          omega
    intro r hr
    rw [← hcm_sum] at hr
    obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
    have hcm_c := hcm_pos c hc
    have hidx_eq : 256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [hcm_c.2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    simpa [hidx_eq] using hsp_all c hc r' hr'
  have hslot_lt6 : ∀ gIdx < groups.length, ∀ sIdx < (groups.getD gIdx []).length,
      ∀ r < nPages * 2 ^ (8 + dTile),
        let sl := (groups.getD gIdx []).getD sIdx (0, 0)
        ((batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6 := by
    intro gIdx hgIdx sIdx hsIdx r hr
    have hc0 : ∃ c < chunkMeta.length, ∃ r' < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
        256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
          pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
          ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
            pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
        intro cm
        induction cm with
        | nil => intro pos hpos; simp at hpos
        | cons p rest ih =>
          intro pos hpos
          simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
          by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
          · exact ⟨0, by simp, pos, hp_lt, by simp⟩
          · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
            refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
            omega
      rw [← hcm_sum] at hr
      obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
      refine ⟨c, hc, r', hr', ?_⟩
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [(hcm_pos c hc).2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    rcases hc0 with ⟨c, hc, r', hr', hidx_eq⟩
    rw [hidx_eq]
    have hg_mem : groups.getD gIdx [] ∈ groups := getD_mem_of_lt groups [] hgIdx
    have hsl_mem : (groups.getD gIdx []).getD sIdx (0, 0) ∈ groups.getD gIdx [] :=
      getD_mem_of_lt (groups.getD gIdx []) (0, 0) hsIdx
    exact (hcb_spec c hc).2.1 (groups.getD gIdx []) hg_mem _ hsl_mem r' hr'
  have hslot_lt72 : ∀ gIdx < groups.length, ∀ r < nPages * 2 ^ (8 + dTile),
      slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []) < 2 ^ 72 := by
    intro gIdx hgIdx r hr
    have hg_mem : groups.getD gIdx [] ∈ groups := getD_mem_of_lt groups [] hgIdx
    have hglen := (hgs _ hg_mem).1
    unfold slotRowVal
    refine lt_of_lt_of_le (packSlotVal_lt _ (256 * bPageLo + r) (groups.getD gIdx []) 0 ?_ (by omega)) ?_
    · intro sl hsl
      rcases List.getElem_of_mem hsl with ⟨sIdx, hsIdx, hget⟩
      have hgetD : (groups.getD gIdx []).getD sIdx (0, 0) = sl := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsIdx, Option.getD_some]; exact hget
      rw [← hgetD]
      exact hslot_lt6 gIdx hgIdx sIdx hsIdx r hr
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmerged_eq : ∀ gIdx < groups.length,
      mergeOneGroupSlice72 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) rowBase
        (chunkMeta.map Prod.snd) chunkBanks gIdx =
      word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
    intro gIdx hgIdx
    unfold mergeOneGroupSlice72
    rw [fBeq_eq]
    have hpairs_len : ((chunkMeta.map Prod.snd).zip chunkBanks).length ≤ 2 ^ 8 := by
      rw [List.length_zip, List.length_map, hcb_len, min_self]
      exact hcm_len.trans (by decide)
    have hmap_len : (((chunkMeta.map Prod.snd).zip chunkBanks).map fun (nP, bk) => (Nat.mul nP rowBase, bk.getD gIdx 0)).length ≤ 2 ^ 8 := by
      simpa using hpairs_len
    rw [merge72Tree_eq 8 _ hmap_len]
    have hcw := concatWord72_word rowBase (chunkMeta.map Prod.snd)
      (chunkBanks.map fun bk => bk.getD gIdx 0) (256 * bPageLo)
      (fun r => slotRowVal specs seed unit r (groups.getD gIdx []))
      (by simp [hcb_len]) fun idx hidx => by
        simp only [List.length_map] at hidx
        have hch := hcb_spec idx hidx
        have hcm_i := hcm_pos idx hidx
        rcases hcm_at : chunkMeta.getD idx (0, 0) with ⟨bC, nPC⟩
        rw [hcm_at] at hch hcm_i
        dsimp only at hch hcm_i
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : idx < chunkBanks.length),
          Option.map_some, Option.getD_some]
        have hch_get : chunkBanks[idx]'(by omega) = chunkBanks.getD idx [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < chunkBanks.length), Option.getD_some]
        have hnP_get : (chunkMeta.map Prod.snd).getD idx 0 = nPC := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hcm_at
          rw [hcm_at]
        rw [hch_get, hch.2.2.1 gIdx hgIdx, hnP_get, hrowBase]
        apply word_congr; intro r _
        rw [hcm_i.2]
        have h256 : 256 * (bPageLo + ((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) + r =
            256 * bPageLo + ((chunkMeta.map Prod.snd).take idx).sum * 2 ^ (8 + dTile) + r := by
          have hmt : (chunkMeta.map Prod.snd).take idx = (chunkMeta.take idx).map Prod.snd := by simp
          rw [hmt]
          have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
          rw [Nat.mul_add,
            show 256 * (((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take idx).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
            h256']
        rw [h256]
    have hzip_map : ∀ (ps : List ℕ) (bks : List (List ℕ)), ps.length = bks.length →
        ((ps.zip bks).map fun (nP, bk) => (Nat.mul nP rowBase, bk.getD gIdx 0)) =
        ((ps.zip (bks.map fun bk => bk.getD gIdx 0)).map fun (nP, w) => (nP * rowBase, w)) := by
      intro ps
      induction ps with
      | nil => intro bks hL; cases bks <;> simp at hL ⊢
      | cons p ps ih =>
        intro bks hL
        cases bks with
        | nil => simp at hL
        | cons bk bks =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
          simp only [List.zip_cons_cons, List.map_cons]
          exact congrArg ((p * rowBase, bk.getD gIdx 0) :: ·) (ih bks hL)
    rw [hzip_map (chunkMeta.map Prod.snd) chunkBanks (by simp [hcb_len]), hcw, hcm_sum, hrowBase]
    have hshr : Nat.shiftRight (word (2 ^ 72) (nPages * 2 ^ (8 + dTile))
        (fun r => slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []))) (Nat.mul 72 skip0) =
        word (2 ^ 72) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB)))
          (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
      change (word (2 ^ 72) (nPages * 2 ^ (8 + dTile)) _) >>> (72 * skip0) = _
      conv_lhs =>
        rw [show nPages * 2 ^ (8 + dTile) = skip0 + (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) by omega]
      rw [shiftRight_mul_word_split 72 skip0 _ _ (fun r hr => hslot_lt72 gIdx hgIdx r (by omega))]
      apply word_congr; intro r _; rw [hoff_pg, Nat.add_assoc]
    rw [hshr]
    change _ &&& ((1 <<< (72 * lenB)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix_s1 72 (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) lenB _ (by omega)
      fun r hr => by rw [hoff_pg, Nat.add_assoc]; exact hslot_lt72 gIdx hgIdx (skip0 + r) (by omega)
  let mergedWords := modGroups.map fun gIdx =>
    mergeOneGroupSlice72 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) rowBase
      (chunkMeta.map Prod.snd) chunkBanks gIdx
  refine ⟨by simp [hms_len], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hms_len ▸ hi), Option.map_some, Option.getD_some]
  have hms_get : modSlots[i]'(hms_len ▸ hi) = modSlots.getD i (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms_len ▸ hi), Option.getD_some]
  rw [hms_get]
  have hms_i := hms_spec i hi
  set a := unitElem q dims h genVals i
  set grp := baseGrp + (a - 1) / 3
  rcases hsl_p : modSlots.getD i (0, 0) with ⟨locG, sIdx⟩
  rw [hsl_p] at hms_i
  rcases hms_i with ⟨hlocG, hsIdx, hsl_eq⟩
  set gIdx := modGroups.getD locG 0
  have hgIdx_lt : gIdx < groups.length := hmg_lt _ (getD_mem_of_lt modGroups 0 hlocG)
  have ha_bd := hbij_units i hi
  obtain ⟨hq1, _, hgi_eq, _⟩ := specsContig_mem_props 0 specs hc hmem
  have hcount_lt_and_eq : ∀ r < lenB,
      count q wheel B0 (logBin M) 1 a (off + r) =
        ((slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) >>> (6 * sIdx)) % 2 ^ 6 ∧
      count q wheel B0 (logBin M) 1 a (off + r) < 64 := fun r hr => by
    have hsp_r : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) ≤ maxSpan := by
      simpa [hoff_pg, Nat.add_assoc] using hc_lt255_all (skip0 + r) (by omega)
    have hcc_lt255 : ∀ b < q, cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b < 255 := fun b _ => by
      have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b (by omega)
      have hnd := Nat.div_le_of_le_mul (hsp_r.trans ((hqSpan q baseGrp gi hmem).2.trans (le_of_eq (mul_comm 253 q))))
      omega
    have hrng := hfe_rng r hr
    have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
    have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
    have hcr := cell_row_s1 B0_pos ha_bd.2 (hoff_pos r hr) hfe0 hfe1
    have hslot_val_lt6 := hslot_lt6 gIdx hgIdx_lt sIdx hsIdx (skip0 + r) (by omega)
    rw [← Nat.add_assoc, ← hoff_pg, hsl_eq] at hslot_val_lt6
    have hslot_ext := packSlotVal_extract (fun ch r =>
        ((batchCellGroupVal specs seed unit r (3 * ch) +
          2 ^ 24 * batchCellGroupVal specs seed unit r (3 * ch + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit r (3 * ch + 2)))) (off + r)
      (groups.getD gIdx []) sIdx hsIdx fun sl hsl => by
        rcases List.getElem_of_mem hsl with ⟨k, hk, hgk⟩
        have hkD : (groups.getD gIdx []).getD k (0, 0) = sl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hgk
        rw [← hkD]
        simpa [hoff_pg, Nat.add_assoc] using hslot_lt6 gIdx hgIdx_lt k hk (skip0 + r) (by omega)
    change (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (6 * sIdx)) % 2 ^ 6 = _ at hslot_ext
    rw [hsl_eq] at hslot_ext
    have hch_eq : (((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8) =
        count q wheel B0 (logBin M) 1 a (off + r) := by
      have hb_lt24 : ∀ l < 3, batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + l) < 2 ^ 24 := fun l _ =>
        batchCellGroupVal_lt specs seed unit (off + r) (3 * (grp / 3) + l) maxSpan hsp_r hqSpan
      have hgrp_eq3 : 3 * (grp / 3) + grp % 3 = grp := Nat.div_add_mod grp 3
      have hgrp_mod3 : grp % 3 < 3 := Nat.mod_lt _ (by decide)
      have h24_mod := lane24_of_triple
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2))
        (grp % 3) (hb_lt24 0 (by decide)) (hb_lt24 1 (by decide)) (hb_lt24 2 (by decide)) hgrp_mod3
      have h24_eq : (if grp % 3 = 0 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3))
          else if grp % 3 = 1 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1)
          else batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) =
          batchCellGroupVal specs seed unit (off + r) grp := by
        rcases (by omega : grp % 3 = 0 ∨ grp % 3 = 1 ∨ grp % 3 = 2) with hgm | hgm | hgm
        · simp only [hgm, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; congr 1; omega
      rw [h24_eq] at h24_mod
      have hlane_sh : ((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8 =
          (batchCellGroupVal specs seed unit (off + r) grp >>> (8 * ((a - 1) % 3))) % 2 ^ 8 := by
        rw [Nat.shiftRight_add]
        simp only [Nat.shiftRight_eq_div_pow] at h24_mod ⊢
        have hsplt : 2 ^ 24 = (2 ^ 8 * 2 ^ (24 - 8 * ((a - 1) % 3) - 8)) * 2 ^ (8 * ((a - 1) % 3)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [← h24_mod, hsplt, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      rw [hlane_sh]
      unfold batchCellGroupVal
      dsimp only
      by_cases h0 : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) = 0
      · rw [ite_eq_left h0, ← hcr]
        change (0 >>> (8 * ((a - 1) % 3))) % 2 ^ 8 = cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
          (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) a
        rw [h0]; simp [cellCount]
      · rw [ite_eq_right h0]
        dsimp [grp]
        rw [(batchGroupCell_spec 0 specs hc _ _ (baseGrp + (a - 1) / 3)).2 q baseGrp gi hmem (Nat.le_add_right _ _) (by omega)]
        simp only [Nat.add_sub_cancel_left]
        dsimp only [group24]
        have hl3 : (a - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
        refine (lane8_of_triple _ _ _ ((a - 1) % 3) ?_ ?_ ?_ hl3).trans ?_
        · split_ifs with h1; exact (hcc_lt255 _ h1).trans (by decide); decide
        · split_ifs with h2; exact (hcc_lt255 _ h2).trans (by decide); decide
        · split_ifs with h3; exact (hcc_lt255 _ h3).trans (by decide); decide
        · rcases (by omega : (a - 1) % 3 = 0 ∨ (a - 1) % 3 = 1 ∨ (a - 1) % 3 = 2) with hm3 | hm3 | hm3
          · simp only [hm3, ↓reduceIte]
            have h1 : 3 * ((a - 1) / 3) + 1 < q := by omega
            rw [ite_eq_left h1, ← hcr]; congr 1; omega
          · simp only [hm3, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            have h2 : 3 * ((a - 1) / 3) + 1 + 1 < q := by omega
            rw [ite_eq_left h2, ← hcr]; congr 1; omega
          · simp only [hm3, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have h3 : 3 * ((a - 1) / 3) + 1 + 2 < q := by omega
            rw [ite_eq_left h3, ← hcr]; congr 1; omega
    refine ⟨(hslot_ext.trans hch_eq).symm, ?_⟩
    rw [← hch_eq]
    exact hslot_val_lt6
  refine ⟨?_, fun r hr => (hcount_lt_and_eq r hr).2⟩
  unfold unpackSlotFromQuad21
  dsimp only
  have hqd_get : (mergedWords.map fun wG => unpackGroupQuads21 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 18)
      (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) wG).getD locG (0, 0, 0, 0) =
      unpackGroupQuads21 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 18)
        (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) (mergedWords.getD locG 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [mergedWords]; exact hlocG), Option.map_some, Option.getD_some]
    have hwg_d : mergedWords[locG]'(by simp [mergedWords]; exact hlocG) = mergedWords.getD locG 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mergedWords]; exact hlocG), Option.getD_some]
    rw [hwg_d]
  have hwg_eq : mergedWords.getD locG 0 =
      word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlocG, Option.map_some, Option.getD_some]
    have hg_eq : modGroups[locG]'hlocG = gIdx := by
      dsimp only [gIdx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlocG, Option.getD_some]
    rw [hg_eq]
    exact hmerged_eq gIdx hgIdx_lt
  let Fslot : ℕ → ℕ := fun r => if r < lenB then slotRowVal specs seed unit (off + r) (groups.getD gIdx []) else 0
  have hwg_ext : word (2 ^ 72) lenB (fun r => slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) =
      word (2 ^ 72) (2 ^ pSub) Fslot := by
    rw [word_congr (2 ^ 72) lenB _ Fslot fun r hr => by dsimp [Fslot]; rw [ite_eq_left hr]]
    exact word_zero_tail (2 ^ 72) lenB (2 ^ pSub) Fslot hlenB_le_pSub fun k hk _ => by
      dsimp [Fslot]; rw [ite_eq_right (by omega)]
  have hFslot_lt : ∀ r < 2 ^ pSub, Fslot r < 2 ^ 72 := fun r _ => by
    dsimp [Fslot]; split_ifs with hr
    · simpa [hoff_pg, Nat.add_assoc] using hslot_lt72 gIdx hgIdx_lt (skip0 + r) (by omega)
    · positivity
  have hm18 : Bmor10797aCore.Stage1Bridge.blockMask pSub 72 18 = word (2 ^ 72) (2 ^ pSub) (fun _ => 2 ^ 18 - 1) :=
    Bmor10797aCore.Stage1Bridge.blockMask_eq pSub 72 18 (by decide) (by decide)
  have hm6_21 : Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6 = word (2 ^ 21) (2 ^ pSub) (fun _ => 2 ^ 6 - 1) :=
    Bmor10797aCore.Stage1Bridge.blockMask_eq pSub 21 6 (by decide) (by decide)
  have hsIdx_lt12 : sIdx < 12 := lt_of_lt_of_le hsIdx (hgs _ (getD_mem_of_lt groups [] hgIdx_lt)).1
  rw [hqd_get, hwg_eq, hwg_ext]
  set qd := unpackGroupQuads21 (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 18)
    (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) (word (2 ^ 72) (2 ^ pSub) Fslot)
  have hw21_eq : (if Nat.beq (Nat.div sIdx 3) 0 then qd.1 else if Nat.beq (Nat.div sIdx 3) 1 then qd.2.1 else if Nat.beq (Nat.div sIdx 3) 2 then qd.2.2.1 else qd.2.2.2) =
      word (2 ^ 21) (2 ^ pSub) (fun r => (Fslot r >>> (18 * (sIdx / 3))) % 2 ^ 18) := by
    rcases (by omega : sIdx / 3 = 0 ∨ sIdx / 3 = 1 ∨ sIdx / 3 = 2 ∨ sIdx / 3 = 3) with hq3 | hq3 | hq3 | hq3
    · have hbq0 : Nat.beq (Nat.div sIdx 3) 0 = true := by change Nat.beq (sIdx / 3) 0 = true; rw [hq3]; rfl
      rw [hbq0, if_pos rfl]; dsimp only [qd, unpackGroupQuads21]
      rw [trZBeq_eq, trZ_eq, hm18,
        show Nat.land (word (2 ^ 72) (2 ^ pSub) Fslot) (word (2 ^ 72) (2 ^ pSub) (fun _ => 2 ^ 18 - 1)) =
          word (2 ^ 72) (2 ^ pSub) (fun r => (Fslot r >>> 0) % 2 ^ 18) from by
            simpa using extractSlice_word 72 0 18 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq3, Nat.mul_zero]
    · have hbq0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
      have hbq1 : Nat.beq (Nat.div sIdx 3) 1 = true := by change Nat.beq (sIdx / 3) 1 = true; rw [hq3]; rfl
      rw [hbq0, if_neg Bool.false_ne_true, hbq1, if_pos rfl]; dsimp only [qd, unpackGroupQuads21]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) (Nat.land ((word (2 ^ 72) (2 ^ pSub) Fslot) >>> 18) _) = _
      rw [extractSlice_word 72 18 18 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq3, Nat.mul_one]
    · have hbq0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
      have hbq1 : Nat.beq (Nat.div sIdx 3) 1 = false := by change Nat.beq (sIdx / 3) 1 = false; rw [hq3]; rfl
      have hbq2 : Nat.beq (Nat.div sIdx 3) 2 = true := by change Nat.beq (sIdx / 3) 2 = true; rw [hq3]; rfl
      rw [hbq0, if_neg Bool.false_ne_true, hbq1, if_neg Bool.false_ne_true, hbq2, if_pos rfl]; dsimp only [qd, unpackGroupQuads21]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) (Nat.land ((word (2 ^ 72) (2 ^ pSub) Fslot) >>> 36) _) = _
      rw [extractSlice_word 72 36 18 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq3]
    · have hbq0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
      have hbq1 : Nat.beq (Nat.div sIdx 3) 1 = false := by change Nat.beq (sIdx / 3) 1 = false; rw [hq3]; rfl
      have hbq2 : Nat.beq (Nat.div sIdx 3) 2 = false := by change Nat.beq (sIdx / 3) 2 = false; rw [hq3]; rfl
      rw [hbq0, if_neg Bool.false_ne_true, hbq1, if_neg Bool.false_ne_true, hbq2, if_neg Bool.false_ne_true]; dsimp only [qd, unpackGroupQuads21]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables pSub 21 72) (Nat.land ((word (2 ^ 72) (2 ^ pSub) Fslot) >>> 54) _) = _
      rw [extractSlice_word 72 54 18 (2 ^ pSub) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq pSub 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide)), hq3]
  rw [hw21_eq, hm6_21]
  change Nat.land ((word (2 ^ 21) (2 ^ pSub) _) >>> (6 * (sIdx % 3))) _ = _
  rw [extractSlice_word 21 (6 * (sIdx % 3)) 6 (2 ^ pSub) _ (by decide)
    (by have := Nat.mod_lt sIdx (by decide : 0 < 3); omega)
    (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]
  rw [word_congr (2 ^ 21) (2 ^ pSub) _ (fun r => (Fslot r >>> (6 * sIdx)) % 2 ^ 6) fun r _ => by
    rw [extract6_of_extract18 (Fslot r) (sIdx / 3) (sIdx % 3) (Nat.mod_lt sIdx (by decide)),
      show 3 * (sIdx / 3) + sIdx % 3 = sIdx by omega]]
  have hfn_eq : (fun r => (Fslot r >>> (6 * sIdx)) % 2 ^ 6) =
      (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0) := by
    funext r
    dsimp [Fslot]
    split_ifs with hr
    · exact (hcount_lt_and_eq r hr).1.symm
    · simp
  rw [hfn_eq]
  symm
  rw [word_congr (2 ^ 21) lenB _ (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0)
    fun r hr => (ite_eq_left hr).symm]
  exact word_zero_tail (2 ^ 21) lenB (2 ^ pSub) _ hlenB_le_pSub fun k hk _ => ite_eq_right (by omega)


-- ============================================================
-- 9b. Per-Chunk 21-Bit Quad Packing & Unpacking (v5g)
-- ============================================================

def quadElem (qd : ℕ × ℕ × ℕ × ℕ) (q3 : ℕ) : ℕ :=
  if Nat.beq q3 0 then qd.1
  else if Nat.beq q3 1 then qd.2.1
  else if Nat.beq q3 2 then qd.2.2.1
  else qd.2.2.2


def forceQuad21 {A : Type} (qd : ℕ × ℕ × ℕ × ℕ) (f : ℕ × ℕ × ℕ × ℕ → A) : A :=
  match qd with
  | (a, b, c, d) =>
    fBeq a fun a' => fBeq b fun b' => fBeq c fun c' => fBeq d fun d' => f (a', b', c', d')


theorem forceQuad21_eq {A : Type} (qd : ℕ × ℕ × ℕ × ℕ) (f : ℕ × ℕ × ℕ × ℕ → A) :
    forceQuad21 qd f = f qd := by
  rcases qd with ⟨a, b, c, d⟩
  simp [forceQuad21, fBeq_eq]


def forceQuadListF {A : Type} : List (ℕ × ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ × ℕ) → A) → A
  | [], f => f []
  | qd :: rest, f => forceQuad21 qd fun qd' => forceQuadListF rest fun rest' => f (qd' :: rest')


theorem forceQuadListF_eq {A : Type} (xs : List (ℕ × ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ × ℕ) → A) :
    forceQuadListF xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons qd rest ih =>
    unfold forceQuadListF
    rw [forceQuad21_eq, ih]


def evalChunkPack21Q (ps : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile bLo nPages : ℕ) (groups : List (List (ℕ × ℕ))) :
    Option (List (ℕ × ℕ × ℕ × ℕ)) :=
  match evalChunkPack72 ps maxSpan n72 d72 loWord m288 m48 rIn oMask tileUnit dTile bLo nPages groups with
  | none => none
  | some bk =>
    let p := Nat.add 8 dTile
    fBeq (Bmor10797aCore.Stage1Bridge.blockMask p 72 18) fun mask18 =>
    forceTables (Bmor10797aCore.Stage1Bridge.tables p 21 72) fun tbl21 =>
    some (bk.map fun wG => unpackGroupQuads21 mask18 tbl21 wG)


theorem evalChunkPack21Q_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 : ℕ)
    (hn72d : n72 = 2 ^ d72)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile bLo nPages : ℕ) (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (resQ : List (ℕ × ℕ × ℕ × ℕ))
    (hpos : 0 < nPages) (hnP : nPages ≤ 2 ^ 10) (hnP1 : nPages = 1)
    (hb0 : b0 ≤ bLo) (hbmax : bLo + nPages * 2 ^ dTile ≤ b0 + nMax)
    (hok : evalChunkPack21Q ps maxSpan n72 d72 loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile bLo nPages groups = some resQ) :
    resQ.length = groups.length ∧
    (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nPages * 2 ^ (8 + dTile),
      ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1) +
        2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1 + 1) +
        2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
    (∀ idx < groups.length, ∀ q3 < 4,
      quadElem (resQ.getD idx (0, 0, 0, 0)) q3 =
        word (2 ^ 21) (nPages * 2 ^ (8 + dTile)) (fun r =>
          (slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (groups.getD idx []) >>> (18 * q3)) % 2 ^ 18)) ∧
    (∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r + 1)) -
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r)) ≤ maxSpan) := by
  unfold evalChunkPack21Q at hok
  cases he72 : evalChunkPack72 ps maxSpan n72 d72 loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile bLo nPages groups with
  | none => rw [he72] at hok; cases hok
  | some bk =>
    rw [he72] at hok
    dsimp only at hok
    rw [fBeq_eq, forceTables_eq] at hok
    injection hok with hresQ
    subst hresQ
    obtain ⟨hbk_len, hslot_lt6, hbk_eq, hsp⟩ := evalChunkPack72_eq hu hm ps specs maxSpan n72 d72 hn72d hps hc hG
      hn72 hn72_ub hspanCap hqSpan b0 nMax hnt hp hmono dTile bLo nPages groups hgs bk hpos hnP hb0 hbmax he72
    refine ⟨by simp [hbk_len], hslot_lt6, fun idx hidx q3 hq3 => ?_, hsp⟩
    set p := Nat.add 8 dTile
    have hp1 : nPages * 2 ^ (8 + dTile) = 2 ^ p := by rw [hnP1, one_mul]; rfl
    have hqd_get : (bk.map fun wG => unpackGroupQuads21 (Bmor10797aCore.Stage1Bridge.blockMask p 72 18)
        (Bmor10797aCore.Stage1Bridge.tables p 21 72) wG).getD idx (0, 0, 0, 0) =
        unpackGroupQuads21 (Bmor10797aCore.Stage1Bridge.blockMask p 72 18)
          (Bmor10797aCore.Stage1Bridge.tables p 21 72) (bk.getD idx 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : idx < bk.length), Option.map_some, Option.getD_some]
      have hbk_d : bk[idx]'(by omega) = bk.getD idx 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < bk.length), Option.getD_some]
      rw [hbk_d]
    rw [hqd_get, hbk_eq idx hidx, hp1]
    let Fslot : ℕ → ℕ := fun r => slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (groups.getD idx [])
    have hFslot_lt : ∀ r < 2 ^ p, Fslot r < 2 ^ 72 := fun r hr => by
      have hg_mem : groups.getD idx [] ∈ groups := getD_mem_of_lt groups [] hidx
      have hglen := (hgs _ hg_mem).1
      refine lt_of_lt_of_le (packSlotVal_lt _ (256 * bLo + r) (groups.getD idx []) 0 ?_ (by omega)) ?_
      · intro sl hsl
        exact hslot_lt6 (groups.getD idx []) hg_mem sl hsl r (by rw [hp1]; exact hr)
      · exact Nat.pow_le_pow_right (by decide) (by omega)
    have hm18 : Bmor10797aCore.Stage1Bridge.blockMask p 72 18 = word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 18 - 1) :=
      Bmor10797aCore.Stage1Bridge.blockMask_eq p 72 18 (by decide) (by decide)
    rcases (by omega : q3 = 0 ∨ q3 = 1 ∨ q3 = 2 ∨ q3 = 3) with rfl | rfl | rfl | rfl
    · unfold quadElem unpackGroupQuads21
      simp only [show Nat.beq 0 0 = true by rfl, ↓reduceIte]
      rw [trZBeq_eq, trZ_eq, hm18,
        show Nat.land (word (2 ^ 72) (2 ^ p) Fslot) (word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 18 - 1)) =
          word (2 ^ 72) (2 ^ p) (fun r => (Fslot r >>> 0) % 2 ^ 18) from by
            simpa using extractSlice_word 72 0 18 (2 ^ p) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq p 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]
    · unfold quadElem unpackGroupQuads21
      simp only [show Nat.beq 1 0 = false by rfl, show Nat.beq 1 1 = true by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables p 21 72)
        (Nat.land (word (2 ^ 72) (2 ^ p) Fslot >>> 18) (word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 18 - 1))) = _
      rw [extractSlice_word 72 18 18 (2 ^ p) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq p 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]
    · unfold quadElem unpackGroupQuads21
      simp only [show Nat.beq 2 0 = false by rfl, show Nat.beq 2 1 = false by rfl, show Nat.beq 2 2 = true by rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables p 21 72)
        (Nat.land (word (2 ^ 72) (2 ^ p) Fslot >>> 36) (word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 18 - 1))) = _
      rw [extractSlice_word 72 36 18 (2 ^ p) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq p 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]
    · unfold quadElem unpackGroupQuads21
      simp only [show Nat.beq 3 0 = false by rfl, show Nat.beq 3 1 = false by rfl,
        show Nat.beq 3 2 = false by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [trZBeq_eq, trZ_eq, hm18]
      change trim (Bmor10797aCore.Stage1Bridge.tables p 21 72)
        (Nat.land (word (2 ^ 72) (2 ^ p) Fslot >>> 54) (word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 18 - 1))) = _
      rw [extractSlice_word 72 54 18 (2 ^ p) Fslot (by decide) (by decide) hFslot_lt,
        Bmor10797aCore.Stage1Bridge.trim_eq p 21 72 _ (by decide) (by decide)
          (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))]


def merge21StepAux (xs : List (ℕ × ℕ)) (carry : Option (ℕ × ℕ)) : List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => Option (ℕ × ℕ) → List (ℕ × ℕ))
    (fun c => match c with | none => [] | some p => [p])
    (fun x _ ih c => match c with
      | none => ih (some x)
      | some p =>
        let m := if Nat.beq x.2 0 then p.2 else Nat.add p.2 (Nat.shiftLeft x.2 (Nat.mul 21 p.1))
        fBeq m fun m' => (Nat.add p.1 x.1, m') :: ih none)
    xs carry


private theorem merge21StepAux_nil_none : merge21StepAux [] none = [] := rfl
private theorem merge21StepAux_nil_some (p : ℕ × ℕ) : merge21StepAux [] (some p) = [p] := rfl
private theorem merge21StepAux_cons_none (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    merge21StepAux (x :: xs) none = merge21StepAux xs (some x) := rfl
private theorem merge21StepAux_cons_some (x p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    merge21StepAux (x :: xs) (some p) =
      (p.1 + x.1, p.2 + x.2 * 2 ^ (21 * p.1)) :: merge21StepAux xs none := by
  change fBeq _ (fun m' => (Nat.add p.1 x.1, m') :: merge21StepAux xs none) = _
  rw [fBeq_eq, beq_merge_add]; simp [Nat.shiftLeft_eq]


def merge21Step (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) := merge21StepAux xs none


def merge21Tree (fuel : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (@Nat.rec (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ))
    (fun l => l)
    (fun _ ih l =>
      match l with
      | [] => []
      | [x] => [x]
      | _ => ih (merge21Step l))
    fuel xs).headD (0, 0) |>.2


def concatWord21 : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (n, w) :: rest =>
    let r := concatWord21 rest
    (n + r.1, w + r.2 * 2 ^ (21 * n))


private theorem merge21StepAux_len : ∀ xs c,
    (match c with
      | none => (merge21StepAux xs none).length = (xs.length + 1) / 2
      | some p => (merge21StepAux xs (some p)).length = xs.length / 2 + 1)
  | [], none => by simp [merge21StepAux_nil_none]
  | [], some p => by simp [merge21StepAux_nil_some]
  | x :: xs, none => by
    rw [merge21StepAux_cons_none]
    have h := merge21StepAux_len xs (some x)
    dsimp only at h ⊢
    simp only [List.length_cons] at h ⊢
    omega
  | x :: xs, some p => by
    dsimp only
    rw [merge21StepAux_cons_some]
    have h := merge21StepAux_len xs none
    dsimp only at h ⊢
    simp only [List.length_cons] at h ⊢
    omega


private theorem merge21StepAux_concat : ∀ xs c,
    (match c with
      | none => concatWord21 (merge21StepAux xs none) = concatWord21 xs
      | some p => concatWord21 (merge21StepAux xs (some p)) = concatWord21 (p :: xs))
  | [], none => rfl
  | [], some p => rfl
  | x :: xs, none => by
    rw [merge21StepAux_cons_none]
    exact merge21StepAux_concat xs (some x)
  | x :: xs, some p => by
    dsimp only
    rw [merge21StepAux_cons_some]
    have ih := merge21StepAux_concat xs none
    dsimp only at ih ⊢
    simp only [concatWord21] at ih ⊢
    rw [ih, Nat.mul_add, pow_add]
    congr 1; ring
    ring


theorem merge21Tree_eq (fuel : ℕ) : ∀ xs : List (ℕ × ℕ), xs.length ≤ 2 ^ fuel →
    merge21Tree fuel xs = (concatWord21 xs).2 := by
  induction fuel with
  | zero =>
    intro xs hlen
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · simp [merge21Tree, concatWord21]
    · simp at hlen
  | succ fuel ih =>
    intro xs hlen
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · simp [merge21Tree, concatWord21]
    · change merge21Tree fuel (merge21Step (x :: y :: ys)) = _
      have hlen1 : (merge21Step (x :: y :: ys)).length ≤ 2 ^ fuel := by
        unfold merge21Step
        have hl := merge21StepAux_len (x :: y :: ys) none
        dsimp only at hl
        rw [Nat.pow_succ'] at hlen
        omega
      rw [ih _ hlen1]
      unfold merge21Step
      have hc := merge21StepAux_concat (x :: y :: ys) none
      dsimp only at hc
      rw [hc]


theorem concatWord21_word (rowBase : ℕ) :
    ∀ (chunkPages : List ℕ) (chunkWords : List ℕ) (off0 : ℕ) (hRow : ℕ → ℕ),
      chunkPages.length = chunkWords.length →
      (∀ idx < chunkPages.length,
        chunkWords.getD idx 0 =
          word (2 ^ 21) (chunkPages.getD idx 0 * rowBase)
            (fun r => hRow (off0 + (chunkPages.take idx).sum * rowBase + r))) →
      (concatWord21 ((chunkPages.zip chunkWords).map fun (nP, w) => (nP * rowBase, w))).2 =
        word (2 ^ 21) (chunkPages.sum * rowBase) (fun r => hRow (off0 + r))
  | [], [], off0, _, _, _ => by simp [concatWord21, word]
  | nP :: ps, w :: ws, off0, hRow, hlen, hget => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hw0 : w = word (2 ^ 21) (nP * rowBase) (fun r => hRow (off0 + r)) := by
      simpa [List.getD_cons_zero] using hget 0 (by simp)
    have ih := concatWord21_word rowBase ps ws (off0 + nP * rowBase) hRow hlen fun idx hidx => by
      have h1 := hget (idx + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getD_cons_succ, List.take_succ_cons, List.sum_cons] at h1
      rw [h1]
      apply word_congr; intro r _
      congr 1; ring
    simp only [List.zip_cons_cons, List.map_cons, concatWord21, List.sum_cons]
    rw [ih, hw0, Nat.add_mul, word_split (2 ^ 21) (nP * rowBase) (ps.sum * rowBase)]
    rw [← pow_mul, mul_comm (2 ^ (21 * (nP * rowBase)))]
    refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (21 * (nP * rowBase))) ?_)
    apply word_congr; intro r _
    rw [Nat.add_assoc]


def mergeOneQuadSlice21 (skip0 maskLen21 rowBase : ℕ) (chunkPages : List ℕ)
    (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (gIdx q3 : ℕ) : ℕ :=
  let pairs := (chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
    (Nat.mul nP rowBase, quadElem (bkQ.getD gIdx (0, 0, 0, 0)) q3)
  let wFull := merge21Tree 8 pairs
  fBeq wFull fun wFull' =>
  Nat.land (Nat.shiftRight wFull' (Nat.mul 21 skip0)) maskLen21


def unpackModT1From21Q (dTile skip0 lenB : ℕ) (chunkPages : List ℕ)
    (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : List ℕ :=
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  @fBeq (List ℕ) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) fun maskLen21 =>
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6) fun mask6_21 =>
  let quads := modGroups.map fun gIdx =>
    (mergeOneQuadSlice21 skip0 maskLen21 rowBase chunkPages chunkBanksQ gIdx 0,
     mergeOneQuadSlice21 skip0 maskLen21 rowBase chunkPages chunkBanksQ gIdx 1,
     mergeOneQuadSlice21 skip0 maskLen21 rowBase chunkPages chunkBanksQ gIdx 2,
     mergeOneQuadSlice21 skip0 maskLen21 rowBase chunkPages chunkBanksQ gIdx 3)
  forceQuadListF quads fun quads' =>
  modSlots.map fun (locG, sIdx) => unpackSlotFromQuad21 mask6_21 quads' locG sIdx


theorem unpackModT1From21Q_eq {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig 0 specs)
    (n72 b0 nMax maxSpan bPageLo nPages dTile off skip0 lenB : ℕ)
    (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hfe_rng : ∀ r < lenB, b0 ≤ (off + r) / 256 ∧ (off + r) / 256 < b0 + nMax ∧
      b0 ≤ (off + r + 1) / 256 ∧ (off + r + 1) / 256 < b0 + nMax)
    (hoff_pos : ∀ r < lenB, 1 ≤ off + r)
    (hoff_pg : off = 256 * bPageLo + skip0)
    (hcov : skip0 + lenB ≤ nPages * 2 ^ (8 + dTile))
    (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (chunkMeta : List (ℕ × ℕ)) (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ)))
    (hcm_len : chunkMeta.length ≤ 256)
    (hcb_len : chunkBanksQ.length = chunkMeta.length)
    (hcm_sum : (chunkMeta.map Prod.snd).sum = nPages)
    (hcm_pos : ∀ c < chunkMeta.length,
      0 < (chunkMeta.getD c (0, 0)).2 ∧
      (chunkMeta.getD c (0, 0)).1 = bPageLo + ((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile)
    (hcb_spec : ∀ c < chunkMeta.length,
      let (bC, nPC) := chunkMeta.getD c (0, 0)
      let bkQ := chunkBanksQ.getD c []
      bkQ.length = groups.length ∧
      (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + dTile),
        ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < groups.length, ∀ q3 < 4, quadElem (bkQ.getD idx (0, 0, 0, 0)) q3 =
        word (2 ^ 21) (nPC * 2 ^ (8 + dTile)) (fun r =>
          (slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bC + r) (groups.getD idx []) >>> (18 * q3)) % 2 ^ 18)) ∧
      (∀ r < nPC * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bC + r)) ≤ maxSpan))
    (q baseGrp gi : ℕ) (hmem : (q, baseGrp, gi) ∈ specs)
    (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (hbij_units : ∀ i < 2 * dims.prod * h, 1 ≤ unitElem q dims h genVals i ∧ unitElem q dims h genVals i < q)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (hmod_chk : checkModPackSlots q baseGrp dims h genVals groups modGroups modSlots = true) :
    let T1 := unpackModT1From21Q dTile skip0 lenB (chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots
    T1.length = 2 * dims.prod * h ∧
    (∀ i < 2 * dims.prod * h,
      T1.getD i 0 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r)) ∧
      ∀ r < lenB, count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i) (off + r) < 64) := by
  dsimp only
  unfold unpackModT1From21Q
  rw [fBeq_eq, fBeq_eq, forceQuadListF_eq]
  obtain ⟨hmg_lt, hms_len, hms_spec⟩ := checkModPackSlots_sound q baseGrp dims h genVals groups modGroups modSlots hmod_chk
  let seed := atIndex (atIndex unit 256)
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  have hrowBase : rowBase = 2 ^ (8 + dTile) := by simp [rowBase, Nat.shiftLeft_eq]
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  have hpSub_pos : 0 < pSub := by
    dsimp [pSub]; split_ifs <;> omega
  have hlenB_le_pSub : lenB ≤ 2 ^ pSub := by
    dsimp [pSub]
    by_cases h1 : lenB ≤ 1
    · rw [ite_eq_left (Nat.ble_eq.mpr h1)]; omega
    · have hb : Nat.ble lenB 1 = false := by rw [Bool.eq_false_iff]; intro hx; exact h1 (Nat.ble_eq.mp hx)
      rw [ite_eq_right (by simp [hb])]
      have h1pos : 1 ≤ lenB := by omega
      have hne0 : lenB - 1 ≠ 0 := by omega
      have hlt : lenB - 1 < 2 ^ (Nat.log2 (lenB - 1) + 1) := (Nat.log2_lt hne0).mp (Nat.lt_succ_self _)
      change lenB ≤ 2 ^ (Nat.log2 (lenB - 1) + 1)
      exact Nat.le_trans (by omega) (Nat.succ_le_of_lt hlt)
  have hsp_all : ∀ c < chunkMeta.length, ∀ r < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r + 1)) -
        clampEdge (fastEdge unit seed (256 * (chunkMeta.getD c (0, 0)).1 + r)) ≤ maxSpan :=
    fun c hc => (hcb_spec c hc).2.2.2
  have hc_lt255_all : ∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * bPageLo + r + 1)) -
        clampEdge (fastEdge unit seed (256 * bPageLo + r)) ≤ maxSpan := by
    have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
        pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
        ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
          pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
      intro cm
      induction cm with
      | nil => intro pos hpos; simp at hpos
      | cons p rest ih =>
        intro pos hpos
        simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
        by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
        · exact ⟨0, by simp, pos, hp_lt, by simp⟩
        · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
          refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
          omega
    intro r hr
    rw [← hcm_sum] at hr
    obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
    have hcm_c := hcm_pos c hc
    have hidx_eq : 256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [hcm_c.2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    simpa [hidx_eq] using hsp_all c hc r' hr'
  have hslot_lt6 : ∀ gIdx < groups.length, ∀ sIdx < (groups.getD gIdx []).length,
      ∀ r < nPages * 2 ^ (8 + dTile),
        let sl := (groups.getD gIdx []).getD sIdx (0, 0)
        ((batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (256 * bPageLo + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6 := by
    intro gIdx hgIdx sIdx hsIdx r hr
    have hc0 : ∃ c < chunkMeta.length, ∃ r' < (chunkMeta.getD c (0, 0)).2 * 2 ^ (8 + dTile),
        256 * bPageLo + r = 256 * (chunkMeta.getD c (0, 0)).1 + r' := by
      have hcover : ∀ (cm : List (ℕ × ℕ)) (pos : ℕ),
          pos < (cm.map Prod.snd).sum * 2 ^ (8 + dTile) →
          ∃ c < cm.length, ∃ r < (cm.getD c (0, 0)).2 * 2 ^ (8 + dTile),
            pos = ((cm.take c).map Prod.snd).sum * 2 ^ (8 + dTile) + r := by
        intro cm
        induction cm with
        | nil => intro pos hpos; simp at hpos
        | cons p rest ih =>
          intro pos hpos
          simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hpos
          by_cases hp_lt : pos < p.2 * 2 ^ (8 + dTile)
          · exact ⟨0, by simp, pos, hp_lt, by simp⟩
          · obtain ⟨c, hc, r, hr, hpos_eq⟩ := ih (pos - p.2 * 2 ^ (8 + dTile)) (by omega)
            refine ⟨c + 1, by simp only [List.length_cons]; omega, r, by simpa using hr, ?_⟩
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
            omega
      rw [← hcm_sum] at hr
      obtain ⟨c, hc, r', hr', hr_eq⟩ := hcover chunkMeta r hr
      refine ⟨c, hc, r', hr', ?_⟩
      have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
      rw [(hcm_pos c hc).2, hr_eq, Nat.mul_add,
        show 256 * (((chunkMeta.take c).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take c).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
        h256']
      ring
    rcases hc0 with ⟨c, hc, r', hr', hidx_eq⟩
    rw [hidx_eq]
    have hg_mem : groups.getD gIdx [] ∈ groups := getD_mem_of_lt groups [] hgIdx
    have hsl_mem : (groups.getD gIdx []).getD sIdx (0, 0) ∈ groups.getD gIdx [] :=
      getD_mem_of_lt (groups.getD gIdx []) (0, 0) hsIdx
    exact (hcb_spec c hc).2.1 (groups.getD gIdx []) hg_mem _ hsl_mem r' hr'
  have hmerged_eq : ∀ gIdx < groups.length, ∀ q3 < 4,
      mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase
        (chunkMeta.map Prod.snd) chunkBanksQ gIdx q3 =
      word (2 ^ 21) lenB (fun r => (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (18 * q3)) % 2 ^ 18) := by
    intro gIdx hgIdx q3 hq3
    unfold mergeOneQuadSlice21
    rw [fBeq_eq]
    have hpairs_len : ((chunkMeta.map Prod.snd).zip chunkBanksQ).length ≤ 2 ^ 8 := by
      rw [List.length_zip, List.length_map, hcb_len, min_self]
      exact hcm_len.trans (by decide)
    have hmap_len : (((chunkMeta.map Prod.snd).zip chunkBanksQ).map fun (nP, bkQ) =>
        (Nat.mul nP rowBase, quadElem (bkQ.getD gIdx (0, 0, 0, 0)) q3)).length ≤ 2 ^ 8 := by
      simpa using hpairs_len
    rw [merge21Tree_eq 8 _ hmap_len]
    have hcw := concatWord21_word rowBase (chunkMeta.map Prod.snd)
      (chunkBanksQ.map fun bkQ => quadElem (bkQ.getD gIdx (0, 0, 0, 0)) q3) (256 * bPageLo)
      (fun r => (slotRowVal specs seed unit r (groups.getD gIdx []) >>> (18 * q3)) % 2 ^ 18)
      (by simp [hcb_len]) fun idx hidx => by
        simp only [List.length_map] at hidx
        have hch := hcb_spec idx hidx
        have hcm_i := hcm_pos idx hidx
        rcases hcm_at : chunkMeta.getD idx (0, 0) with ⟨bC, nPC⟩
        rw [hcm_at] at hch hcm_i
        dsimp only at hch hcm_i
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : idx < chunkBanksQ.length), Option.map_some, Option.getD_some]
        have hch_get : chunkBanksQ[idx]'(by omega) = chunkBanksQ.getD idx [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < chunkBanksQ.length), Option.getD_some]
        have hnP_get : (chunkMeta.map Prod.snd).getD idx 0 = nPC := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hcm_at
          rw [hcm_at]
        rw [hch_get, hch.2.2.1 gIdx hgIdx q3 hq3, hnP_get, hrowBase]
        apply word_congr; intro r _
        rw [hcm_i.2]
        have h256 : 256 * (bPageLo + ((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) + r =
            256 * bPageLo + ((chunkMeta.map Prod.snd).take idx).sum * 2 ^ (8 + dTile) + r := by
          have hmt : (chunkMeta.map Prod.snd).take idx = (chunkMeta.take idx).map Prod.snd := by simp
          rw [hmt]
          have h256' : 256 * 2 ^ dTile = 2 ^ (8 + dTile) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
          rw [Nat.mul_add,
            show 256 * (((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile) = ((chunkMeta.take idx).map Prod.snd).sum * (256 * 2 ^ dTile) by ring,
            h256']
        rw [h256]
    have hzip_map : ∀ (ps : List ℕ) (bks : List (List (ℕ × ℕ × ℕ × ℕ))), ps.length = bks.length →
        ((ps.zip bks).map fun (nP, bkQ) => (Nat.mul nP rowBase, quadElem (bkQ.getD gIdx (0, 0, 0, 0)) q3)) =
        ((ps.zip (bks.map fun bkQ => quadElem (bkQ.getD gIdx (0, 0, 0, 0)) q3)).map fun (nP, w) => (nP * rowBase, w)) := by
      intro ps
      induction ps with
      | nil => intro bks hL; cases bks <;> simp at hL ⊢
      | cons p ps ih =>
        intro bks hL
        cases bks with
        | nil => simp at hL
        | cons bk bks =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
          simp only [List.zip_cons_cons, List.map_cons]
          exact congrArg ((p * rowBase, quadElem (bk.getD gIdx (0, 0, 0, 0)) q3) :: ·) (ih bks hL)
    rw [hzip_map (chunkMeta.map Prod.snd) chunkBanksQ (by simp [hcb_len]), hcw, hcm_sum, hrowBase]
    have hlt21 : ∀ r < nPages * 2 ^ (8 + dTile),
        (slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []) >>> (18 * q3)) % 2 ^ 18 < 2 ^ 21 :=
      fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide)
    have hshr : Nat.shiftRight (word (2 ^ 21) (nPages * 2 ^ (8 + dTile))
        (fun r => (slotRowVal specs seed unit (256 * bPageLo + r) (groups.getD gIdx []) >>> (18 * q3)) % 2 ^ 18)) (Nat.mul 21 skip0) =
        word (2 ^ 21) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB)))
          (fun r => (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (18 * q3)) % 2 ^ 18) := by
      change (word (2 ^ 21) (nPages * 2 ^ (8 + dTile)) _) >>> (21 * skip0) = _
      conv_lhs =>
        rw [show nPages * 2 ^ (8 + dTile) = skip0 + (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) by omega]
      rw [shiftRight_mul_word_split 21 skip0 _ _ (fun r hr => hlt21 r (by omega))]
      apply word_congr; intro r _; rw [hoff_pg, Nat.add_assoc]
    rw [hshr]
    change _ &&& ((1 <<< (21 * lenB)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix_s1 21 (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) lenB _ (by omega)
      fun r hr => by rw [hoff_pg, Nat.add_assoc]; exact hlt21 (skip0 + r) (by omega)
  let quads := modGroups.map fun gIdx =>
    (mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 0,
     mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 1,
     mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 2,
     mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 3)
  refine ⟨by simp [hms_len], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hms_len ▸ hi), Option.map_some, Option.getD_some]
  have hms_get : modSlots[i]'(hms_len ▸ hi) = modSlots.getD i (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms_len ▸ hi), Option.getD_some]
  rw [hms_get]
  have hms_i := hms_spec i hi
  set a := unitElem q dims h genVals i
  set grp := baseGrp + (a - 1) / 3
  rcases hsl_p : modSlots.getD i (0, 0) with ⟨locG, sIdx⟩
  rw [hsl_p] at hms_i
  rcases hms_i with ⟨hlocG, hsIdx, hsl_eq⟩
  set gIdx := modGroups.getD locG 0
  have hgIdx_lt : gIdx < groups.length := hmg_lt _ (getD_mem_of_lt modGroups 0 hlocG)
  have ha_bd := hbij_units i hi
  obtain ⟨hq1, _, hgi_eq, _⟩ := specsContig_mem_props 0 specs hc hmem
  have hcount_lt_and_eq : ∀ r < lenB,
      count q wheel B0 (logBin M) 1 a (off + r) =
        ((slotRowVal specs seed unit (off + r) (groups.getD gIdx [])) >>> (6 * sIdx)) % 2 ^ 6 ∧
      count q wheel B0 (logBin M) 1 a (off + r) < 64 := fun r hr => by
    have hsp_r : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) ≤ maxSpan := by
      simpa [hoff_pg, Nat.add_assoc] using hc_lt255_all (skip0 + r) (by omega)
    have hcc_lt255 : ∀ b < q, cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b < 255 := fun b _ => by
      have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit seed (off + r)) + 1)
        (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b (by omega)
      have hnd := Nat.div_le_of_le_mul (hsp_r.trans ((hqSpan q baseGrp gi hmem).2.trans (le_of_eq (mul_comm 253 q))))
      omega
    have hrng := hfe_rng r hr
    have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
    have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
    have hcr := cell_row_s1 B0_pos ha_bd.2 (hoff_pos r hr) hfe0 hfe1
    have hslot_val_lt6 := hslot_lt6 gIdx hgIdx_lt sIdx hsIdx (skip0 + r) (by omega)
    rw [← Nat.add_assoc, ← hoff_pg, hsl_eq] at hslot_val_lt6
    have hslot_ext := packSlotVal_extract (fun ch r =>
        ((batchCellGroupVal specs seed unit r (3 * ch) +
          2 ^ 24 * batchCellGroupVal specs seed unit r (3 * ch + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit r (3 * ch + 2)))) (off + r)
      (groups.getD gIdx []) sIdx hsIdx fun sl hsl => by
        rcases List.getElem_of_mem hsl with ⟨k, hk, hgk⟩
        have hkD : (groups.getD gIdx []).getD k (0, 0) = sl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hgk
        rw [← hkD]
        simpa [hoff_pg, Nat.add_assoc] using hslot_lt6 gIdx hgIdx_lt k hk (skip0 + r) (by omega)
    change (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (6 * sIdx)) % 2 ^ 6 = _ at hslot_ext
    rw [hsl_eq] at hslot_ext
    have hch_eq : (((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8) =
        count q wheel B0 (logBin M) 1 a (off + r) := by
      have hb_lt24 : ∀ l < 3, batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + l) < 2 ^ 24 := fun l _ =>
        batchCellGroupVal_lt specs seed unit (off + r) (3 * (grp / 3) + l) maxSpan hsp_r hqSpan
      have hgrp_eq3 : 3 * (grp / 3) + grp % 3 = grp := Nat.div_add_mod grp 3
      have hgrp_mod3 : grp % 3 < 3 := Nat.mod_lt _ (by decide)
      have h24_mod := lane24_of_triple
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1))
        (batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2))
        (grp % 3) (hb_lt24 0 (by decide)) (hb_lt24 1 (by decide)) (hb_lt24 2 (by decide)) hgrp_mod3
      have h24_eq : (if grp % 3 = 0 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3))
          else if grp % 3 = 1 then batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1)
          else batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) =
          batchCellGroupVal specs seed unit (off + r) grp := by
        rcases (by omega : grp % 3 = 0 ∨ grp % 3 = 1 ∨ grp % 3 = 2) with hgm | hgm | hgm
        · simp only [hgm, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; congr 1; omega
        · simp only [hgm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; congr 1; omega
      rw [h24_eq] at h24_mod
      have hlane_sh : ((batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3)) +
          2 ^ 24 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 1) +
          2 ^ 48 * batchCellGroupVal specs seed unit (off + r) (3 * (grp / 3) + 2)) >>>
          (24 * (grp % 3) + 8 * ((a - 1) % 3))) % 2 ^ 8 =
          (batchCellGroupVal specs seed unit (off + r) grp >>> (8 * ((a - 1) % 3))) % 2 ^ 8 := by
        rw [Nat.shiftRight_add]
        simp only [Nat.shiftRight_eq_div_pow] at h24_mod ⊢
        have hsplt : 2 ^ 24 = (2 ^ 8 * 2 ^ (24 - 8 * ((a - 1) % 3) - 8)) * 2 ^ (8 * ((a - 1) % 3)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [← h24_mod, hsplt, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      rw [hlane_sh]
      unfold batchCellGroupVal
      dsimp only
      by_cases h0 : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) = 0
      · rw [ite_eq_left h0, ← hcr]
        change (0 >>> (8 * ((a - 1) % 3))) % 2 ^ 8 = cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
          (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) a
        rw [h0]; simp [cellCount]
      · rw [ite_eq_right h0]
        dsimp [grp]
        rw [(batchGroupCell_spec 0 specs hc _ _ (baseGrp + (a - 1) / 3)).2 q baseGrp gi hmem (Nat.le_add_right _ _) (by omega)]
        simp only [Nat.add_sub_cancel_left]
        dsimp only [group24]
        have hl3 : (a - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
        refine (lane8_of_triple _ _ _ ((a - 1) % 3) ?_ ?_ ?_ hl3).trans ?_
        · split_ifs with h1; exact (hcc_lt255 _ h1).trans (by decide); decide
        · split_ifs with h2; exact (hcc_lt255 _ h2).trans (by decide); decide
        · split_ifs with h3; exact (hcc_lt255 _ h3).trans (by decide); decide
        · rcases (by omega : (a - 1) % 3 = 0 ∨ (a - 1) % 3 = 1 ∨ (a - 1) % 3 = 2) with hm3 | hm3 | hm3
          · simp only [hm3, ↓reduceIte]
            have h1 : 3 * ((a - 1) / 3) + 1 < q := by omega
            rw [ite_eq_left h1, ← hcr]; congr 1; omega
          · simp only [hm3, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            have h2 : 3 * ((a - 1) / 3) + 1 + 1 < q := by omega
            rw [ite_eq_left h2, ← hcr]; congr 1; omega
          · simp only [hm3, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have h3 : 3 * ((a - 1) / 3) + 1 + 2 < q := by omega
            rw [ite_eq_left h3, ← hcr]; congr 1; omega
    refine ⟨(hslot_ext.trans hch_eq).symm, ?_⟩
    rw [← hch_eq]
    exact hslot_val_lt6
  refine ⟨?_, fun r hr => (hcount_lt_and_eq r hr).2⟩
  unfold unpackSlotFromQuad21
  dsimp only
  have hm6_21 : Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6 = word (2 ^ 21) (2 ^ pSub) (fun _ => 2 ^ 6 - 1) :=
    Bmor10797aCore.Stage1Bridge.blockMask_eq pSub 21 6 (by decide) (by decide)
  have hsIdx_lt12 : sIdx < 12 := lt_of_lt_of_le hsIdx (hgs _ (getD_mem_of_lt groups [] hgIdx_lt)).1
  have hqd_get : quads.getD locG (0, 0, 0, 0) =
      (mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 0,
       mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 1,
       mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 2,
       mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 3) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : locG < modGroups.length), Option.map_some, Option.getD_some]
    have hg_eq : modGroups[locG]'hlocG = gIdx := by
      dsimp only [gIdx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlocG, Option.getD_some]
    rw [hg_eq]
  have hw21_eq : (if Nat.beq (Nat.div sIdx 3) 0 then (quads.getD locG (0, 0, 0, 0)).1
      else if Nat.beq (Nat.div sIdx 3) 1 then (quads.getD locG (0, 0, 0, 0)).2.1
      else if Nat.beq (Nat.div sIdx 3) 2 then (quads.getD locG (0, 0, 0, 0)).2.2.1
      else (quads.getD locG (0, 0, 0, 0)).2.2.2) =
      word (2 ^ 21) (2 ^ pSub) (fun r => if r < lenB then (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (18 * (sIdx / 3))) % 2 ^ 18 else 0) := by
    rw [hqd_get]
    have hq3_val : (if Nat.beq (Nat.div sIdx 3) 0 then mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 0
        else if Nat.beq (Nat.div sIdx 3) 1 then mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 1
        else if Nat.beq (Nat.div sIdx 3) 2 then mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 2
        else mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx 3) =
        mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) rowBase (chunkMeta.map Prod.snd) chunkBanksQ gIdx (sIdx / 3) := by
      rcases (by omega : sIdx / 3 = 0 ∨ sIdx / 3 = 1 ∨ sIdx / 3 = 2 ∨ sIdx / 3 = 3) with hq3 | hq3 | hq3 | hq3
      · have h0 : Nat.beq (Nat.div sIdx 3) 0 = true := by change Nat.beq (sIdx / 3) 0 = true; rw [hq3]; rfl
        rw [h0, if_pos rfl, hq3]
      · have h0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
        have h1 : Nat.beq (Nat.div sIdx 3) 1 = true := by change Nat.beq (sIdx / 3) 1 = true; rw [hq3]; rfl
        rw [h0, if_neg Bool.false_ne_true, h1, if_pos rfl, hq3]
      · have h0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
        have h1 : Nat.beq (Nat.div sIdx 3) 1 = false := by change Nat.beq (sIdx / 3) 1 = false; rw [hq3]; rfl
        have h2 : Nat.beq (Nat.div sIdx 3) 2 = true := by change Nat.beq (sIdx / 3) 2 = true; rw [hq3]; rfl
        rw [h0, if_neg Bool.false_ne_true, h1, if_neg Bool.false_ne_true, h2, if_pos rfl, hq3]
      · have h0 : Nat.beq (Nat.div sIdx 3) 0 = false := by change Nat.beq (sIdx / 3) 0 = false; rw [hq3]; rfl
        have h1 : Nat.beq (Nat.div sIdx 3) 1 = false := by change Nat.beq (sIdx / 3) 1 = false; rw [hq3]; rfl
        have h2 : Nat.beq (Nat.div sIdx 3) 2 = false := by change Nat.beq (sIdx / 3) 2 = false; rw [hq3]; rfl
        rw [h0, if_neg Bool.false_ne_true, h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true, hq3]
    rw [hq3_val, hmerged_eq gIdx hgIdx_lt (sIdx / 3) (by omega)]
    rw [word_congr (2 ^ 21) lenB _ (fun r => if r < lenB then (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (18 * (sIdx / 3))) % 2 ^ 18 else 0)
      fun r hr => (ite_eq_left hr).symm]
    exact word_zero_tail (2 ^ 21) lenB (2 ^ pSub) _ hlenB_le_pSub fun k hk _ => ite_eq_right (by omega)
  rw [hw21_eq, hm6_21]
  change Nat.land ((word (2 ^ 21) (2 ^ pSub) _) >>> (6 * (sIdx % 3))) _ = _
  rw [extractSlice_word 21 (6 * (sIdx % 3)) 6 (2 ^ pSub) _ (by decide)
    (by have := Nat.mod_lt sIdx (by decide : 0 < 3); omega)
    (fun r _ => by split_ifs <;> [exact (Nat.mod_lt _ (by decide)).trans (by decide); positivity])]
  rw [word_congr (2 ^ 21) (2 ^ pSub) _ (fun r => if r < lenB then (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (6 * sIdx)) % 2 ^ 6 else 0) fun r _ => by
    split_ifs with hr
    · rw [extract6_of_extract18 _ (sIdx / 3) (sIdx % 3) (Nat.mod_lt sIdx (by decide)),
        show 3 * (sIdx / 3) + sIdx % 3 = sIdx by omega]
    · simp]
  have hfn_eq : (fun r => if r < lenB then (slotRowVal specs seed unit (off + r) (groups.getD gIdx []) >>> (6 * sIdx)) % 2 ^ 6 else 0) =
      (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0) := by
    funext r
    split_ifs with hr
    · exact (hcount_lt_and_eq r hr).1.symm
    · rfl
  rw [hfn_eq]
  symm
  rw [word_congr (2 ^ 21) lenB _ (fun r => if r < lenB then count q wheel B0 (logBin M) 1 a (off + r) else 0)
    fun r hr => (ite_eq_left hr).symm]
  exact word_zero_tail (2 ^ 21) lenB (2 ^ pSub) _ hlenB_le_pSub fun k hk _ => ite_eq_right (by omega)


-- ============================================================
-- 10. Depth-14 TileTree dLogPack24 Checker (<= 8 MiB C-stack safe)
-- ============================================================

inductive TileTree where
  | leaf (pw : ℕ)
  | node (l r : TileTree)


def buildTileTree (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) : ℕ → ℕ → ℕ → TileTree
  | 0, b, _ =>
    let pw := packedTileFast rIn oMask loWord (seedPowS tileUnit b).1
    fBeq pw fun pw' => TileTree.leaf pw'
  | fuel + 1, b, k =>
    if Nat.ble k 1 then
      let pw := packedTileFast rIn oMask loWord (seedPowS tileUnit b).1
      fBeq pw fun pw' => TileTree.leaf pw'
    else
      let h := Nat.shiftLeft 1 fuel
      if Nat.ble k h then
        TileTree.node (buildTileTree rIn oMask loWord tileUnit fuel b k) (TileTree.leaf 0)
      else
        TileTree.node (buildTileTree rIn oMask loWord tileUnit fuel b h)
          (buildTileTree rIn oMask loWord tileUnit fuel (Nat.add b h) (Nat.sub k h))


def lookupTileTree : ℕ → ℕ → TileTree → ℕ
  | _, _, TileTree.leaf pw => pw
  | 0, _, TileTree.node l _ => lookupTileTree 0 0 l
  | fuel + 1, idx, TileTree.node l r =>
    let h := Nat.shiftLeft 1 fuel
    if Nat.blt idx h then lookupTileTree fuel idx l
    else lookupTileTree fuel (Nat.sub idx h) r


private theorem buildTileTree_zero (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) (b k : ℕ) :
    buildTileTree rIn oMask loWord tileUnit 0 b k =
      fBeq (packedTileFast rIn oMask loWord (seedPowS tileUnit b).1) fun pw' => TileTree.leaf pw' := rfl


private theorem lookupTileTree_leaf (fuel idx pw : ℕ) :
    lookupTileTree fuel idx (TileTree.leaf pw) = pw := by
  cases fuel <;> rfl


theorem lookupTileTree_build (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) :
    ∀ fuel b k idx, k ≤ 2 ^ fuel → idx < k →
      lookupTileTree fuel idx (buildTileTree rIn oMask loWord tileUnit fuel b k) =
        packedTileFast rIn oMask loWord (seedPowS tileUnit (b + idx)).1
  | 0, b, k, idx, hk, hidx => by
    have hidx0 : idx = 0 := by omega
    subst hidx0
    rw [buildTileTree_zero, fBeq_eq, lookupTileTree_leaf, Nat.add_zero]
  | fuel + 1, b, k, idx, hk, hidx => by
    unfold buildTileTree
    by_cases hk1 : k ≤ 1
    · have hk1b : Nat.ble k 1 = true := Nat.ble_eq.mpr hk1
      have hidx0 : idx = 0 := by omega
      subst hidx0
      rw [ite_eq_left hk1b, fBeq_eq, lookupTileTree_leaf, Nat.add_zero]
    · have hk1b : Nat.ble k 1 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hk1 (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hk1b])]
      dsimp only
      have hh : Nat.shiftLeft 1 fuel = 2 ^ fuel := by rw [sl_eq, one_mul]
      by_cases hkh : k ≤ 2 ^ fuel
      · have hkhb : Nat.ble k (Nat.shiftLeft 1 fuel) = true := Nat.ble_eq.mpr (by rw [hh]; exact hkh)
        rw [ite_eq_left hkhb]
        unfold lookupTileTree
        have hblt : Nat.blt idx (Nat.shiftLeft 1 fuel) = true := Nat.blt_eq.mpr (by rw [hh]; omega)
        rw [ite_eq_left hblt]
        exact lookupTileTree_build rIn oMask loWord tileUnit fuel b k idx hkh hidx
      · have hkhb : Nat.ble k (Nat.shiftLeft 1 fuel) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hkh (by rw [hh] at h; exact Nat.ble_eq.mp h)
        rw [hkhb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold lookupTileTree
        dsimp only
        by_cases hil : idx < 2 ^ fuel
        · have hblt : Nat.blt idx (Nat.shiftLeft 1 fuel) = true := Nat.blt_eq.mpr (by rw [hh]; exact hil)
          rw [ite_eq_left hblt]
          exact lookupTileTree_build rIn oMask loWord tileUnit fuel b (Nat.shiftLeft 1 fuel) idx (by rw [hh]) (by rw [hh]; exact hil)
        · have hblt : Nat.blt idx (Nat.shiftLeft 1 fuel) = false := by
            rw [Bool.eq_false_iff]; intro h; exact hil (by rw [hh] at h; exact Nat.blt_eq.mp h)
          rw [hblt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hh]
          have hk_sub : k - 2 ^ fuel ≤ 2 ^ fuel := by rw [Nat.pow_succ'] at hk; omega
          have hidx_sub : idx - 2 ^ fuel < k - 2 ^ fuel := by omega
          have ih := lookupTileTree_build rIn oMask loWord tileUnit fuel (b + 2 ^ fuel) (k - 2 ^ fuel) (idx - 2 ^ fuel) hk_sub hidx_sub
          change lookupTileTree fuel (idx - 2 ^ fuel)
            (buildTileTree rIn oMask loWord tileUnit fuel (b + 2 ^ fuel) (k - 2 ^ fuel)) = _
          rw [ih, show b + 2 ^ fuel + (idx - 2 ^ fuel) = b + idx by omega]


def edgeFromTileTree (m288 b0 : ℕ) (tt : TileTree) (j : ℕ) : ℕ :=
  let b := Nat.shiftRight j 8
  let pos := Nat.land j 255
  let pw := lookupTileTree 14 (Nat.sub b b0) tt
  Nat.land (Nat.shiftRight pw (Nat.mul 288 pos)) m288


private theorem edgeFromTileTree_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog : ℕ) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (j : ℕ) (hjLo : 256 * b0 ≤ j) (hjHi : j < 256 * (b0 + nTilesDLog)) :
    edgeFromTileTree (Nat.sub (Nat.shiftLeft 1 288) 1) b0
      (buildTileTree ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (atIndex unit 256) 14 b0 nTilesDLog) j =
      fastEdge unit (atIndex (atIndex unit 256)) j := by
  unfold edgeFromTileTree
  dsimp only
  have hb_shr : Nat.shiftRight j 8 = j / 256 := by
    change j >>> 8 = j / 2 ^ 8
    exact Nat.shiftRight_eq_div_pow j 8
  have hpos_land : Nat.land j 255 = j % 256 := by
    change j &&& (2 ^ 8 - 1) = j % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod j 8
  rw [hb_shr, hpos_land]
  have hb_lo : b0 ≤ j / 256 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact hjLo)
  have hb_hi : j / 256 < b0 + nTilesDLog := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; exact hjHi)
  have hidx_lt : j / 256 - b0 < nTilesDLog := by omega
  have hnt_le : nTilesDLog ≤ 2 ^ 14 := by omega
  change Nat.land (Nat.shiftRight (lookupTileTree 14 (j / 256 - b0)
    (buildTileTree _ _ loWord (atIndex unit 256) 14 b0 nTilesDLog)) (Nat.mul 288 (j % 256))) _ = _
  rw [lookupTileTree_build _ _ _ _ 14 b0 nTilesDLog (j / 256 - b0) hnt_le hidx_lt,
    show b0 + (j / 256 - b0) = j / 256 by omega,
    seedPowS_eq (atIndex unit 256) (j / 256) (by omega), packedTileFast_eq]
  change ((packedTile loWord (atIndex (atIndex unit 256) (j / 256)).1 >>> (288 * (j % 256))) &&& ((1 <<< 288) - 1)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hpe := packedTile_fastEdge hu hm (seedPow_covers hu (j / 256)) (hp (j / 256) hb_lo hb_hi)
    (by simpa [tileSize] using Nat.mod_lt j (by decide : 0 < 256))
  change lane 288 (j % 256) (packedTile loWord (atIndex (atIndex unit 256) (j / 256)).1) = _
  rw [hpe]
  congr 1
  exact Nat.div_add_mod j 256


def checkDLogLeafT (m288 b0 jLo jHi : ℕ) (tt : TileTree) (d j : ℕ) : Bool :=
  if Nat.blt d 37 then true
  else
    Nat.ble jLo j && Nat.blt (Nat.add j 1) jHi &&
    Nat.ble (edgeFromTileTree m288 b0 tt j) d &&
    Nat.blt d (edgeFromTileTree m288 b0 tt (Nat.add j 1))


private theorem checkDLogLeafT_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog : ℕ) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (d j : ℕ) (hd : 37 ≤ d)
    (hok : checkDLogLeafT (Nat.sub (Nat.shiftLeft 1 288) 1) b0 (Nat.mul 256 b0) (Nat.mul 256 (Nat.add b0 nTilesDLog))
      (buildTileTree ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (atIndex unit 256) 14 b0 nTilesDLog) d j = true) :
    j = logBin M d := by
  unfold checkDLogLeafT at hok
  have hblt37 : Nat.blt d 37 = false := by
    rw [Bool.eq_false_iff]; intro h; have := Nat.blt_eq.mp h; omega
  rw [hblt37] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  rcases hok with ⟨⟨⟨hjLo_raw, hjHi_raw⟩, hle_d⟩, hlt_d⟩
  have hjLo_nat : 256 * b0 ≤ j := by change Nat.mul 256 b0 ≤ j at hjLo_raw; exact hjLo_raw
  have hjHi_lt : j + 1 < 256 * (b0 + nTilesDLog) := by
    change Nat.add j 1 < Nat.mul 256 (Nat.add b0 nTilesDLog) at hjHi_raw; exact hjHi_raw
  have hj0_eq := edgeFromTileTree_eq hu hm b0 nTilesDLog hbd hp j hjLo_nat (by omega)
  have hj1_eq := edgeFromTileTree_eq hu hm b0 nTilesDLog hbd hp (j + 1) (Nat.le_succ_of_le hjLo_nat) hjHi_lt
  rw [hj0_eq] at hle_d
  change d < edgeFromTileTree (Nat.sub (Nat.shiftLeft 1 288) 1) b0 _ (j + 1) at hlt_d
  rw [hj1_eq] at hlt_d
  have hp0 := hp (j / 256)
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact hjLo_nat))
    ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; omega))
  have hp1 := hp ((j + 1) / 256)
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact Nat.le_succ_of_le hjLo_nat))
    ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; exact hjHi_lt))
  have hlog0 : j ≤ logBin M d :=
    (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp0) (by omega)).mp hle_d
  have hlog1 : ¬ (j + 1 ≤ logBin M d) := by
    intro hle
    have hfe := (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp1) (by omega)).mpr hle
    omega
  omega


def checkDLogTreeT (m288 b0 jLo jHi : ℕ) (tt : TileTree) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, w, d0, n =>
    if Nat.beq n 0 then true
    else if Nat.beq n 1 then checkDLogLeafT m288 b0 jLo jHi tt d0 (Nat.land w 16777215)
    else false
  | fuel + 1, w, d0, n =>
    if Nat.beq n 0 then true
    else if Nat.beq n 1 then checkDLogLeafT m288 b0 jLo jHi tt d0 (Nat.land w 16777215)
    else
      let nL := Nat.div n 2
      let nR := Nat.sub n nL
      let sh := Nat.mul 24 nL
      let mL := Nat.sub (Nat.shiftLeft 1 sh) 1
      fBeq (Nat.land w mL) fun lo =>
      fBeq (Nat.shiftRight w sh) fun hi =>
      checkDLogTreeT m288 b0 jLo jHi tt fuel lo d0 nL &&
      checkDLogTreeT m288 b0 jLo jHi tt fuel hi (Nat.add d0 nL) nR


private theorem checkDLogTreeT_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog : ℕ) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) :
    ∀ fuel w d0 n acc,
      checkDLogTreeT (Nat.sub (Nat.shiftLeft 1 288) 1) b0 (Nat.mul 256 b0) (Nat.mul 256 (Nat.add b0 nTilesDLog))
        (buildTileTree ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (atIndex unit 256) 14 b0 nTilesDLog)
        fuel w d0 n = true →
      ∃ xs, unpack24Tree fuel w n acc = xs ++ acc ∧
        xs.length = n ∧
        ∀ i < n, 37 ≤ d0 + i → xs.getD i 0 = logBin M (d0 + i)
  | 0, w, d0, n, acc, hok => by
    unfold checkDLogTreeT at hok
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨[], ?_, rfl, fun i hi => by omega⟩
      rfl
    · have hn0b : Nat.beq n 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hn0 (Nat.beq_eq.mp h)
      rw [ite_eq_right (by simp [hn0b])] at hok
      by_cases hn1 : n = 1
      · subst hn1
        change checkDLogLeafT (Nat.sub (Nat.shiftLeft 1 288) 1) b0 (Nat.mul 256 b0)
          (Nat.mul 256 (Nat.add b0 nTilesDLog)) _ d0 (Nat.land w 16777215) = true at hok
        refine ⟨[Nat.land w 16777215], ?_, rfl, fun i hi h37 => ?_⟩
        · change (if Nat.beq 1 0 then acc else (Nat.land w 16777215) :: acc) = _
          rfl
        · have hi0 : i = 0 := by omega
          subst hi0
          simpa using checkDLogLeafT_sound hM hu hm b0 nTilesDLog hbd hp d0 (Nat.land w 16777215) (by simpa using h37) hok
      · have hn1b : Nat.beq n 1 = false := by
          rw [Bool.eq_false_iff]; intro h; exact hn1 (Nat.beq_eq.mp h)
        rw [hn1b] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
  | fuel + 1, w, d0, n, acc, hok => by
    unfold checkDLogTreeT at hok
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨[], ?_, rfl, fun i hi => by omega⟩
      rw [unpack24Tree_succ]; simp [Nat.beq_eq]
    · have hn0b : Nat.beq n 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hn0 (Nat.beq_eq.mp h)
      rw [ite_eq_right (by simp [hn0b])] at hok
      by_cases hn1 : n = 1
      · subst hn1
        change checkDLogLeafT (Nat.sub (Nat.shiftLeft 1 288) 1) b0 (Nat.mul 256 b0)
          (Nat.mul 256 (Nat.add b0 nTilesDLog)) _ d0 (Nat.land w 16777215) = true at hok
        refine ⟨[Nat.land w 16777215], ?_, rfl, fun i hi h37 => ?_⟩
        · rw [unpack24Tree_succ]; simp [Nat.beq_eq]
        · have hi0 : i = 0 := by omega
          subst hi0
          simpa using checkDLogLeafT_sound hM hu hm b0 nTilesDLog hbd hp d0 (Nat.land w 16777215) (by simpa using h37) hok
      · have hn1b : Nat.beq n 1 = false := by
          rw [Bool.eq_false_iff]; intro h; exact hn1 (Nat.beq_eq.mp h)
        rw [hn1b] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rw [fBeq_eq, fBeq_eq, Bool.and_eq_true] at hok
        rcases hok with ⟨hL, hR⟩
        set nL := Nat.div n 2
        set nR := Nat.sub n nL
        set sh := Nat.mul 24 nL
        set mL := Nat.sub (Nat.shiftLeft 1 sh) 1
        obtain ⟨xsR, hxsR_eq, hxsR_len, hxsR_get⟩ :=
          checkDLogTreeT_sound hM hu hm b0 nTilesDLog hbd hp fuel (Nat.shiftRight w sh) (Nat.add d0 nL) nR acc hR
        obtain ⟨xsL, hxsL_eq, hxsL_len, hxsL_get⟩ :=
          checkDLogTreeT_sound hM hu hm b0 nTilesDLog hbd hp fuel (Nat.land w mL) d0 nL (xsR ++ acc) hL
        refine ⟨xsL ++ xsR, ?_, ?_, ?_⟩
        · rw [unpack24Tree_succ]
          rw [hn0b, hn1b]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [fBeq_eq, fBeq_eq]
          change unpack24Tree fuel (Nat.land w mL) nL (unpack24Tree fuel (Nat.shiftRight w sh) nR acc) = _
          rw [hxsR_eq, hxsL_eq, ← List.append_assoc]
        · have hnL_eq : nL = n / 2 := rfl
          have hnR_eq : nR = n - n / 2 := rfl
          rw [List.length_append, hxsL_len, hxsR_len]; omega
        · intro i hi h37
          by_cases hil : i < nL
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
            exact hxsL_get i hil h37
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, hxsL_len]
            have hnL_eq : nL = n / 2 := rfl
            have hnR_eq : nR = n - n / 2 := rfl
            have hiR : i - nL < nR := by omega
            have h37R : 37 ≤ Nat.add d0 nL + (i - nL) := by change 37 ≤ d0 + nL + (i - nL); omega
            simpa only [show Nat.add d0 nL + (i - nL) = d0 + i by change d0 + nL + (i - nL) = d0 + i; omega] using hxsR_get (i - nL) hiR h37R


def checkDLogPack24 (loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 nTilesDLog dMaxBatch w : ℕ) : Bool :=
  fBeq ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) fun rIn =>
  fBeq ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) fun oMask =>
  fBeq (Nat.sub (Nat.shiftLeft 1 288) 1) fun m288 =>
  let tt := buildTileTree rIn oMask loWord tileUnit 14 b0 nTilesDLog
  checkDLogTreeT m288 b0 (Nat.mul 256 b0) (Nat.mul 256 (Nat.add b0 nTilesDLog)) tt 14 w 0 (Nat.add dMaxBatch 1)


theorem checkDLogPack24_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog dMaxBatch : ℕ) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (w : ℕ) (hw : checkDLogPack24 loWord (atIndex unit 256) b0 nTilesDLog dMaxBatch w = true) :
    let dLogList := unpack24Tree 14 w (dMaxBatch + 1) []
    dLogList.length = dMaxBatch + 1 ∧
    ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M d := by
  unfold checkDLogPack24 at hw
  simp only [fBeq_eq] at hw
  obtain ⟨xs, hxs_eq, hxs_len, hxs_get⟩ :=
    checkDLogTreeT_sound hM hu hm b0 nTilesDLog hbd hp 14 w 0 (dMaxBatch + 1) [] hw
  rw [List.append_nil] at hxs_eq
  dsimp only
  rw [hxs_eq]
  refine ⟨hxs_len, fun d hd37 hdhi => ?_⟩
  simpa using hxs_get d (by omega) (by omega)

end Bmor10797aEngine
end
