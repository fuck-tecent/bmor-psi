import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bP5

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


private theorem buildRefZonesFast_step
    (fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) (s0 n0 : ℕ) (rest : List (ℕ × ℕ)) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat)
    (hres : (buildRefZonesFast fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList ((s0, n0) :: rest) dCur dLogs rCur).ok = true) :
    let stepS0 := Nat.mul 3 s0
    let es0 := extractZoneEdges m288 winTileLo ewinTiles (Nat.sub jMin stepS0) stepS0 (Nat.add n0 3)
    let st0 := buildRefTreeStrideFast 8 s0 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      fuel 0 (Nat.add n0 1) es0 dCur dLogs rCur
    st0.ok = true ∧
    buildRefZonesFast fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList ((s0, n0) :: rest) dCur dLogs rCur =
    buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList rest
      ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
        Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
        s0, st0.dCur, st0.dLogs, st0.rCur⟩ := by
  unfold buildRefZonesFast at hres ⊢
  exact fast_branch_ok rest (Nat.mul 3 s0) s0 n0 _
    (buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList)
    hres


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem buildRefZonesFast_sound
    {fuel M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W resv winBase mBlk jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin : ℕ}
    {zones : List (ℕ × ℕ)}
    (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hc3 : c420fWd = Nat.mul 420 fWd) (hdDenPhiM : dDenPhiM = dDen.mul (phiQ.mul M0v))
    (hresvPhi : resvPhi = resv.mul phiQ) (hc840 : c840phi = Nat.mul 840 phiQ)
    (hwbBA : wbBA = winBase.mul B_A) (hwbBABC : wbBABC = wbBA.add B_C)
    (hdMax_lt : dMaxBatch < 9409) (hwb_lt : winBase < 2 ^ 22)
    (hM_wb : M0v ≤ winBase) (hjMin : jMin = winBase + 8)
    (hjLt : jMin < jMax)
    (hchkZ : checkZonesValid jMin jMax zones = true)
    (hs0_jMin : 3 * firstZoneStride zones ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * firstZoneStride zones < 2 ^ 19)
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit) {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (htLo_le : winTileLo ≤ (jMin - 3 * firstZoneStride zones) / 256)
    (htHi_lt : (jMax + 3 * firstZoneStride zones) / 256 < winTileLo + nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (dCur : ℕ) (rCur : RegNat) (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg) (hdCur : dCur ≤ dMaxBatch)
    (hres_ok : (buildRefZonesFast fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
      ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur).ok = true) :
    ∃ loFn hiDiffFn : ℕ → ℕ, ∃ nodes : List (ℕ × ℕ × ℕ),
      have res := buildRefZonesFast fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur
      res.loW = word (2 ^ 81) mBlk loFn ∧
      res.hiDiffW = word (2 ^ 81) mBlk hiDiffFn ∧
      (∀ m < mBlk, loFn m < 2 ^ 72 ∧ hiDiffFn m ≤ 2 ^ 73) ∧
      2 ≤ nodes.length ∧
      (nodes.head!).1 = jMin ∧
      (nodes.head!).2.2 = firstZoneStride zones ∧
      (nodes.getLast!).1 = jMax ∧
      (∀ t, t + 1 < nodes.length →
        let nA := nodes.getD t (0, 0, 0)
        let nB := nodes.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) ∧
      (∀ nd ∈ nodes, nd.2.1 < mBlk ∧
        ZoneNodeOk M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFn hiDiffFn nd.1 nd.2.1 nd.2.2) := by
  cases zones with
  | nil => simp [checkZonesValid] at hchkZ
  | cons p0 rest =>
    rcases p0 with ⟨s0, n0⟩
    dsimp only [firstZoneStride] at hs0_jMin hwinLen_ub htLo_le htHi_lt hres_ok ⊢
    unfold checkZonesValid at hchkZ
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_eq, nat_mul_eq] at hchkZ
    rcases hchkZ with ⟨⟨hs0_pos, hn0_pos⟩, hchk_rest⟩
    have hjEnd0_le : jMin + n0 * (3 * s0) ≤ jMax :=
      checkZonesTail_j_mono rest _ s0 jMax hchk_rest
    let stepS0 := Nat.mul 3 s0
    let es0 := extractZoneEdges (Nat.sub (Nat.shiftLeft 1 288) 1) winTileLo ewinTiles (Nat.sub jMin stepS0) stepS0 (Nat.add n0 3)
    let st0 := buildRefTreeStrideFast 8 s0 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
      fuel 0 (Nat.add n0 1) es0 dCur (dLogList.drop (dCur + 1)) rCur
    obtain ⟨hst0_ok, heq_fast⟩ := buildRefZonesFast_step fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
      ewinTiles dLogList s0 n0 rest dCur (dLogList.drop (dCur + 1)) rCur hres_ok
    have hjLo_es0 : winTileLo ≤ (jMin - stepS0) / 256 := htLo_le
    have hjHi_es0 : (jMin - stepS0 + (n0 + 3 - 1) * stepS0) / 256 < winTileLo + nTilesWin := by
      have : jMin - stepS0 + (n0 + 3 - 1) * stepS0 = jMin + n0 * stepS0 + stepS0 := by
        dsimp [stepS0]; rw [add_mul]; have := hs0_jMin; omega
      rw [this]
      have hjEnd_le_s0 : jMin + n0 * stepS0 + stepS0 ≤ jMax + 3 * s0 :=
        Nat.add_le_add_right hjEnd0_le (3 * s0)
      exact lt_of_le_of_lt (Nat.div_le_div_right hjEnd_le_s0) htHi_lt
    have hes0_sp := extractZoneEdges_spec hu hm b0 nMax winTileLo nTilesWin hb hw h16 hp
      ewinTiles hewin (jMin - stepS0) stepS0 (n0 + 3) (by omega) hjLo_es0 hjHi_es0
    dsimp only at hes0_sp
    have hes0_get' : ∀ i < n0 + 3, es0.getD i 0 =
        fastEdge unit (atIndex (atIndex unit 256)) (winBase + 8 - 3 * s0 + i * (3 * s0)) := fun i hi => by
      have heq : winBase + 8 - 3 * s0 + i * (3 * s0) = jMin - stepS0 + i * stepS0 := by rw [hjMin]; dsimp [stepS0]
      rw [heq]; exact hes0_sp.2 i hi
    have hu0_ub0 : 8 + (n0 + 1) * (3 * s0) < 2 ^ 19 := by
      have h8 : 8 + n0 * (3 * s0) < 3 * mBlk := by
        have := hjEnd0_le; have := hjMin; have := hjMax_ub; omega
      rw [add_mul, one_mul]; have := hwinLen_ub; omega
    have hjMax0 : winBase + 8 + ((n0 + 1) - 1) * (3 * s0) ≤ jMax := by
      simpa [hjMin] using hjEnd0_le
    have hn0_fuel : 0 + (n0 + 1) ≤ 2 ^ fuel := by
      have h3m : 3 * mBlk < 2 ^ 19 := by omega
      have : n0 * (3 * s0) ≤ jMax - jMin := by omega
      have : n0 + 1 ≤ 3 * mBlk := by nlinarith
      omega
    have htree0 := buildRefTreeStrideFast_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc840 hwbBA hwbBABC hdMax_lt hwb_lt (by decide) hu0_ub0 hM_wb hs0_pos
      (by omega) (by omega) hjMax0 unit hu (atIndex (atIndex unit 256)) es0 dLogList hes0_sp.1 hes0_get'
      hdLen hdGet fuel 0 (Nat.add n0 1) es0 dCur (dLogList.drop (dCur + 1)) rCur
      (by simpa [nat_add_eq] using hn0_fuel) (by rw [nat_add_eq]; omega) (by simp) rfl hinv hcor hdCur hst0_ok
    rcases htree0 with ⟨loFn0, hiDiffFn0, hbd0, hst0_lo, hst0_hi, _, hdLogs0, hinv0, hcor0, hdCur0, hnodes0⟩
    rw [nat_add_eq] at hst0_lo hst0_hi hbd0 hnodes0
    have hfit0 : 2 + (n0 + 1 - 1) * s0 < mBlk := by
      have : 3 * (2 + n0 * s0) + 2 = 8 + n0 * (3 * s0) := by ring
      simpa using (by omega : 2 + n0 * s0 < mBlk)
    let loEmb0 : ℕ → ℕ := fun m => if 2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1 then loFn0 ((m - 2) / s0) else 0
    let hiEmb0 : ℕ → ℕ := fun m => if 2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1 then hiDiffFn0 ((m - 2) / s0) else 0
    have hlo0_w : Nat.shiftLeft st0.loW 162 = word (2 ^ 81) mBlk loEmb0 := by
      rw [show (162 : ℕ) = Nat.mul 81 2 by decide, hst0_lo]
      exact word_shift_stride_embed 2 s0 (n0 + 1) mBlk hs0_pos (Nat.succ_pos n0) hfit0 loFn0
        (fun t ht => (hbd0 t ht).2.2.2.1)
    have hhi0_w : Nat.shiftLeft st0.hiDiffW 162 = word (2 ^ 81) mBlk hiEmb0 := by
      rw [show (162 : ℕ) = Nat.mul 81 2 by decide, hst0_hi]
      exact word_shift_stride_embed 2 s0 (n0 + 1) mBlk hs0_pos (Nat.succ_pos n0) hfit0 hiDiffFn0
        (fun t ht => (hbd0 t ht).2.2.2.2)
    have hzero0 : ∀ m, 2 + n0 * s0 < m → loEmb0 m = 0 ∧ hiEmb0 m = 0 := fun m hm_gt => by
      have hnot : ¬ (2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1) := by
        intro ⟨h2, hmod, hdiv⟩
        have hmul : (m - 2) / s0 * s0 ≤ n0 * s0 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hdiv)
        have hdiv_eq : m - 2 = (m - 2) / s0 * s0 := by
          have := Nat.div_add_mod (m - 2) s0
          rw [hmod, add_zero, mul_comm] at this
          exact this.symm
        omega
      dsimp only [loEmb0, hiEmb0]; rw [if_neg hnot, if_neg hnot]; exact ⟨rfl, rfl⟩
    have hbd0_w : ∀ m < mBlk, loEmb0 m < 2 ^ 72 ∧ hiEmb0 m ≤ 2 ^ 73 := fun m _ => by
      dsimp [loEmb0, hiEmb0]; split_ifs with hcond
      · exact ⟨(hbd0 _ hcond.2.2).1, Nat.le.intro (hbd0 _ hcond.2.2).2.2.1⟩
      · exact ⟨by positivity, by positivity⟩
    let nodes0 : List (ℕ × ℕ × ℕ) := (List.range (n0 + 1)).map fun t => (jMin + t * stepS0, 2 + t * s0, s0)
    have hnodes0_ne : nodes0 ≠ [] := by dsimp [nodes0]; simp
    have hlast0 : (nodes0.getLast!).1 = winBase + (8 + n0 * stepS0) ∧ (nodes0.getLast!).2.2 = s0 := by
      dsimp [nodes0]
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLast!_eq_getLast?_getD,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp [hjMin, add_assoc]
    have hadj0 : ∀ t, t + 1 < nodes0.length →
        let nA := nodes0.getD t (0, 0, 0)
        let nB := nodes0.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2 := fun t ht => by
      have ht' : t + 1 < n0 + 1 := by simp [nodes0] at ht; exact Nat.add_lt_add_right ht 1
      have hgetA : nodes0.getD t (0, 0, 0) = (jMin + t * stepS0, 2 + t * s0, s0) := by
        simp [nodes0, List.getD_eq_getElem?_getD, show t < n0 + 1 by omega]
      have hgetB : nodes0.getD (t + 1) (0, 0, 0) = (jMin + (t + 1) * stepS0, 2 + (t + 1) * s0, s0) := by
        simp [nodes0, List.getD_eq_getElem?_getD, ht']
      dsimp only; rw [hgetA, hgetB]
      exact ⟨by dsimp [stepS0]; ring, hs0_pos, le_rfl⟩
    have hnodes0_ok : ∀ nd ∈ nodes0, nd.2.1 ≤ 2 + n0 * s0 ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loEmb0 hiEmb0 nd.1 nd.2.1 nd.2.2 := by
      intro nd hnd
      dsimp [nodes0] at hnd
      rcases List.mem_map.mp hnd with ⟨t, ht_mem, rfl⟩
      have ht_lt : t < n0 + 1 := List.mem_range.mp ht_mem
      have hm_val : 2 + t * s0 ≤ 2 + n0 * s0 := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have hlo_e : loEmb0 (2 + t * s0) = loFn0 t := by
        dsimp [loEmb0]
        rw [if_pos ⟨by omega, by simp, by simp [Nat.mul_div_cancel _ hs0_pos, ht_lt]⟩]
        simp [Nat.mul_div_cancel _ hs0_pos]
      have hhi_e : hiEmb0 (2 + t * s0) = hiDiffFn0 t := by
        dsimp [hiEmb0]
        rw [if_pos ⟨by omega, by simp, by simp [Nat.mul_div_cancel _ hs0_pos, ht_lt]⟩]
        simp [Nat.mul_div_cancel _ hs0_pos]
      have hndZ := hnodes0 t ht_lt
      dsimp only at hndZ
      rw [Nat.zero_add] at hndZ
      have hj_eq : jMin + t * stepS0 = winBase + (3 * (2 + t * s0) + 2) := by
        rw [hjMin]; dsimp [stepS0]; ring
      have hj_eq0 : jMin + t * stepS0 = winBase + 8 + t * (3 * s0) := by
        rw [hjMin]; rfl
      have hu_eq0 : 8 + t * (3 * s0) = 3 * (2 + t * s0) + 2 := by ring
      have hm_fit : 2 + t * s0 < mBlk := hm_val.trans_lt (by simpa using hfit0)
      refine ⟨hm_val, hm_fit, ?_⟩
      unfold ZoneNodeOk
      refine ⟨hj_eq, ?_⟩
      rw [hj_eq0, hlo_e, hhi_e, ← hu_eq0]
      exact hndZ
    have hrec_ok : (buildRefZonesAux fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList rest
        ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
          Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
          s0, st0.dCur, st0.dLogs, st0.rCur⟩).ok = true := by
      rw [← heq_fast]; exact hres_ok
    have haux := buildRefZonesAux_sound hfuel hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc840 hwbBA hwbBABC hdMax_lt hwb_lt hM_wb hjMin hs0_pos hs0_jMin
      hwinLen_ub hjMax_ub hu hm hb hw h16 hp ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet
      rest ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
        Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
        s0, st0.dCur, st0.dLogs, st0.rCur⟩
      loEmb0 hiEmb0 nodes0
      rfl hlo0_w hhi0_w hzero0 hbd0_w
      (by dsimp [stepS0]; ring) (by simpa using hfit0) (hjMin ▸ Nat.add_le_add_left (Nat.le_add_right 8 _) winBase) hs0_pos le_rfl
      hdLogs0 hinv0 hcor0 hdCur0
      (by rw [nat_add_eq, nat_mul_eq]; dsimp [stepS0]; rw [← add_assoc, ← hjMin]; exact hchk_rest)
      hnodes0_ne hlast0.1 hlast0.2 hadj0 hnodes0_ok hrec_ok
    rcases haux with ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, _, hheadOut, hlastOut, hlenOut, hadjOut, hnodesOut⟩
    rw [← heq_fast] at hloOut hhiOut
    have hhead0 : (nodes0.head!).1 = jMin ∧ (nodes0.head!).2.2 = s0 := by
      dsimp [nodes0]; rw [List.range_succ_eq_map]; simp
    have hlen_ge2 : 2 ≤ nodesOut.length := by
      have hn0_len : nodes0.length = n0 + 1 := by simp [nodes0]
      omega
    refine ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, hlen_ge2, by rw [← hheadOut, hhead0.1],
      by rw [← hheadOut, hhead0.2], hlastOut, hadjOut, hnodesOut⟩


private theorem shl81_hiDiff_sub (mBlk : ℕ) (g : ℕ → ℕ) (hg : ∀ m < mBlk, g m ≤ 2 ^ 73) :
    Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) (Nat.shiftLeft (word (2 ^ 81) mBlk g) 0) =
      word (2 ^ 81) mBlk (fun m => 2 ^ 73 - g m) := by
  change fastOnes 81 mBlk * 2 ^ 73 - word (2 ^ 81) mBlk g = word (2 ^ 81) mBlk (fun m => 2 ^ 73 - g m)
  rw [word_const_mul 81 mBlk (2 ^ 73)]
  exact word_sub (2 ^ 81) mBlk g (fun _ => 2 ^ 73) hg


private theorem fastEdge_mono_tile {M0v b0 nMax j1 j2 : ℕ} {unit : ℕ × ℕ} {loWord hiWord : ℕ}
    (hM : 0 < M0v) (hu : Covers M0v 1 unit) (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (h1a : b0 ≤ j1 / 256) (h1b : j1 / 256 < b0 + nMax)
    (h2a : b0 ≤ j2 / 256) (h2b : j2 / 256 < b0 + nMax) (hle : j1 ≤ j2) :
    fastEdge unit (atIndex (atIndex unit 256)) j1 ≤ fastEdge unit (atIndex (atIndex unit 256)) j2 := by
  have hpos2 : 0 < fastEdge unit (atIndex (atIndex unit 256)) j2 := by
    have hge := fastEdge_ge_exp hM hu hm (seedPow_covers hu) (hp _ h2a h2b)
    have h0 : (0 : ℝ) < Real.exp ((j2 : ℝ) / M0v) := Real.exp_pos _
    exact_mod_cast h0.trans_le hge
  have hj2_le : j2 ≤ logBin M0v (fastEdge unit (atIndex (atIndex unit 256)) j2) :=
    (fastEdge_le_index hM hu hm (seedPow_covers hu) (hp _ h2a h2b) hpos2).mp le_rfl
  exact (fastEdge_le_index hM hu hm (seedPow_covers hu) (hp _ h1a h1b) hpos2).mpr (hle.trans hj2_le)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem between_of_s3_zones_sound {M0v off bb lenB winBase mBlk kBits nCol63 len2 len3 len4 len5 len6 len7 len7s : ℕ}
    {wd D q phiQ dDen fWd c420phi c420FphiB W resv jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin fuel : ℕ}
    {zones : List (ℕ × ℕ)}
    (hM : 0 < M0v) (hM_lt : M0v < 100000) (hbM : M0v ≤ bb)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off) (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ bb / 256 ∧ bb / 256 < b0 + nMax ∧ b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_le : fastEdge unit (atIndex (atIndex unit 256)) bb ≤ B0)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hnCol : nCol63 ≤ 520000) (hlenB_col : lenB ≤ 3 * nCol63)
    (hwd : 0 < wd) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hq : 1 < q) (hdiv : q ∣ W ^ 6) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    {E E0 : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E) (ep : Bmor10797aCore.SharpLong.AtEndpoint q W ((phiWheel : ℝ) / wd) B0 E0)
    (hE : 0 ≤ E) (he : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * D)
    (hM_wb : M0v ≤ winBase) (hjMin : jMin = winBase + 8) (hjLt : jMin < jMax)
    (hchkZ : checkZonesValid jMin jMax zones = true)
    (hs0_jMin : 3 * firstZoneStride zones ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * firstZoneStride zones < 2 ^ 19)
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    (hj_tile : ∀ j, jMin ≤ j → j ≤ jMax → b0 ≤ j / 256 ∧ j / 256 < b0 + nMax)
    (hb_win : b0 ≤ winTileLo) (hw_win : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (htLo_le : winTileLo ≤ (jMin - 3 * firstZoneStride zones) / 256)
    (htHi_lt : (jMax + 3 * firstZoneStride zones) / 256 < winTileLo + nTilesWin)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ) (hh : 0 < h)
    (hchkU : checkUnitTable q dims h genVals = true)
    (ctx : S3BCtx21)
    (hctx_off : ctx.off = off) (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hpref2 : ctx.pref2 = winBase - 2 * off) (hpref3 : ctx.pref3 = winBase - 3 * off)
    (hpref4 : ctx.pref4 = winBase - 4 * off) (hpref5 : ctx.pref5 = winBase - 5 * off)
    (hpref6 : ctx.pref6 = winBase - 6 * off) (hsh7 : ctx.sh7 = 7 * off - winBase)
    (hwb2 : 2 * off + 2 ≤ winBase) (hwb3 : 3 * off + 3 ≤ winBase)
    (hwb4 : 4 * off + 4 ≤ winBase) (hwb5 : 5 * off + 5 ≤ winBase)
    (hwb6 : 6 * off + 6 ≤ winBase) (hwb7 : winBase ≤ 7 * off)
    (hl2 : ctx.pref2 + 3 * mBlk = len2) (hl3 : ctx.pref3 + 3 * mBlk = len3)
    (hl4 : ctx.pref4 + 3 * mBlk = len4) (hl5 : ctx.pref5 + 3 * mBlk = len5)
    (hl6 : ctx.pref6 + 3 * mBlk = len6) (hl7 : ctx.sh7 + len7 = 3 * mBlk) (hl7s : len7s + 7 = len7)
    (hp2_col : ctx.pref2 ≤ 3 * nCol63) (hp3_col : ctx.pref3 ≤ 3 * nCol63)
    (hp4_col : ctx.pref4 ≤ 3 * nCol63) (hp5_col : ctx.pref5 ≤ 3 * nCol63) (hp6_col : ctx.pref6 ≤ 3 * nCol63)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW81 : ctx.mW81 = (1 <<< (81 * (mBlk + 1))) - 1)
    (hmW1_63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (hb32_63 : ctx.b32_63 = fastOnes 63 (mBlk + 1) * (1 <<< 32))
    (hmWin : ctx.mWin = (1 <<< (21 * (3 * mBlk))) - 1) (hmT7s : ctx.mT7s = (1 <<< (21 * len7s)) - 1)
    (hmP2 : ctx.mPref2 = (1 <<< (21 * ctx.pref2)) - 1) (hmP3 : ctx.mPref3 = (1 <<< (21 * ctx.pref3)) - 1)
    (hmP4 : ctx.mPref4 = (1 <<< (21 * ctx.pref4)) - 1) (hmP5 : ctx.mPref5 = (1 <<< (21 * ctx.pref5)) - 1)
    (hmP6 : ctx.mPref6 = (1 <<< (21 * ctx.pref6)) - 1)
    (hmCol63 : ctx.mCol63 = fastOnes 63 nCol63 * (2 ^ 21 - 1))
    (hB63 : ctx.B63m1 = 2 ^ 63 - 1) (hB63Sq : ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1)
    (hbms1_63 : ctx.bmsK1_63 = (mkBitSelMasksK 63 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63))
    (hwMasks : ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (kBits + 1) (kBits + 1))
    (hphi_ub : 2 * dims.prod * h ≤ 256)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (dCur : ℕ) (rCur : RegNat)
    (hinv : rCur.Inv c420FphiB (bb - M0v)) (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hdCur : dCur ≤ dMaxBatch)
    (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (st : RefZonesAcc)
    (hst_def : st = buildRefZonesFast fuel M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB (Nat.mul 420 fWd)
      (dDen.mul (phiQ.mul M0v)) (resv.mul phiQ) (Nat.mul 840 phiQ) (winBase.mul B_A) ((winBase.mul B_A).add B_C)
      W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo
      (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur)
    (hst_ok : st.ok = true)
    (hctx_lo2 : ctx.refLo2Sh = Nat.shiftLeft st.loW 81)
    (hctx_hi2 : ctx.refHi2Sh = Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
      (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW) 81))
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ)
    (hT1_len : T1.length = 2 * dims.prod * h)
    (hT1_eq : ∀ i < 2 * dims.prod * h, T1.getD i 0 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r)))
    (hT2_eq : ∀ i < 2 * dims.prod * h, T2.getD i 0 = word (2 ^ 21) len2 (fun r => count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r)))
    (hT3_eq : ∀ i < 2 * dims.prod * h, T3.getD i 0 = word (2 ^ 21) len3 (fun r => count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r)))
    (hT4_eq : ∀ i < 2 * dims.prod * h, T4.getD i 0 = word (2 ^ 21) len4 (fun r => count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r)))
    (hT5_eq : ∀ i < 2 * dims.prod * h, T5.getD i 0 = word (2 ^ 21) len5 (fun r => count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r)))
    (hT6_eq : ∀ i < 2 * dims.prod * h, T6.getD i 0 = word (2 ^ 21) len6 (fun r => count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r)))
    (hT7_eq : ∀ i < 2 * dims.prod * h, T7.getD i 0 = word (2 ^ 21) len7 (fun r => count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r)))
    (hT1_lt : ∀ i < 2 * dims.prod * h, ∀ r < lenB, count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r) < 2 ^ 20)
    (hT2_lt : ∀ i < 2 * dims.prod * h, ∀ r < len2, count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r) < 2 ^ 20)
    (hT3_lt : ∀ i < 2 * dims.prod * h, ∀ r < len3, count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r) < 2 ^ 21)
    (hT4_lt : ∀ i < 2 * dims.prod * h, ∀ r < len4, count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r) < 2 ^ 21)
    (hT5_lt : ∀ i < 2 * dims.prod * h, ∀ r < len5, count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r) < 2 ^ 20)
    (hT6_lt : ∀ i < 2 * dims.prod * h, ∀ r < len6, count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r) < 2 ^ 20)
    (hT7_lt : ∀ i < 2 * dims.prod * h, ∀ r < len7, count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r) < 2 ^ 20)
    (hloop : loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < q, a.Coprime q → ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hst_ok' : (buildRefZonesFast fuel M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB (Nat.mul 420 fWd)
      (dDen.mul (phiQ.mul M0v)) (resv.mul phiQ) (Nat.mul 840 phiQ) (winBase.mul B_A) ((winBase.mul B_A).add B_C)
      W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo
      (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur).ok = true := by
    rw [← hst_def]; exact hst_ok
  have hzones := buildRefZonesFast_sound hfuel hM hbM hwd hW (by omega) hphi hdDen hfWd hc1 hc2 rfl rfl rfl rfl rfl rfl
    hdMax_lt hwb_lt hM_wb hjMin hjLt hchkZ hs0_jMin hwinLen_ub hjMax_ub hu hm hb_win hw_win h16 hp
    ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet dCur rCur hinv hcor hdCur hst_ok'
  rcases hzones with ⟨loFn2, hiDiffFn2, nodes, hst_lo, hst_hi, hbounds, hlen_ge2, hhead_jMin, hhead_s0, hlast_jMax, hadj, hnodes_list⟩
  rw [← hst_def] at hst_lo hst_hi
  let hiFn2 : ℕ → ℕ := fun m => 2 ^ 73 - hiDiffFn2 m
  have hlo2_w : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81 := by
    rw [hctx_lo2, hst_lo]; rfl
  have hhi2_w : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81) := by
    have hsub := shl81_hiDiff_sub mBlk hiDiffFn2 (fun m hm => (hbounds m hm).2)
    have hhi_sub_eq : Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW = word (2 ^ 81) mBlk hiFn2 := by
      rw [hst_hi]; exact hsub
    rw [hctx_hi2, hhi_sub_eq, show Nat.sub (Nat.shiftLeft 1 75) 1 = 2 ^ 75 - 1 by decide]; rfl
  have hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74 := fun m hm =>
    ⟨(hbounds m hm).1.trans (by decide), lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩
  have hloop_get := (loopS3B21_get ctx 1 T1 T2 T3 T4 T5 T6 T7 hloop).2.2.2.2.2.2
  have hbij := unitElem_bij q dims hv h hh genVals hchkU
  have hM_B0 : M0v ≤ B0 := hM_lt.le.trans (by decide)
  have hB0_log : Contains ⟨bb, (bb : ℤ) + 1⟩ ((M0v : ℝ) * Real.log (B0 : ℝ)) :=
    contains_B0_of_fastEdge hM hu hm (seedPow_covers hu)
      (hp _ hbb_rng.1 hbb_rng.2.1) (hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) hbb_le hbb_gt hM_B0
  intro a ha hc
  have ham : a ∈ unitsFinset q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hc⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := hbij.2.2 a ham
  have ha_mod : unitElem q dims h genVals i % q = a := by rw [hi_eq, Nat.mod_eq_of_lt ha]
  have hi_T1 : i < T1.length := by rw [hT1_len]; exact hi_lt
  have hsalt_lt : 1 + i < 512 := by omega
  have hs3 := checkOneRes21_sound hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37
    ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩ hbb_gt hbb_eq hwb_ge hwb_lt
    hmBlk_pos hmBlk_lt hmBlk_kB hnCol hlenB_col hsalt_lt q a ctx
    hctx_off hctx_wb hctx_mBlk hpref2 hpref3 hpref4 hpref5 hpref6 hsh7
    hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 hl2 hl3 hl4 hl5 hl6 hl7 hl7s
    hp2_col hp3_col hp4_col hp5_col hp6_col
    loFn2 hiFn2
    hoW1 hoWhi1 hmW81 hmW1_63 hb29_63 hb32_63 hmWin hmT7s hmP2 hmP3 hmP4 hmP5 hmP6 hmCol63 hB63 hB63Sq hbms1_63 hwMasks
    hlo2_w hhi2_w hlt_ref
    (T1.getD i 0) (T2.getD i 0) (T3.getD i 0) (T4.getD i 0) (T5.getD i 0) (T6.getD i 0) (T7.getD i 0)
    (by simpa [ha_mod] using hT1_eq i hi_lt) (by simpa [ha_mod] using hT2_eq i hi_lt)
    (by simpa [ha_mod] using hT3_eq i hi_lt) (by simpa [ha_mod] using hT4_eq i hi_lt)
    (by simpa [ha_mod] using hT5_eq i hi_lt) (by simpa [ha_mod] using hT6_eq i hi_lt)
    (by simpa [ha_mod] using hT7_eq i hi_lt)
    (by simpa [ha_mod] using hT1_lt i hi_lt) (by simpa [ha_mod] using hT2_lt i hi_lt)
    (by simpa [ha_mod] using hT3_lt i hi_lt) (by simpa [ha_mod] using hT4_lt i hi_lt)
    (by simpa [ha_mod] using hT5_lt i hi_lt) (by simpa [ha_mod] using hT6_lt i hi_lt)
    (by simpa [ha_mod] using hT7_lt i hi_lt)
    (hloop_get i hi_T1)
  let N := nodes.length - 1
  have hnPos : 0 < N := by dsimp [N]; omega
  let g : ℕ → ℕ := fun t => (nodes.getD t (0, 0, 0)).1
  let edge := fun j => fastEdge unit (atIndex (atIndex unit 256)) j
  have hmem_getD : ∀ t < nodes.length, nodes.getD t (0, 0, 0) ∈ nodes := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact List.getElem_mem ht
  have hg_zero : g 0 = jMin := by
    dsimp [g]; rw [← hhead_jMin]; cases nodes with
    | nil => simp at hlen_ge2
    | cons _ _ => rfl
  have hg_N : g N = jMax := by
    dsimp [g, N]
    rw [← hlast_jMax, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    rfl
  have hg_mono : ∀ t < N, g t < g (t + 1) := fun t ht => by
    have ha' := hadj t (by dsimp [N] at ht; omega)
    dsimp only at ha'; dsimp [g]; omega
  have hg_jMin_le : ∀ t ≤ N, jMin ≤ g t := fun t ht => by
    induction t with
    | zero => rw [hg_zero]
    | succ t ih => exact le_trans (ih (Nat.le_of_succ_le ht)) (hg_mono t (Nat.lt_of_succ_le ht)).le
  have hg_le_jMax : ∀ t ≤ N, g t ≤ jMax := fun t ht => by
    have hstep : ∀ k, t + k ≤ N → g t ≤ g (t + k) := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (hg_mono (t + k) hk).le
    have hdiff := hstep (N - t) (Nat.le_of_eq (Nat.add_sub_of_le ht))
    rwa [Nat.add_sub_of_le ht, hg_N] at hdiff
  have hnd_get : ∀ t ≤ N,
      let nd := nodes.getD t (0, 0, 0)
      nd.2.1 < mBlk ∧ ZoneNodeOk M0v bb wd D q resv W winBase jMin jMax hiBound edge loFn2 hiDiffFn2 nd.1 nd.2.1 nd.2.2 :=
    fun t ht => hnodes_list _ (hmem_getD t (by dsimp [N] at ht; omega))
  have hlow_edge : edge (g 0) ≤ 10000000000 := by
    have h0 := (hnd_get 0 (Nat.zero_le N)).2
    exact h0.2.2.2.2.2.2.1 hg_zero
  have hhigh_edge : hiBound ≤ edge (g N) := by
    have hN := (hnd_get N (le_refl N)).2
    exact hN.2.2.2.2.2.2.2.1 hg_N
  have hx2 : ∀ t ≤ N, 2 ≤ edge (g t) := fun t ht =>
    (hnd_get t ht).2.2.1.trans' (by decide)
  have hmono : ∀ t < N, edge (g t) ≤ edge (g (t + 1)) := fun t ht => by
    have ht0 := hj_tile (g t) (hg_jMin_le t ht.le) (hg_le_jMax t ht.le)
    have ht1 := hj_tile (g (t + 1)) (hg_jMin_le (t + 1) ht) (hg_le_jMax (t + 1) ht)
    exact fastEdge_mono_tile hM hu hm hp ht0.1 ht0.2 ht1.1 ht1.2 (hg_mono t ht).le
  have hlog : ∀ t < N, Real.log (edge (g (t + 1)) : ℝ) < ((g (t + 1) : ℝ) + 1) / M0v := fun t ht => by
    have hx_100k : 100000 ≤ edge (g (t + 1)) := (hnd_get (t + 1) ht).2.2.1
    have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (j := g (t + 1)) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
    have hpos : (0 : ℝ) < edge (g (t + 1)) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100000) hx_100k)
    have hlg := (Real.log_lt_iff_lt_exp hpos).mpr hlt
    simpa [Nat.cast_add] using hlg
  have hnode_r : ∀ t ≤ N,
      let nd := nodes.getD t (0, 0, 0)
      let x := edge nd.1
      let xNext := edge (nd.1 + 3 * nd.2.2)
      (-((M0v : ℝ) * x / (840 * ((nd.1 : ℝ) + (3 * nd.2.2 : ℕ) + 1))) + (resv : ℝ) ≤
        (psi q a x - x / q.totient) - ((xNext : ℝ) - x) / q.totient) ∧
      ((psi q a x - x / q.totient) + ((x : ℝ) - edge (nd.1 - 3 * nd.2.2)) / q.totient + (resv : ℝ) ≤
        (M0v : ℝ) * edge (nd.1 - 3 * nd.2.2) / (840 * ((nd.1 : ℝ) + 1))) := fun t ht => by
    have hnd := hnd_get t ht
    let nd := nodes.getD t (0, 0, 0)
    have hm_lt : nd.2.1 < mBlk := hnd.1
    have hzn := hnd.2
    have hshort := hs3 nd.2.1 hm_lt
    dsimp only at hshort
    have hj_eq : winBase + (3 * nd.2.1 + 2) = nd.1 := hzn.1.symm
    rw [hj_eq] at hshort
    have hx_100k : 100000 ≤ edge nd.1 := hzn.2.1
    have hx_le : edge nd.1 ≤ 1200000000000 := hzn.2.2.1
    obtain ⟨rNode, hr_cor, hr_chk⟩ := hzn.2.2.2.2.2.2.2.2
    have hjt_lo : jMin ≤ nd.1 := by rw [show nd.1 = g t from rfl]; exact hg_jMin_le t ht
    have hjt_hi : nd.1 ≤ jMax := by rw [show nd.1 = g t from rfl]; exact hg_le_jMax t ht
    have htile_j := hj_tile nd.1 hjt_lo hjt_hi
    have hcont_j := contains_log_of_fastEdge hM hu hm (seedPow_covers hu)
      (hp _ htile_j.1 htile_j.2) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
    have hsb := short_bounds (W := W) hM B0_pos hWeq hc
      (le_trans (by decide : 7 ≤ 8) (le_trans (hjMin ▸ Nat.le_add_left 8 winBase) hjt_lo))
      (fastEdge_ge_exp hM hu hm (seedPow_covers hu) (hp _ htile_j.1 htile_j.2))
      (by
        have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
        exact (Real.log_lt_iff_lt_exp (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 100000) hx_100k)).mpr hlt)
    dsimp only at hsb
    have hM0_pos_r : (0 : ℝ) < 420 * M0v := by positivity
    let u := 3 * nd.2.1 + 2
    let biasLo := B_ref + B_winLo winBase u
    let biasHi := B_ref + B_winHi winBase u
    have hu_ub : u < 3 * mBlk := by
      have hm1 : nd.2.1 + 1 ≤ mBlk := hm_lt
      dsimp [u]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (by calc 3 * nd.2.1 + 3 = 3 * (nd.2.1 + 1) := by ring
          _ ≤ 3 * mBlk := Nat.mul_le_mul_left 3 hm1)
    have hu_ub19 : u < 2 ^ 19 := lt_of_lt_of_le hu_ub (le_trans (Nat.le_add_right _ _) hwinLen_ub.le)
    have hbiasLo_lt : biasLo < bias := B_winLo_lt_bias hwb_lt hu_ub19
    have hbiasHi_lt : biasHi < bias := B_winHi_lt_bias hwb_lt hu_ub19
    have hlo_nonneg : 0 ≤ ((loFn2 nd.2.1 : ℕ) : ℤ) - biasLo + bias := by
      have : (biasLo : ℤ) < bias := by exact_mod_cast hbiasLo_lt
      omega
    have hhi_nonneg : 0 ≤ (((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - biasHi + bias) := by
      have : (biasHi : ℤ) < bias := by exact_mod_cast hbiasHi_lt
      omega
    have hshortLo_Z : (((((loFn2 nd.2.1 : ℕ) : ℤ) - biasLo + bias).toNat : ℤ) - bias : ℤ) ≤
        420 * (lowTerm q wheel B0 (logBin M0v) 1 a nd.1 : ℤ) -
          210 * highTerm q wheel B0 (logBin M0v) 2 a nd.1 +
          140 * lowTerm q wheel B0 (logBin M0v) 3 a nd.1 -
          105 * highTerm q wheel B0 (logBin M0v) 4 a nd.1 +
          84 * lowTerm q wheel B0 (logBin M0v) 5 a nd.1 -
          70 * highTerm q wheel B0 (logBin M0v) 6 a nd.1 +
          60 * lowTerm q wheel B0 (logBin M0v) 7 a nd.1 := by
      rw [Int.toNat_of_nonneg hlo_nonneg, add_sub_cancel_right]; exact hshort.1
    have hshortHi_Z : (420 * (highTerm q wheel B0 (logBin M0v) 1 a nd.1 : ℤ) -
          210 * lowTerm q wheel B0 (logBin M0v) 2 a nd.1 +
          140 * highTerm q wheel B0 (logBin M0v) 3 a nd.1 -
          105 * lowTerm q wheel B0 (logBin M0v) 4 a nd.1 +
          84 * highTerm q wheel B0 (logBin M0v) 5 a nd.1 -
          70 * lowTerm q wheel B0 (logBin M0v) 6 a nd.1 +
          60 * highTerm q wheel B0 (logBin M0v) 7 a nd.1 : ℤ) ≤
        (((((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - biasHi + bias).toNat : ℤ) - bias : ℤ) := by
      rw [Int.toNat_of_nonneg hhi_nonneg, add_sub_cancel_right]; exact hshort.2
    have hshortLo : ((((((loFn2 nd.2.1 : ℕ) : ℤ) - biasLo + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) ≤
        ∑ k ∈ (Finset.range (edge nd.1 + 1)).filter (fun n => n % q = a % q),
          Bmor10797aCore.WheelCert.short W B0 k := by
      rw [div_le_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
      exact (Int.cast_le.mpr hshortLo_Z).trans hsb.1
    have hshortHi : (∑ k ∈ (Finset.range (edge nd.1 + 1)).filter (fun n => n % q = a % q),
          Bmor10797aCore.WheelCert.short W B0 k) ≤
        ((((((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - biasHi + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) := by
      rw [le_div_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
      exact hsb.2.trans (Int.cast_le.mpr hshortHi_Z)
    have hnd_r := nodeCheckRStride_sound hM B0_pos hW hWeq hw1 hwd (by omega) hdiv ha hc
      (by omega : 3 ≤ edge nd.1)
      (lt_of_le_of_lt hx_le (by decide : 1200000000000 < (B0 + 1) * (B0 + 1)))
      (lt_of_le_of_lt hx_le (by decide : 1200000000000 < 37 ^ 8))
      ((Nat.pow_le_pow_left hx_le 2).trans (by decide : 1200000000000 ^ 2 ≤ B0 ^ 3))
      hden ep hE he hD hr_cor hcont_j hB0_log hshortLo hshortHi hr_chk
    have hpsi_eq : psi q a (edge nd.1) =
        ∑ k ∈ (Finset.range (edge nd.1 + 1)).filter (fun n : ℕ => n % q = a % q),
          ArithmeticFunction.vonMangoldt k := by
      rw [psi, Nat.mod_eq_of_lt ha]
    rw [← hpsi_eq] at hnd_r
    exact hnd_r
  have hS_le_s0 : ∀ t ≤ N, (nodes.getD t (0, 0, 0)).2.2 ≤ firstZoneStride zones := by
    intro t ht
    have h0 : (nodes.getD t (0, 0, 0)).2.2 ≤ (nodes.getD 0 (0, 0, 0)).2.2 := by
      induction t with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (hadj k (by dsimp [N] at ht; omega)).2.2 (ih (Nat.le_of_succ_le ht))
    have hhd : nodes.getD 0 (0, 0, 0) = nodes.head! := by
      cases nodes with
      | nil => simp at hlen_ge2
      | cons _ _ => rfl
    exact le_trans h0 (by rw [hhd]; exact le_of_eq hhead_s0)
  have hnodes_grid : ∀ t < N,
      (-((M0v : ℝ) * edge (g t) / (840 * ((g (t + 1) : ℝ) + 1))) + (resv : ℝ) ≤
        (psi q a (edge (g t)) - edge (g t) / q.totient) -
        ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient) ∧
      ((psi q a (edge (g (t + 1))) - edge (g (t + 1)) / q.totient) +
        ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient + (resv : ℝ) ≤
        (M0v : ℝ) * edge (g t) / (840 * ((g (t + 1) : ℝ) + 1))) := fun t ht => by
    have ha_step := hadj t (by dsimp [N] at ht; omega)
    dsimp only at ha_step
    let ndA := nodes.getD t (0, 0, 0)
    let ndB := nodes.getD (t + 1) (0, 0, 0)
    have hrA := (hnode_r t ht.le).1
    have hrB := (hnode_r (t + 1) ht).2
    have hj_eq_B : ndB.1 = g (t + 1) := rfl
    have hj_eq_A : ndA.1 = g t := rfl
    have hs_le : 3 * ndB.2.2 ≤ 3 * ndA.2.2 := Nat.mul_le_mul_left 3 ha_step.2.2
    have hgt1_tile : b0 ≤ g (t + 1) / 256 ∧ g (t + 1) / 256 < b0 + nMax :=
      hj_tile (g (t + 1)) (hg_jMin_le (t + 1) ht) (hg_le_jMax (t + 1) ht)
    have hnext_tile : b0 ≤ (ndA.1 + 3 * ndA.2.2) / 256 ∧ (ndA.1 + 3 * ndA.2.2) / 256 < b0 + nMax := by
      have hsA := hS_le_s0 t ht.le
      have hjA_lo := hg_jMin_le t ht.le
      have hjA_hi := hg_le_jMax t ht.le
      have hmin_le : (jMin - 3 * firstZoneStride zones) / 256 ≤ (ndA.1 + 3 * ndA.2.2) / 256 :=
        Nat.div_le_div_right ((Nat.sub_le jMin _).trans (hjA_lo.trans (hj_eq_A ▸ Nat.le_add_right _ _)))
      have hmax_le : (ndA.1 + 3 * ndA.2.2) / 256 ≤ (jMax + 3 * firstZoneStride zones) / 256 :=
        Nat.div_le_div_right (Nat.add_le_add (hj_eq_A ▸ hjA_hi) (Nat.mul_le_mul_left 3 hsA))
      exact ⟨le_trans (le_trans hb_win htLo_le) hmin_le, lt_of_le_of_lt hmax_le (lt_of_lt_of_le htHi_lt hw_win)⟩
    have hgt1_le_next : g (t + 1) ≤ ndA.1 + 3 * ndA.2.2 := by
      rw [← hj_eq_B, ha_step.1]
      exact Nat.add_le_add_left hs_le ndA.1
    have hex_le : edge (g (t + 1)) ≤ edge (ndA.1 + 3 * ndA.2.2) :=
      fastEdge_mono_tile hM hu hm hp hgt1_tile.1 hgt1_tile.2 hnext_tile.1 hnext_tile.2 hgt1_le_next
    constructor
    · have hw1_s := lower_bound_weaken_S hM (Nat.zero_lt_of_lt hq) hs_le hex_le hrA
      have heq_den : (ndA.1 : ℝ) + (3 * ndB.2.2 : ℕ) + 1 = (g (t + 1) : ℝ) + 1 := by
        exact_mod_cast congrArg (· + 1) (ha_step.1.symm.trans hj_eq_B)
      rw [heq_den] at hw1_s
      exact hw1_s
    · have hsub_eq : (nodes.getD (t + 1) (0, 0, 0)).1 - 3 * (nodes.getD (t + 1) (0, 0, 0)).2.2 = g t := by
        rw [ha_step.1, Nat.add_sub_cancel]
      rw [hsub_eq] at hrB
      exact hrB
  exact between_mid_resv_grid (Nat.zero_lt_of_lt hq) hM hnPos hg_mono hlow_edge hhigh_edge hx2 hmono hlog hnodes_grid


def mkModS3BCtx21 (off nCol63 : ℕ) (m : ModCfg21) (len7s : ℕ) (st : RefZonesAcc) : S3BCtx21 :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 off)
  let sh7 := Nat.sub (Nat.mul 7 off) m.winBase
  let oW := fastOnes 81 m.mBlk
  let oW1 := fastOnes 81 (Nat.add m.mBlk 1)
  let oWhi1 := Nat.shiftLeft oW1 80
  let mW81 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 81 (Nat.add m.mBlk 1))) 1
  let oW1_63 := fastOnes 63 (Nat.add m.mBlk 1)
  let mW_w1_63 := Nat.mul oW1_63 (Nat.sub (2 ^ 21) 1)
  let b29_63 := Nat.mul oW1_63 (Nat.shiftLeft 1 29)
  let b32_63 := Nat.mul oW1_63 (Nat.shiftLeft 1 32)
  let mWin := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 (Nat.mul 3 m.mBlk))) 1
  let mT7s := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 len7s)) 1
  let mPref2 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 pref2)) 1
  let mPref3 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 pref3)) 1
  let mPref4 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 pref4)) 1
  let mPref5 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 pref5)) 1
  let mPref6 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 pref6)) 1
  let mCol63 := Nat.mul (fastOnes 63 nCol63) (Nat.sub (2 ^ 21) 1)
  let B63m1 := Nat.sub (2 ^ 63) 1
  let B63m1Sq := Nat.mul B63m1 B63m1
  let bmsK1_63 := (mkBitSelMasksK 63 m.kBits m.mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63)
  let wMasks63_81 := mkFastWidenMasksAux 63 81 (Nat.add m.kBits 1) (Nat.add m.kBits 1)
  let refLo2Sh := Nat.shiftLeft st.loW 81
  let refHi2Sh := Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
    (Nat.shiftLeft (Nat.sub (Nat.mul oW (Nat.shiftLeft 1 73)) st.hiDiffW) 81)
  ⟨off, m.winBase, m.mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
    oW1, oWhi1, mW81, mW_w1_63, b29_63, b32_63, mWin, mT7s,
    mPref2, mPref3, mPref4, mPref5, mPref6, mCol63, B63m1, B63m1Sq,
    bmsK1_63, wMasks63_81, refLo2Sh, refHi2Sh⟩


private def buildModRefZonesOpt (b : BucketCfg) (ewinTiles dLogList : List ℕ) (m : ModCfg21)
    (phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC : ℕ)
    (opt : Option (ℕ × List ℕ × RegNat)) : RefZonesAcc :=
  match opt with
  | none => ⟨false, 0, 0, 0, 0, 0, 0, [], RegNat.empty⟩
  | some (dCur, dLogs, rCur) =>
    buildRefZonesFast 20 b.M (Nat.sub b.bb b.M) m.D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC m.W m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) b.winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList
      m.zones dCur dLogs rCur


private theorem buildModRefZonesOpt_ok {b ewinTiles dLogList m phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC opt st}
    (h1 : st = buildModRefZonesOpt b ewinTiles dLogList m phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC opt)
    (h2 : st.ok = true) :
    ∃ dCur dLogs rCur, opt = some (dCur, dLogs, rCur) ∧
      st = buildRefZonesFast 20 b.M (Nat.sub b.bb b.M) m.D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c840phi wbBA wbBABC m.W m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) b.winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList
        m.zones dCur dLogs rCur := by
  rcases opt with _ | ⟨dCur, dLogs, rCur⟩
  · dsimp only [buildModRefZonesOpt] at h1; rw [h1] at h2; cases h2
  · exact ⟨dCur, dLogs, rCur, rfl, h1⟩


def buildModRefZones (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ) (m : ModCfg21) : RefZonesAcc :=
  let phiQ := Nat.mul (Nat.mul 2 m.dims.prod) m.h
  let dDen := Nat.mul (Nat.mul (Nat.mul 420 b.M) F) m.wd
  let fWd := Nat.mul F m.wd
  let c420phi := Nat.mul 420 phiWheel
  let c420FphiB := Nat.mul (Nat.mul (Nat.mul 420 F) phiWheel) B0
  let c420fWd := Nat.mul 420 fWd
  let dDenPhiM := Nat.mul dDen (Nat.mul phiQ b.M)
  let resvPhi := Nat.mul m.resv phiQ
  let c840phi := Nat.mul 840 phiQ
  let wbBA := Nat.mul m.winBase B_A
  let wbBABC := Nat.add wbBA B_C
  let dLogList := unpack24Tree 14 dLogWord (Nat.add b.dMaxBatch 1) []
  buildModRefZonesOpt b ewinTiles dLogList m phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
    (advanceRegNat m.W c420FphiB (Nat.sub b.bb b.M) 36 0 (dropN 1 dLogList) RegNat.empty)


private theorem buildModRefZones_spec {b : BucketCfg} {dLogWord : ℕ} {ewinTiles : List ℕ} {m : ModCfg21}
    {st : RefZonesAcc} (hst_def : st = buildModRefZones b dLogWord ewinTiles m) (hst_ok : st.ok = true) :
    let phiQ := 2 * m.dims.prod * m.h
    let dDen := 420 * b.M * F * m.wd
    let fWd := F * m.wd
    let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
    ∃ dCur dLogs rCur,
      advanceRegNat m.W (420 * F * phiWheel * B0) (b.bb - b.M) 36 0 (dLogList.drop 1) RegNat.empty =
        some (dCur, dLogs, rCur) ∧
      st = buildRefZonesFast 20 b.M (b.bb - b.M) m.D phiQ dDen fWd (420 * phiWheel)
        (420 * F * phiWheel * B0) (Nat.mul 420 fWd) (dDen.mul (phiQ.mul b.M))
        (m.resv.mul phiQ) (Nat.mul 840 phiQ) (m.winBase.mul B_A) ((m.winBase.mul B_A).add B_C)
        m.W m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
        b.winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList m.zones dCur dLogs rCur := by
  dsimp only
  unfold buildModRefZones at hst_def
  obtain ⟨dCur, dLogs, rCur, hadv, hst_f⟩ := buildModRefZonesOpt_ok hst_def hst_ok
  rw [dropN_eq] at hadv
  exact ⟨dCur, dLogs, rCur, by simpa only [nat_mul_eq, nat_sub_eq, nat_add_eq] using hadv, hst_f⟩


def verifyMod21Meta (b : BucketCfg) (m : ModCfg21) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 b.off)
  let sh7 := Nat.sub (Nat.mul 7 b.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len7 := Nat.sub winLen sh7
  let s0 := firstZoneStride m.zones
  let stepS0 := Nat.mul 3 s0
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  Nat.blt 0 m.h &&
  Nat.ble (Nat.mul (Nat.mul 2 m.dims.prod) m.h) 256 &&
  validDimsB m.dims &&
  checkUnitTable m.q m.dims m.h m.genVals &&
  specInListB m.q m.baseGrp m.gi b.specs &&
  checkModPackSlots m.q m.baseGrp m.dims m.h m.genVals b.groups modGroups modSlots &&
  Nat.ble (Nat.add b.bb 1) m.winBase &&
  Nat.blt m.winBase (2 ^ 22) &&
  Nat.blt 0 m.mBlk &&
  Nat.blt (Nat.add winLen stepS0) (2 ^ 19) &&
  Nat.ble m.mBlk (2 ^ m.kBits) &&
  Nat.ble m.kBits 19 &&
  Nat.ble (Nat.add (Nat.mul 2 b.off) 2) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 3 b.off) 3) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 4 b.off) 4) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 5 b.off) 5) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 6 b.off) 6) m.winBase &&
  Nat.ble m.winBase (Nat.mul 7 b.off) &&
  Nat.ble sh7 winLen &&
  Nat.ble 7 len7 &&
  Nat.ble nCol63 520000 &&
  Nat.ble len2 2097152 &&
  Nat.ble len2 (Nat.add b.lenB b.lenB) &&
  Nat.ble len7 2097152 &&
  Nat.blt 0 s0 &&
  Nat.ble stepS0 m.jMin &&
  Nat.beq m.jMin (Nat.add m.winBase 8) &&
  Nat.blt m.jMin m.jMax &&
  checkZonesValid m.jMin m.jMax m.zones &&
  Nat.ble (Nat.add m.jMax 1) (Nat.add m.winBase winLen) &&
  Nat.ble m.dMax b.dMaxBatch &&
  Nat.ble b.b0 (Nat.div (Nat.sub m.jMin stepS0) 256) &&
  Nat.blt (Nat.div (Nat.add m.jMax stepS0) 256) (Nat.add b.b0 b.nMax) &&
  Nat.ble b.winTileLo (Nat.div (Nat.sub m.jMin stepS0) 256) &&
  Nat.blt (Nat.div (Nat.add m.jMax stepS0) 256) (Nat.add b.winTileLo b.nTilesWin) &&
  checkEndpointCfg m.q m.wd m.W m.pDiv m.epPairs m.E0 &&
  checkDensityCfgOfPeriod m.q m.base m.phiBase m.dLo m.dHi m.inv m.wd m.W m.pDiv m.pExtra m.errNum m.E0 m.D


private def verifyModCore21 (b : BucketCfg) (m : ModCfg21) (st : RefZonesAcc) (T1 : List ℕ) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 b.off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 b.off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 b.off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 b.off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 b.off)
  let sh7 := Nat.sub (Nat.mul 7 b.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len3 := Nat.add pref3 winLen
  let len4 := Nat.add pref4 winLen
  let len5 := Nat.add pref5 winLen
  let len6 := Nat.add pref6 winLen
  let len7 := Nat.sub winLen sh7
  let len7s := Nat.sub len7 7
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  @fBeq Bool (sumT1Vec T1) fun s1 =>
  @fBeq Bool (Bmor10797aConv.widenWord 21 80 (Nat.add (Nat.log2 b.lenB) 1) s1) fun s1w =>
  @fBeq Bool (sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2) fun s2w =>
  @fBeq Bool (sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3) fun s3w =>
  @fBeq Bool (sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4) fun s4w =>
  @fBeq Bool (sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5) fun s5w =>
  @fBeq Bool (sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6) fun s6w =>
  @fBeq Bool (sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7) fun s7w =>
  Nat.beq (Nat.land s2w (Nat.mul (fastOnes 80 len2) (Nat.sub (2 ^ 27) 1))) s2w &&
  Nat.beq (Nat.land s3w (Nat.mul (fastOnes 80 len3) (Nat.sub (2 ^ 27) 1))) s3w &&
  Nat.beq (Nat.land s4w (Nat.mul (fastOnes 80 len4) (Nat.sub (2 ^ 27) 1))) s4w &&
  Nat.beq (Nat.land s5w (Nat.mul (fastOnes 80 len5) (Nat.sub (2 ^ 27) 1))) s5w &&
  Nat.beq (Nat.land s6w (Nat.mul (fastOnes 80 len6) (Nat.sub (2 ^ 27) 1))) s6w &&
  Nat.beq (Nat.land s7w (Nat.mul (fastOnes 80 len7) (Nat.sub (2 ^ 27) 1))) s7w &&
  let l1_2 := Nat.min b.lenB len2
  let l1_3 := Nat.min b.lenB len3
  let l1_5 := Nat.min b.lenB len5
  let l1_7 := Nat.min b.lenB len7
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21 l1_2 T1)) fun T2 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21 len3 T2) (truncVec21 l1_3 T1)) fun T3 =>
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21 len4 T2)) fun T4 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21 len5 T4) (truncVec21 l1_5 T1)) fun T5 =>
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21 len6 T3)) fun T6 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21 len7 T6) (truncVec21 l1_7 T1)) fun T7 =>
  @fBeq Bool (Nat.mul (fastOnes 63 nCol63) (Nat.sub (2 ^ 21) 1)) fun mCol63 =>
  let B63m1 := Nat.sub (2 ^ 63) 1
  let B80m1 := Nat.sub (2 ^ 80) 1
  Nat.beq (sumDigits21_63 mCol63 B63m1 T2) (Nat.mod s2w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T3) (Nat.mod s3w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T4) (Nat.mod s4w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T5) (Nat.mod s5w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T6) (Nat.mod s6w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T7) (Nat.mod s7w B80m1) &&
  let m20 := Nat.sub (2 ^ 20) 1
  checkWordMask (Nat.mul (fastOnes 21 len2) m20) T2 &&
  checkWordMask (Nat.mul (fastOnes 21 len5) m20) T5 &&
  checkWordMask (Nat.mul (fastOnes 21 len6) m20) T6 &&
  checkWordMask (Nat.mul (fastOnes 21 len7) m20) T7 &&
  forceS3BCtx21 (mkModS3BCtx21 b.off nCol63 m len7s st) fun ctx =>
  loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7


def verifyModFromBank72_21_body (b : BucketCfg) (chunkBanks : List (List ℕ)) (m : ModCfg21)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) (st : RefZonesAcc) : Bool :=
  if !(verifyMod21Meta b m modGroups modSlots && st.ok) then false else
  Bmor10797aEngine.forceListN (unpackModT1From72_21 b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanks modGroups modSlots) fun T1 =>
  verifyModCore21 b m st T1


def verifyModFromBank72_21 (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ) (chunkBanks : List (List ℕ))
    (m : ModCfg21) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  forceRefZonesAcc (buildModRefZones b dLogWord ewinTiles m) fun st =>
    verifyModFromBank72_21_body b chunkBanks m modGroups modSlots st


def verifyModFromBank72_21_withRef (b : BucketCfg) (chunkBanks : List (List ℕ)) (m : ModCfg21)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) (st : RefZonesAcc) : Bool :=
  verifyModFromBank72_21_body b chunkBanks m modGroups modSlots st


private theorem lane_lt_of_word_mask_21 {len : ℕ} {vs : List ℕ} {f : ℕ → ℕ → ℕ}
    (hmask : checkWordMask (fastOnes 21 len * (2 ^ 20 - 1)) vs = true)
    (hvs_eq : ∀ i < vs.length, vs.getD i 0 = word (2 ^ 21) len (f i))
    (h21 : ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 21) :
    ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 20 := by
  intro i hi r hr
  have hcw := (checkWordMask_sound 21 20 len (fastOnes 21 len * (2 ^ 20 - 1))
    (by decide) (by decide) rfl vs hmask i hi).2 r hr
  rw [hvs_eq i hi, Bmor10797aConv.lane_word 21 len (f i) (h21 i hi) hr] at hcw
  exact hcw


private theorem of_forceListN {xs : List ℕ} {f : List ℕ → Bool}
    (h : Bmor10797aEngine.forceListN xs f = true) : ∃ v, v = xs ∧ f v = true :=
  ⟨xs, rfl, by rwa [Bmor10797aEngine.forceListN_eq] at h⟩


private theorem of_fBeq {x : ℕ} {f : ℕ → Bool}
    (h : @fBeq Bool x f = true) : ∃ v, v = x ∧ f v = true :=
  ⟨x, rfl, by rwa [fBeq_eq] at h⟩


private theorem of_and_true {a b : Bool}
    (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem verifyModCore21_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc} {T1 : List ℕ}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hst_def : st = buildModRefZones b dLogWord ewinTiles m)
    (hmeta : verifyMod21Meta b m modGroups modSlots = true)
    (hst_ok : st.ok = true)
    (hT1_len : T1.length = 2 * m.dims.prod * m.h)
    (hT1_ext : ∀ i < 2 * m.dims.prod * m.h,
      T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r)) ∧
      ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 64)
    (hok : verifyModCore21 b m st T1 = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  subst htile
  have hb' := hb
  unfold checkBucketMeta at hb'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
  rcases hb' with ⟨hmOk, hM_pos, hM_lt, hbM, hnMax_pos, hbd_16k, hnTilesDL_pos, hdMax37, hdMax9409, hdl_bd,
    hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, hlenB_cap, hlenB_col, hnCol_b, hoff_37, hbb_le, hbb_gt,
    hwin_lo, hwin_hi, hnPages_pos, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
    _, _, _, _, _, _⟩
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hpg_hi hsk_cov
  have hu : Covers b.M 1 b.unit := by
    apply unit_covers_of_M b.M b.unit
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hmOk
    rcases hmOk with (((((h | h) | h) | h) | h) | h) | h
    · left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; right; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
  have hm := checkMicro_of_fast b.unit b.loWord b.hiWord hmicro
  have hp : ∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true :=
    checkTilesAt_ok (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hbd_16k)) (Nat.le_of_lt hbd_16k) htiles
  have hdl_sound := checkDLogPack24_sound hM_pos hu hm b.b0 b.nTilesDLog b.dMaxBatch
    (by omega) (fun t ht1 ht2 => hp t ht1 (by omega)) dLogWord hdlog
  dsimp only at hdl_sound
  rcases hdl_sound with ⟨hdLen, hdGet⟩
  have hmeta' := hmeta
  unfold verifyMod21Meta at hmeta'
  dsimp only at hmeta'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hmeta'
  rcases hmeta' with ⟨hh_pos, hphi_ub, hv_d, hchkU, _, _, hwb_ge, hwb_lt, hmBlk_pos,
    hwinLen_s0, hmBlk_kB, _, hwb2, hwb3, hwb4, hwb5, hwb6, hwb7, hsh7_le, hlen7_ge, hnCol63,
    hlen2_cap, hlen2_le, hlen7_cap, hs0_pos, hs0_jMin, hjMin, hjLt, hchkZ, hjMax_ub, hdMax_le,
    hj_b0, hj_nMax, hwin_tLo_le, hwin_tHi_lt, hep_ok, hden_ok⟩
  have hwinLen : 3 * m.mBlk < 2 ^ 19 := by omega
  have hmBlk_lt : m.mBlk < 2 ^ 18 := by omega
  have hv_dims : ValidDims m.dims := validDimsB_sound m.dims hv_d
  have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
  obtain ⟨E, hW, hWeq, hdiv, hden, hE0, hD⟩ := checkDensityCfgOfPeriod_sound hPer hden_ok
  obtain ⟨hq1, hwd, hW1, hep⟩ := checkEndpointCfg_sound hep_ok
  have hw1 : 1 < m.W := by
    have hwl : 1 < wheel := by decide
    exact lt_of_lt_of_le hwl (Nat.le_of_dvd hW1 hW)
  have hoff_rng : b.b0 ≤ b.off / 256 ∧ b.off / 256 < b.b0 + b.nMax := by
    have : b.off / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
    exact ⟨hoff_b0, by omega⟩
  have hbb_rng : b.b0 ≤ b.bb / 256 ∧ b.bb / 256 < b.b0 + b.nMax ∧
      b.b0 ≤ (b.bb + 1) / 256 ∧ (b.bb + 1) / 256 < b.b0 + b.nMax := by
    have h1 : b.off / 256 ≤ b.bb / 256 := Nat.div_le_div_right (by omega)
    have h2 : b.bb / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
    exact ⟨by omega, by omega, by omega, hbb_nMax⟩
  have hlenB_pos : 0 < b.lenB := by
    have h37 := (fastEdge_le_index hM_pos hu hm (seedPow_covers hu)
      (by simpa [tileSize] using hp _ hoff_rng.1 hoff_rng.2) (by decide : 0 < 37)).mp hoff_37
    have hbb := fastEdge_le_index hM_pos hu hm (seedPow_covers hu)
      (by simpa [tileSize] using hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) (by decide : 0 < 37)
    have h37_lt : 37 < fastEdge b.unit (atIndex (atIndex b.unit 256)) (b.bb + 1) :=
      lt_of_le_of_lt (by decide : 37 ≤ B0) hbb_gt
    by_contra hnot
    have : b.bb + 1 ≤ b.off := by omega
    have := hbb.mpr (this.trans h37)
    omega
  let phiQ := 2 * m.dims.prod * m.h
  have hphiQ : phiQ = m.q.totient := by
    have hchk' := hchkU
    unfold checkUnitTable at hchk'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
    have htot := hchk'.1.2
    rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at htot
    calc phiQ = 2 * m.dims.prod * m.h := rfl
      _ = m.dims.prod * (2 * m.h) := by ring
      _ = m.q.totient := htot
  have hbij_units : ∀ i < phiQ, 1 ≤ unitElem m.q m.dims m.h m.genVals i ∧ unitElem m.q m.dims m.h m.genVals i < m.q := fun i hi => by
    have hi' := mem_unitsFinset_iff.mp (hbij.1 i hi)
    refine ⟨?_, hi'.1⟩
    by_contra h0
    have hz : unitElem m.q m.dims m.h m.genVals i = 0 := by omega
    have := hi'.2; rw [hz] at this; simp at this; omega
  let pref2 := m.winBase - 2 * b.off
  let pref3 := m.winBase - 3 * b.off
  let pref4 := m.winBase - 4 * b.off
  let pref5 := m.winBase - 5 * b.off
  let pref6 := m.winBase - 6 * b.off
  let sh7 := 7 * b.off - m.winBase
  let winLen := 3 * m.mBlk
  let len2 := pref2 + winLen
  let len3 := pref3 + winLen
  let len4 := pref4 + winLen
  let len5 := pref5 + winLen
  let len6 := pref6 + winLen
  let len7 := winLen - sh7
  let len7s := len7 - 7
  let nCol63 := (max b.lenB len2 + 2) / 3
  let l1_2 := Nat.min b.lenB len2
  let l1_3 := Nat.min b.lenB len3
  let l1_5 := Nat.min b.lenB len5
  let l1_7 := Nat.min b.lenB len7
  have hlen_ord : len7 ≤ len6 ∧ len6 ≤ len5 ∧ len5 ≤ len4 ∧ len4 ≤ len3 ∧ len3 ≤ len2 := by
    dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
  have hlen_pos : 0 < len2 ∧ 0 < len3 ∧ 0 < len4 ∧ 0 < len5 ∧ 0 < len6 ∧ 0 < len7 := by
    dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
  have hlen_cap : len2 ≤ 2097152 ∧ len3 ≤ 2097152 ∧ len4 ≤ 2097152 ∧ len5 ≤ 2097152 ∧ len6 ≤ 2097152 ∧ len7 ≤ 2097152 := by omega
  have hlen_col : b.lenB ≤ 3 * nCol63 ∧ len2 ≤ 3 * nCol63 ∧ len3 ≤ 3 * nCol63 ∧ len4 ≤ 3 * nCol63 ∧
      len5 ≤ 3 * nCol63 ∧ len6 ≤ 3 * nCol63 ∧ len7 ≤ 3 * nCol63 := by
    have hdm : max b.lenB len2 ≤ 3 * nCol63 := by dsimp [nCol63]; omega
    omega
  have hnCol_le_700k : nCol63 ≤ 700000 := le_trans hnCol63 (by decide)
  have hbb_rng' : b.b0 ≤ (b.bb + 1) / 256 ∧ (b.bb + 1) / 256 < b.b0 + b.nMax := ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩
  unfold verifyModCore21 at hok
  obtain ⟨s1, hs1_def, hok⟩ := of_fBeq hok
  obtain ⟨s1w, hs1w_def, hok⟩ := of_fBeq hok
  obtain ⟨s2w, hs2w_def, hok⟩ := of_fBeq hok
  obtain ⟨s3w, hs3w_def, hok⟩ := of_fBeq hok
  obtain ⟨s4w, hs4w_def, hok⟩ := of_fBeq hok
  obtain ⟨s5w, hs5w_def, hok⟩ := of_fBeq hok
  obtain ⟨s6w, hs6w_def, hok⟩ := of_fBeq hok
  obtain ⟨s7w, hs7w_def, hok⟩ := of_fBeq hok
  obtain ⟨hs_all, hok⟩ := of_and_true hok
  simp only [Bool.and_eq_true, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, and_assoc] at hs_all
  rcases hs_all with ⟨hs2_m, hs3_m, hs4_m, hs5_m, hs6_m, hs7_m⟩
  change s2w = sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2 at hs2w_def
  change s3w = sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3 at hs3w_def
  change s4w = sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4 at hs4w_def
  change s5w = sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5 at hs5w_def
  change s6w = sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6 at hs6w_def
  change s7w = sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7 at hs7w_def
  obtain ⟨T2, hT2_def, hok⟩ := of_forceListN hok
  obtain ⟨T3, hT3_def, hok⟩ := of_forceListN hok
  obtain ⟨T4, hT4_def, hok⟩ := of_forceListN hok
  obtain ⟨T5, hT5_def, hok⟩ := of_forceListN hok
  obtain ⟨T6, hT6_def, hok⟩ := of_forceListN hok
  obtain ⟨T7, hT7_def, hok⟩ := of_forceListN hok
  obtain ⟨mCol63, hmCol63_def, hok⟩ := of_fBeq hok
  simp only [forceS3BCtx21_eq, Bool.and_eq_true, Nat.beq_eq, and_assoc] at hok
  rcases hok with ⟨hd2, hd3, hd4, hd5, hd6, hd7, hm2, hm5, hm6, hm7, hloop⟩
  have hT1_eq : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi)
    simpa [Nat.mod_eq_of_lt him.1] using (hT1_ext i hi).1
  have hT1_lt20 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r) < 2 ^ 20 := fun i hi r hr => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi)
    rw [Nat.mod_eq_of_lt him.1]
    exact ((hT1_ext i hi).2 r hr).trans (by decide)
  have hT1_lt21 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 2 ^ 21 := fun i hi r hr =>
    ((hT1_ext i hi).2 r hr).trans (by decide)
  have hc1_21 : ∀ a ∈ unitsFinset m.q, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 a (b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hT1_lt21 i hi r hr
  have hs1_eq : sumT1Vec T1 = word (2 ^ 21) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) :=
    sumT1Vec_eq_21 m.q b.off b.lenB b.M m.dims hv_dims m.h m.genVals hchkU hh_pos hq1 T1 hT1_len hT1_eq
  have htc1_21 : ∀ r < b.lenB, totalCount m.q b.M 1 (b.off + r) < 2 ^ 21 := fun r hr => by
    unfold totalCount
    have hcard : (unitsFinset m.q).card ≤ phiQ := by
      have hsub : unitsFinset m.q ⊆ (Finset.range phiQ).image (unitElem m.q m.dims m.h m.genVals) := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
    have hle : ∀ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r) ≤ 64 := fun c hc => by
      obtain ⟨i, hi, rfl⟩ := hbij.2.2 c hc
      exact ((hT1_ext i hi).2 r hr).le
    calc ∑ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r)
        ≤ ∑ _c ∈ unitsFinset m.q, 64 := Finset.sum_le_sum hle
      _ = (unitsFinset m.q).card * 64 := by simp
      _ ≤ 256 * 64 := Nat.mul_le_mul_right _ (hcard.trans hphi_ub)
      _ < 2 ^ 21 := by decide
  have htc1_27 : ∀ r < b.lenB, totalCount m.q b.M 1 (b.off + r) < 2 ^ 27 := fun r hr =>
    (htc1_21 r hr).trans (by decide)
  have hs1w_eq : s1w = word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) := by
    rw [hs1w_def, hs1_def, nat_add_eq, hs1_eq]
    let dW := Nat.log2 b.lenB + 1
    have hlen_lt : b.lenB ≤ 2 ^ dW := ((Nat.log2_lt hlenB_pos.ne').mp (Nat.lt_succ_self _)).le
    let g := fun r => if r < b.lenB then totalCount m.q b.M 1 (b.off + r) else 0
    have hext : word (2 ^ 21) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 21) (2 ^ dW) g := by
      rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
      exact word_zero_tail (2 ^ 21) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
    have hext_out : word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 80) (2 ^ dW) g := by
      rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
      exact word_zero_tail (2 ^ 80) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
    have hg : ∀ r < 2 ^ dW, g r < 2 ^ 21 := fun r _ => by dsimp [g]; split_ifs with h; exact htc1_21 r h; positivity
    exact (hext ▸ Bmor10797aConv.widenWord_eq 21 80 dW (word (2 ^ 21) (2 ^ dW) g) g (by decide) hg rfl).trans hext_out.symm
  obtain ⟨u2, hs2_w, htc2_u, hu2_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlenB_pos hlenB_pos hlen_pos.1 hlen_cap.1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hs1w_eq hs1w_eq htc1_27 htc1_27 (fun _ _ => by rw [one_mul]) (fun _ _ => by rw [one_mul]) (by rw [← hs2w_def]; exact hs2_m)
  rw [← hs2w_def] at hs2_w
  obtain ⟨u3, hs3_w, htc3_u, hu3_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.1 hlenB_pos hlen_pos.2.1 hlen_cap.2.1 (Or.inr hlen_ord.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) hs2_w hs1w_eq hu2_27 htc1_27 htc2_u (fun _ _ => by rw [one_mul]) (by rw [← hs3w_def]; exact hs3_m)
  rw [← hs3w_def] at hs3_w
  obtain ⟨u4, hs4_w, htc4_u, hu4_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.1 hlen_pos.1 hlen_pos.2.2.1 hlen_cap.2.2.1 (Or.inr (hlen_ord.2.2.2.1.trans hlen_ord.2.2.2.2)) (Or.inr (hlen_ord.2.2.2.1.trans hlen_ord.2.2.2.2)) hs2_w hs2_w hu2_27 hu2_27 htc2_u htc2_u (by rw [← hs4w_def]; exact hs4_m)
  rw [← hs4w_def] at hs4_w
  obtain ⟨u5, hs5_w, htc5_u, hu5_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.1 hlenB_pos hlen_pos.2.2.2.1 hlen_cap.2.2.2.1 (Or.inr hlen_ord.2.2.1) (Or.inl ⟨rfl, rfl⟩) hs4_w hs1w_eq hu4_27 htc1_27 htc4_u (fun _ _ => by rw [one_mul]) (by rw [← hs5w_def]; exact hs5_m)
  rw [← hs5w_def] at hs5_w
  obtain ⟨u6, hs6_w, htc6_u, hu6_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.1 hlen_cap.2.2.2.2.1 (Or.inr hlen_ord.2.1) (Or.inl ⟨rfl, rfl⟩) hs5_w hs1w_eq hu5_27 htc1_27 htc5_u (fun _ _ => by rw [one_mul]) (by rw [← hs6w_def]; exact hs6_m)
  rw [← hs6w_def] at hs6_w
  obtain ⟨u7, hs7_w, htc7_u, hu7_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.2 hlen_cap.2.2.2.2.2 (Or.inr hlen_ord.1) (Or.inl ⟨rfl, rfl⟩) hs6_w hs1w_eq hu6_27 htc1_27 htc6_u (fun _ _ => by rw [one_mul]) (by rw [← hs7w_def]; exact hs7_m)
  rw [← hs7w_def] at hs7_w
  have hT1_eq' : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) :=
    fun i hi => by simpa only [one_mul] using (hT1_ext i hi).1
  have htr1 (lOut : ℕ) (hle : lOut ≤ b.lenB) :
      let v := truncVec21 lOut T1
      v.length = phiQ ∧
      ∀ i < phiQ, v.getD i 0 = word (2 ^ 21) lOut (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) := by
    have hs := truncVec21_sound b.lenB lOut hle T1 (fun i r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r))
      (fun i hi r hr => by simpa [one_mul] using hT1_lt21 i (Nat.lt_of_lt_of_eq hi hT1_len) r hr)
      (fun i hi => hT1_eq' i (Nat.lt_of_lt_of_eq hi hT1_len))
    exact ⟨hs.1.trans hT1_len, fun i hi => hs.2 i (Nat.lt_of_lt_of_eq hi hT1_len.symm)⟩
  have htr1_2 := htr1 l1_2 (Nat.min_le_left _ _)
  have htr1_3 := htr1 l1_3 (Nat.min_le_left _ _)
  have htr1_5 := htr1 l1_5 (Nat.min_le_left _ _)
  have htr1_7 := htr1 l1_7 (Nat.min_le_left _ _)
  have hlen1_cond (lk : ℕ) : 1 = 1 ∧ Nat.min b.lenB lk = b.lenB ∨ lk ≤ Nat.min b.lenB lk := by
    by_cases hle : b.lenB ≤ lk
    · left; exact ⟨rfl, min_eq_left hle⟩
    · right; exact le_of_eq (min_eq_right (by omega)).symm
  obtain ⟨hT2_len, hT2_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 1 l1_2 len2 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.1
    (by by_cases hle : b.lenB ≤ len2 <;> [rw [show l1_2 = b.lenB from min_eq_left hle]; rw [show l1_2 = len2 from min_eq_right (by omega)]]; omega; omega)
    (hlen1_cond len2) (truncVec21 l1_2 T1) htr1_2.1 htr1_2.2
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T2 hT2_def
  have hT2_lt_pow : ∀ i < T2.length, T2.getD i 0 < (2 ^ 21) ^ len2 := fun i hi => by
    rw [hT2_raw i (hT2_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd2 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len2, lane 21 r (T2.getD i 0)) = ∑ r ∈ Finset.range len2, u2 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT2_len, ← sumDigits21_63_eq nCol63 len2 hnCol_le_700k hlen_col.2.1 T2 hT2_lt_pow,
      ← word_mod_80_sum len2 u2 hlen_cap.1 hu2_27, ← hs2_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd2
    exact hd2
  obtain ⟨hc2_u21, hT2_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T2 hT2_len hT2_raw u2 htc2_u hsd2
  have hc2_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 a (2 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc2_u21 i hi r hr
  have htr2_3 := truncVec21_sound len2 len3 hlen_ord.2.2.2.2 T2
    (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
    (fun i hi r hr => hc2_u21 i (hT2_len ▸ hi) r hr) (fun i hi => hT2_raw_w i (hT2_len ▸ hi))
  have htr2_4 := truncVec21_sound len2 len4 (by omega) T2
    (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
    (fun i hi r hr => hc2_u21 i (hT2_len ▸ hi) r hr) (fun i hi => hT2_raw_w i (hT2_len ▸ hi))
  obtain ⟨hT3_len, hT3_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 2 1 len3 l1_3 len3 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.1 (by omega)
    (Or.inr le_rfl) (hlen1_cond len3) (truncVec21 len3 T2) (truncVec21 l1_3 T1) (by simpa [hT2_len] using htr2_3.1) htr1_3.1
    (fun i hi => htr2_3.2 i (hT2_len ▸ hi)) htr1_3.2
    (fun a ha r hr => hc2_21 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.2.2))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T3 hT3_def
  have hT3_lt_pow : ∀ i < T3.length, T3.getD i 0 < (2 ^ 21) ^ len3 := fun i hi => by
    rw [hT3_raw i (hT3_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd3 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len3, lane 21 r (T3.getD i 0)) = ∑ r ∈ Finset.range len3, u3 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT3_len, ← sumDigits21_63_eq nCol63 len3 hnCol_le_700k hlen_col.2.2.1 T3 hT3_lt_pow,
      ← word_mod_80_sum len3 u3 hlen_cap.2.1 hu3_27, ← hs3_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd3
    exact hd3
  obtain ⟨hc3_u21, hT3_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T3 hT3_len hT3_raw u3 htc3_u hsd3
  have hc3_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 a (3 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc3_u21 i hi r hr
  obtain ⟨hT4_len, hT4_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 2 len4 len4 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.1 (by omega)
    (Or.inr le_rfl) (truncVec21 len4 T2) (by simpa [hT2_len] using htr2_4.1) (fun i hi => htr2_4.2 i (hT2_len ▸ hi))
    (fun a ha r hr => hc2_21 a ha r (lt_of_lt_of_le hr (by omega))) T4 hT4_def
  have hT4_lt_pow : ∀ i < T4.length, T4.getD i 0 < (2 ^ 21) ^ len4 := fun i hi => by
    rw [hT4_raw i (hT4_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd4 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len4, lane 21 r (T4.getD i 0)) = ∑ r ∈ Finset.range len4, u4 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT4_len, ← sumDigits21_63_eq nCol63 len4 hnCol_le_700k hlen_col.2.2.2.1 T4 hT4_lt_pow,
      ← word_mod_80_sum len4 u4 hlen_cap.2.2.1 hu4_27, ← hs4_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd4
    exact hd4
  obtain ⟨hc4_u21, hT4_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T4 hT4_len hT4_raw u4 htc4_u hsd4
  have hc4_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 a (4 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc4_u21 i hi r hr
  have htr4_5 := truncVec21_sound len4 len5 hlen_ord.2.2.1 T4
    (fun i r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i) (4 * b.off + r))
    (fun i hi r hr => hc4_u21 i (hT4_len ▸ hi) r hr) (fun i hi => hT4_raw_w i (hT4_len ▸ hi))
  obtain ⟨hT5_len, hT5_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 4 1 len5 l1_5 len5 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.1 (by omega)
    (Or.inr le_rfl) (hlen1_cond len5) (truncVec21 len5 T4) (truncVec21 l1_5 T1) (by simpa [hT4_len] using htr4_5.1) htr1_5.1
    (fun i hi => htr4_5.2 i (hT4_len ▸ hi)) htr1_5.2
    (fun a ha r hr => hc4_21 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.1))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T5 hT5_def
  have hT5_lt_pow : ∀ i < T5.length, T5.getD i 0 < (2 ^ 21) ^ len5 := fun i hi => by
    rw [hT5_raw i (hT5_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd5 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len5, lane 21 r (T5.getD i 0)) = ∑ r ∈ Finset.range len5, u5 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT5_len, ← sumDigits21_63_eq nCol63 len5 hnCol_le_700k hlen_col.2.2.2.2.1 T5 hT5_lt_pow,
      ← word_mod_80_sum len5 u5 hlen_cap.2.2.2.1 hu5_27, ← hs5_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd5
    exact hd5
  obtain ⟨hc5_u21, hT5_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T5 hT5_len hT5_raw u5 htc5_u hsd5
  have htr3_6 := truncVec21_sound len3 len6 (by omega) T3
    (fun i r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i) (3 * b.off + r))
    (fun i hi r hr => hc3_u21 i (hT3_len ▸ hi) r hr) (fun i hi => hT3_raw_w i (hT3_len ▸ hi))
  obtain ⟨hT6_len, hT6_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 3 len6 len6 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.1 (by omega)
    (Or.inr le_rfl) (truncVec21 len6 T3) (by simpa [hT3_len] using htr3_6.1) (fun i hi => htr3_6.2 i (hT3_len ▸ hi))
    (fun a ha r hr => hc3_21 a ha r (lt_of_lt_of_le hr (by omega))) T6 hT6_def
  have hT6_lt_pow : ∀ i < T6.length, T6.getD i 0 < (2 ^ 21) ^ len6 := fun i hi => by
    rw [hT6_raw i (hT6_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd6 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len6, lane 21 r (T6.getD i 0)) = ∑ r ∈ Finset.range len6, u6 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT6_len, ← sumDigits21_63_eq nCol63 len6 hnCol_le_700k hlen_col.2.2.2.2.2.1 T6 hT6_lt_pow,
      ← word_mod_80_sum len6 u6 hlen_cap.2.2.2.2.1 hu6_27, ← hs6_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd6
    exact hd6
  obtain ⟨hc6_u21, hT6_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T6 hT6_len hT6_raw u6 htc6_u hsd6
  have hc6_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 a (6 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc6_u21 i hi r hr
  have htr6_7 := truncVec21_sound len6 len7 hlen_ord.1 T6
    (fun i r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i) (6 * b.off + r))
    (fun i hi r hr => hc6_u21 i (hT6_len ▸ hi) r hr) (fun i hi => hT6_raw_w i (hT6_len ▸ hi))
  obtain ⟨hT7_len, hT7_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 6 1 len7 l1_7 len7 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.2 (by omega)
    (Or.inr le_rfl) (hlen1_cond len7) (truncVec21 len7 T6) (truncVec21 l1_7 T1) (by simpa [hT6_len] using htr6_7.1) htr1_7.1
    (fun i hi => htr6_7.2 i (hT6_len ▸ hi)) htr1_7.2
    (fun a ha r hr => hc6_21 a ha r (lt_of_lt_of_le hr hlen_ord.1))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T7 hT7_def
  have hT7_lt_pow : ∀ i < T7.length, T7.getD i 0 < (2 ^ 21) ^ len7 := fun i hi => by
    rw [hT7_raw i (hT7_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)
  have hsd7 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len7, lane 21 r (T7.getD i 0)) = ∑ r ∈ Finset.range len7, u7 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT7_len, ← sumDigits21_63_eq nCol63 len7 hnCol_le_700k hlen_col.2.2.2.2.2.2 T7 hT7_lt_pow,
      ← word_mod_80_sum len7 u7 hlen_cap.2.2.2.2.2 hu7_27, ← hs7_w]
    simp only [hmCol63_def, nat_mul_eq, nat_sub_eq, nat_mod_eq] at hd7
    exact hd7
  obtain ⟨hc7_u21, hT7_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T7 hT7_len hT7_raw u7 htc7_u hsd7
  have hT2_eq : ∀ i < phiQ, T2.getD i 0 = word (2 ^ 21) len2 (fun r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT2_raw_w i hi
  have hT3_eq : ∀ i < phiQ, T3.getD i 0 = word (2 ^ 21) len3 (fun r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT3_raw_w i hi
  have hT4_eq : ∀ i < phiQ, T4.getD i 0 = word (2 ^ 21) len4 (fun r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT4_raw_w i hi
  have hT5_eq : ∀ i < phiQ, T5.getD i 0 = word (2 ^ 21) len5 (fun r => count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT5_raw_w i hi
  have hT6_eq : ∀ i < phiQ, T6.getD i 0 = word (2 ^ 21) len6 (fun r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT6_raw_w i hi
  have hT7_eq : ∀ i < phiQ, T7.getD i 0 = word (2 ^ 21) len7 (fun r => count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT7_raw_w i hi
  have hT2_lt20 : ∀ i < phiQ, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r) < 2 ^ 20 := by
    have hl := lane_lt_of_word_mask_21 (by simpa only [nat_add_eq, nat_mul_eq, nat_sub_eq] using hm2) (fun i hi => hT2_eq i (Nat.lt_of_lt_of_eq hi hT2_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len)); simpa [Nat.mod_eq_of_lt him.1] using hc2_u21 i (Nat.lt_of_lt_of_eq hi hT2_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT2_len.symm) r hr
  have hT3_lt21 : ∀ i < phiQ, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r) < 2 ^ 21 := fun i hi r hr => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hc3_u21 i hi r hr
  have hT4_lt21 : ∀ i < phiQ, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r) < 2 ^ 21 := fun i hi r hr => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hc4_u21 i hi r hr
  have hT5_lt20 : ∀ i < phiQ, ∀ r < len5, count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r) < 2 ^ 20 := by
    have hl := lane_lt_of_word_mask_21 (by simpa only [nat_add_eq, nat_mul_eq, nat_sub_eq] using hm5) (fun i hi => hT5_eq i (Nat.lt_of_lt_of_eq hi hT5_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len)); simpa [Nat.mod_eq_of_lt him.1] using hc5_u21 i (Nat.lt_of_lt_of_eq hi hT5_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT5_len.symm) r hr
  have hT6_lt20 : ∀ i < phiQ, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r) < 2 ^ 20 := by
    have hl := lane_lt_of_word_mask_21 (by simpa only [nat_add_eq, nat_mul_eq, nat_sub_eq] using hm6) (fun i hi => hT6_eq i (Nat.lt_of_lt_of_eq hi hT6_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len)); simpa [Nat.mod_eq_of_lt him.1] using hc6_u21 i (Nat.lt_of_lt_of_eq hi hT6_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT6_len.symm) r hr
  have hT7_lt20 : ∀ i < phiQ, ∀ r < len7, count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r) < 2 ^ 20 := by
    have hl := lane_lt_of_word_mask_21 (by simpa only [nat_add_eq, nat_mul_eq, nat_sub_eq] using hm7) (fun i hi => hT7_eq i (Nat.lt_of_lt_of_eq hi hT7_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len)); simpa [Nat.mod_eq_of_lt him.1] using hc7_u21 i (Nat.lt_of_lt_of_eq hi hT7_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT7_len.symm) r hr
  let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
  rcases buildModRefZones_spec hst_def hst_ok with ⟨dCur, dLogs, rCur, hadv, hst_def'⟩
  have hadv_s := advanceRegNat_sound hM_pos hW hdMax9409 dLogList hdLen hdGet 36 0 (dLogList.drop 1)
    RegNat.empty rCur dCur dLogs (by omega) rfl (RegNat.empty_inv _ _)
    (by rw [RegNat.empty_toReg]; exact Reg.empty_correct b.M m.W) hadv
  rcases hadv_s with ⟨rfl, rfl, hinv_36, hcor_36⟩
  change loopS3B21 (mkModS3BCtx21 b.off nCol63 m len7s st) 1 T1 T2 T3 T4 T5 T6 T7 = true at hloop
  let s0 := firstZoneStride m.zones
  have hj_tile : ∀ j, m.jMin ≤ j → j ≤ m.jMax → b.b0 ≤ j / 256 ∧ j / 256 < b.b0 + b.nMax := fun j hj1 hj2 =>
    hj_tile_aux hj_b0 hj_nMax hj1 hj2
  exact between_of_s3_zones_sound hM_pos hM_lt hbM hu hm hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_le hbb_gt hbb_eq
    hwb_ge hwb_lt hmBlk_pos hmBlk_lt hmBlk_kB hnCol63 hlen_col.1 hwd hW hWeq hw1 hq1 hdiv hphiQ rfl rfl rfl rfl hdMax9409
    hden hep hE0 (by positivity) hD (hbM.trans ((Nat.le_succ b.bb).trans hwb_ge)) hjMin hjLt hchkZ
    hs0_jMin hwinLen_s0 hjMax_ub hj_tile hwin_lo hwin_hi hbd_16k hwin_tLo_le hwin_tHi_lt
    m.dims hv_dims m.h m.genVals hh_pos hchkU (mkModS3BCtx21 b.off nCol63 m len7s st)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 rfl rfl rfl rfl rfl (Nat.add_sub_of_le hsh7_le) (Nat.sub_add_cancel hlen7_ge)
    ((Nat.le_add_right pref2 winLen).trans hlen_col.2.1)
    ((Nat.le_add_right pref3 winLen).trans hlen_col.2.2.1)
    ((Nat.le_add_right pref4 winLen).trans hlen_col.2.2.2.1)
    ((Nat.le_add_right pref5 winLen).trans hlen_col.2.2.2.2.1)
    ((Nat.le_add_right pref6 winLen).trans hlen_col.2.2.2.2.2.1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hphi_ub
    ewinTiles dLogList hewin hdLen hdGet 36 rCur hinv_36 hcor_36 (Nat.le_of_succ_le hdMax37)
    (by decide : 2 ^ 19 ≤ 2 ^ 20) st hst_def' hst_ok (by dsimp only [mkModS3BCtx21]) (by dsimp only [mkModS3BCtx21])
    T1 T2 T3 T4 T5 T6 T7 hT1_len hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq
    hT1_lt20 hT2_lt20 hT3_lt21 hT4_lt21 hT5_lt20 hT6_lt20 hT7_lt20 hloop


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem verifyModFromBank72_21_body_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanks : List (List ℕ)} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanks)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hst_def : st = buildModRefZones b dLogWord ewinTiles m)
    (hok : verifyModFromBank72_21_body b chunkBanks m modGroups modSlots st = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  subst htile
  have hb' := hb
  unfold checkBucketMeta at hb'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
  rcases hb' with ⟨hmOk, hM_pos, _, _, _, hbd_16k, _, _, _, _,
    hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, _, _, _, _, _, _,
    _, _, _, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
    hspecs, hG_ub, hgrps_ok, hcm_ok, hcm_len, hspecs_span⟩
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hpg_hi hsk_cov
  have hu : Covers b.M 1 b.unit := by
    apply unit_covers_of_M b.M b.unit
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hmOk
    rcases hmOk with (((((h | h) | h) | h) | h) | h) | h
    · left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; right; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
  have hm := checkMicro_of_fast b.unit b.loWord b.hiWord hmicro
  have hp : ∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true :=
    checkTilesAt_ok (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hbd_16k)) (Nat.le_of_lt hbd_16k) htiles
  have hsp_c := checkSpecsAux_sound 0 b.specs ((b.specs.map fun t => t.2.2).sum) hspecs
  have hn72_ub : b.n72 ≤ 128 := by simpa using hn72_hi
  have hp72_sp := p72Of_spec b.n72 hn72_lo hn72_ub
  have hp72_pos := p72Of_pos b.n72 hn72_lo hn72_ub
  have hG_p72 : (b.specs.map fun t => t.2.2).sum ≤ 3 * p72Of b.n72 := hG_ub
  have hgs_ok := checkGroupsValid_sound (p72Of b.n72) b.groups hgrps_ok
  have hcm_sound := checkChunksContig_sound b.bPageLo b.dTile b.nPages b.chunkMeta hcm_ok
  have hqSpan : ∀ q bg gi, (q, bg, gi) ∈ b.specs → 1 < q ∧ b.maxSpan ≤ 253 * q := fun q bg gi hmem => by
    have h' := List.all_eq_true.mp hspecs_span (q, bg, gi) hmem
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_mul_eq] at h'
    exact h'
  have hpg_mono : ∀ j, 256 * b.bPageLo ≤ j → j < 256 * (b.bPageLo + b.nPages * 2 ^ b.dTile) →
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) j) ≤
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1)) := fun j hj1 hj2 => by
    have ht0 : b.b0 ≤ j / 256 ∧ j / 256 < b.b0 + b.nMax := by
      have : b.bPageLo ≤ j / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; exact hj1)
      have : j / 256 < b.bPageLo + b.nPages * 2 ^ b.dTile := Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; exact hj2)
      omega
    have ht1 : b.b0 ≤ (j + 1) / 256 ∧ (j + 1) / 256 < b.b0 + b.nMax := by
      have : b.bPageLo ≤ (j + 1) / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; omega)
      have hlt256 : (j + 1) / 256 < b.b0 + b.nMax :=
        Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; omega)
      exact ⟨by omega, hlt256⟩
    have hp0 := hp _ ht0.1 ht0.2
    have hp1 := hp _ ht1.1 ht1.2
    have hpos1 : 0 < fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1) := by
      have := fastEdge_ge_exp hM_pos hu hm (seedPow_covers hu) hp1
      have h0 : (0 : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) / b.M) := Real.exp_pos _
      exact_mod_cast h0.trans_le this
    have hle1 : j + 1 ≤ logBin b.M (fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1)) :=
      (fastEdge_le_index hM_pos hu hm (seedPow_covers hu) hp1 hpos1).mp le_rfl
    have hfe_le : fastEdge b.unit (atIndex (atIndex b.unit 256)) j ≤ fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1) :=
      (fastEdge_le_index hM_pos hu hm (seedPow_covers hu) hp0 hpos1).mpr (by omega)
    exact clampEdge_mono hfe_le
  have hcb_sp := ChunksEvalOk.spec hchunks
  have hcb_eval_spec : ∀ c < b.chunkMeta.length,
      let (bC, nPC) := b.chunkMeta.getD c (0, 0)
      let bk := chunkBanks.getD c []
      bk.length = b.groups.length ∧
      (∀ g ∈ b.groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + b.dTile),
        ((batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < b.groups.length, bk.getD idx 0 =
        word (2 ^ 72) (nPC * 2 ^ (8 + b.dTile)) (fun r =>
          slotRowVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (b.groups.getD idx []))) ∧
      (∀ r < nPC * 2 ^ (8 + b.dTile),
        clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r)) ≤ b.maxSpan) := fun c hc => by
    have hcm_c := hcm_sound.2 c hc
    have hce := hcb_sp.2 c hc
    rcases hb_p : b.chunkMeta.getD c (0, 0) with ⟨bC, nPC⟩
    rw [hb_p] at hcm_c hce
    dsimp only at hcm_c hce ⊢
    have hm288 : Nat.sub (Nat.shiftLeft 1 288) 1 = 2 ^ 288 - 1 := by simp [Nat.shiftLeft_eq]
    have hm48 : Nat.sub (Nat.shiftLeft 1 48) 1 = 2 ^ 48 - 1 := by simp [Nat.shiftLeft_eq]
    rw [hm288, hm48] at hce
    exact evalChunkPack72_eq hu hm _ b.specs b.maxSpan (p72Of b.n72) (p72Log b.n72) hp72_sp.2.2
      rfl hsp_c.1 hG_p72 hp72_pos hp72_sp.2.1 hspanCap hqSpan
      b.bPageLo (b.nPages * 2 ^ b.dTile) (by omega)
      (fun t ht1 ht2 => hp t (by omega) (by omega)) hpg_mono b.dTile bC nPC b.groups hgs_ok
      (chunkBanks.getD c []) hcm_c.1 hcm_c.2.1 hcm_c.2.2.1 hcm_c.2.2.2.2 hce
  unfold verifyModFromBank72_21_body at hok
  by_cases hmeta_st : (verifyMod21Meta b m modGroups modSlots && st.ok) = true
  · simp only [hmeta_st, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true] at hmeta_st
    rcases hmeta_st with ⟨hmeta, hst_ok⟩
    have hmeta' := hmeta
    unfold verifyMod21Meta at hmeta'
    dsimp only at hmeta'
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hmeta'
    rcases hmeta' with ⟨hh_pos, _, hv_d, hchkU, hmem_sp_b, hmod_slots_chk, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hmem := specInListB_sound m.q m.baseGrp m.gi b.specs hmem_sp_b
    have hq1 := (hqSpan m.q m.baseGrp m.gi hmem).1
    have hv_dims : ValidDims m.dims := validDimsB_sound m.dims hv_d
    have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
    let phiQ := 2 * m.dims.prod * m.h
    have hfe_rng : ∀ r < b.lenB, b.b0 ≤ (b.off + r) / 256 ∧ (b.off + r) / 256 < b.b0 + b.nMax ∧
        b.b0 ≤ (b.off + r + 1) / 256 ∧ (b.off + r + 1) / 256 < b.b0 + b.nMax := fun r hr => by
      have hq0 : b.off / 256 ≤ (b.off + r) / 256 := Nat.div_le_div_right (Nat.le_add_right _ _)
      have hq1' : (b.off + r + 1) / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq0' : b.off / 256 ≤ (b.off + r + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq1'' : (b.off + r) / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
      omega
    have hbij_units : ∀ i < phiQ, 1 ≤ unitElem m.q m.dims m.h m.genVals i ∧ unitElem m.q m.dims m.h m.genVals i < m.q := fun i hi => by
      have hi' := mem_unitsFinset_iff.mp (hbij.1 i hi)
      refine ⟨?_, hi'.1⟩
      by_contra h0
      have hz : unitElem m.q m.dims m.h m.genVals i = 0 := by omega
      have := hi'.2; rw [hz] at this; simp at this; omega
    obtain ⟨T1, hT1_def, hok⟩ := of_forceListN hok
    have hT1_sp := unpackModT1From72_21_eq hM_pos hu hm b.specs hsp_c.1 (p72Of b.n72) b.b0 b.nMax b.maxSpan
      b.bPageLo b.nPages b.dTile b.off b.skip0 b.lenB hG_p72 hqSpan hp hfe_rng (fun r _ => by omega) hoff_pg hsk_cov
      b.groups hgs_ok b.chunkMeta chunkBanks hcm_len hcb_sp.1 hcm_sound.1
      (fun c hc => ⟨(hcm_sound.2 c hc).1, (hcm_sound.2 c hc).2.2.2.1⟩)
      hcb_eval_spec m.q m.baseGrp m.gi hmem m.dims m.h m.genVals hbij_units modGroups modSlots hmod_slots_chk
    dsimp only at hT1_sp
    rw [← hT1_def] at hT1_sp
    exact verifyModCore21_sound hb hmicro rfl htiles hdlog hewin hPer hst_def hmeta hst_ok hT1_sp.1 hT1_sp.2 hok
  · simp only [hmeta_st, Bool.not_false, ↓reduceIte] at hok; exact False.elim (by cases hok)


theorem verifyModFromBank72_21_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanks : List (List ℕ)} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanks)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hok : verifyModFromBank72_21 b dLogWord ewinTiles chunkBanks m modGroups modSlots = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  unfold verifyModFromBank72_21 at hok
  rw [forceRefZonesAcc_eq] at hok
  exact verifyModFromBank72_21_body_sound hb hmicro htile htiles hdlog hewin hchunks hPer rfl hok


theorem verifyModFromBank72_21_withRef_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanks : List (List ℕ)} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanks)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hst_def : st = buildModRefZones b dLogWord ewinTiles m)
    (hok : verifyModFromBank72_21_withRef b chunkBanks m modGroups modSlots st = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  verifyModFromBank72_21_body_sound hb hmicro htile htiles hdlog hewin hchunks hPer hst_def hok


inductive ChunksEvalOk21Q (ps : List (ℕ × ℕ × ℕ)) (maxSpan p72 d72 loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) : List (ℕ × ℕ) → List (List (ℕ × ℕ × ℕ × ℕ)) → Prop
  | nil : ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups [] []
  | cons {bC nPC : ℕ} {bk : List (ℕ × ℕ × ℕ × ℕ)} {restM : List (ℕ × ℕ)} {restB : List (List (ℕ × ℕ × ℕ × ℕ))} :
      nPC = 1 →
      evalChunkPack21Q ps maxSpan p72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bC nPC groups = some bk →
      ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups restM restB →
      ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups ((bC, nPC) :: restM) (bk :: restB)


theorem ChunksEvalOk21Q.spec {ps : List (ℕ × ℕ × ℕ)} {maxSpan p72 d72 loWord : ℕ} {tileUnit : ℕ × ℕ} {dTile : ℕ}
    {groups : List (List (ℕ × ℕ))} :
    ∀ {cm : List (ℕ × ℕ)} {cb : List (List (ℕ × ℕ × ℕ × ℕ))},
      ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups cm cb →
      cb.length = cm.length ∧
      ∀ c < cm.length,
        let (bC, nPC) := cm.getD c (0, 0)
        nPC = 1 ∧
        evalChunkPack21Q ps maxSpan p72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          tileUnit dTile bC nPC groups = some (cb.getD c [])
  | [], [], .nil => ⟨rfl, fun _ h => by simp at h⟩
  | (_ :: restM), _ :: _, .cons hn1 hhd htl => by
    have ih := ChunksEvalOk21Q.spec htl
    refine ⟨by simp [ih.1], fun c hc => ?_⟩
    cases c with
    | zero => simpa [List.getD_cons_zero] using ⟨hn1, hhd⟩
    | succ k =>
      have hk : k < restM.length := by simp at hc; omega
      simpa [List.getD_cons_succ] using ih.2 k hk


def verifyModFromBank21Q_21_body (b : BucketCfg) (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (m : ModCfg21)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) (st : RefZonesAcc) : Bool :=
  if !(verifyMod21Meta b m modGroups modSlots && st.ok) then false else
  Bmor10797aEngine.forceListN (unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots) fun T1 =>
  verifyModCore21 b m st T1


def verifyModFromBank21Q_21 (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ) (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ)))
    (m : ModCfg21) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  forceRefZonesAcc (buildModRefZones b dLogWord ewinTiles m) fun st =>
    verifyModFromBank21Q_21_body b chunkBanksQ m modGroups modSlots st


def verifyModFromBank21Q_21_withRef (b : BucketCfg) (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (m : ModCfg21)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) (st : RefZonesAcc) : Bool :=
  verifyModFromBank21Q_21_body b chunkBanksQ m modGroups modSlots st


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem verifyModFromBank21Q_21_body_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hst_def : st = buildModRefZones b dLogWord ewinTiles m)
    (hok : verifyModFromBank21Q_21_body b chunkBanksQ m modGroups modSlots st = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  subst htile
  have hb' := hb
  unfold checkBucketMeta at hb'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
  rcases hb' with ⟨hmOk, hM_pos, _, _, _, hbd_16k, _, _, _, _,
    hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, _, _, _, _, _, _,
    _, _, _, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
    hspecs, hG_ub, hgrps_ok, hcm_ok, hcm_len, hspecs_span⟩
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hpg_hi hsk_cov
  have hu : Covers b.M 1 b.unit := by
    apply unit_covers_of_M b.M b.unit
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hmOk
    rcases hmOk with (((((h | h) | h) | h) | h) | h) | h
    · left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; right; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
  have hm := checkMicro_of_fast b.unit b.loWord b.hiWord hmicro
  have hp : ∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true :=
    checkTilesAt_ok (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hbd_16k)) (Nat.le_of_lt hbd_16k) htiles
  have hsp_c := checkSpecsAux_sound 0 b.specs ((b.specs.map fun t => t.2.2).sum) hspecs
  have hn72_ub : b.n72 ≤ 128 := by simpa using hn72_hi
  have hp72_sp := p72Of_spec b.n72 hn72_lo hn72_ub
  have hp72_pos := p72Of_pos b.n72 hn72_lo hn72_ub
  have hG_p72 : (b.specs.map fun t => t.2.2).sum ≤ 3 * p72Of b.n72 := hG_ub
  have hgs_ok := checkGroupsValid_sound (p72Of b.n72) b.groups hgrps_ok
  have hcm_sound := checkChunksContig_sound b.bPageLo b.dTile b.nPages b.chunkMeta hcm_ok
  have hqSpan : ∀ q bg gi, (q, bg, gi) ∈ b.specs → 1 < q ∧ b.maxSpan ≤ 253 * q := fun q bg gi hmem => by
    have h' := List.all_eq_true.mp hspecs_span (q, bg, gi) hmem
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_mul_eq] at h'
    exact h'
  have hpg_mono : ∀ j, 256 * b.bPageLo ≤ j → j < 256 * (b.bPageLo + b.nPages * 2 ^ b.dTile) →
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) j) ≤
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1)) := fun j hj1 hj2 => by
    have ht0 : b.b0 ≤ j / 256 ∧ j / 256 < b.b0 + b.nMax := by
      have : b.bPageLo ≤ j / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; exact hj1)
      have : j / 256 < b.bPageLo + b.nPages * 2 ^ b.dTile := Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; exact hj2)
      omega
    have ht1 : b.b0 ≤ (j + 1) / 256 ∧ (j + 1) / 256 < b.b0 + b.nMax := by
      have : b.bPageLo ≤ (j + 1) / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; omega)
      have hlt256 : (j + 1) / 256 < b.b0 + b.nMax :=
        Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; omega)
      exact ⟨by omega, hlt256⟩
    have hp0 := hp _ ht0.1 ht0.2
    have hp1 := hp _ ht1.1 ht1.2
    have hpos1 : 0 < fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1) := by
      have := fastEdge_ge_exp hM_pos hu hm (seedPow_covers hu) hp1
      have h0 : (0 : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) / b.M) := Real.exp_pos _
      exact_mod_cast h0.trans_le this
    have hle1 : j + 1 ≤ logBin b.M (fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1)) :=
      (fastEdge_le_index hM_pos hu hm (seedPow_covers hu) hp1 hpos1).mp le_rfl
    have hfe_le : fastEdge b.unit (atIndex (atIndex b.unit 256)) j ≤ fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1) :=
      (fastEdge_le_index hM_pos hu hm (seedPow_covers hu) hp0 hpos1).mpr (by omega)
    exact clampEdge_mono hfe_le
  have hcb_sp := ChunksEvalOk21Q.spec hchunks
  have hcb_eval_spec : ∀ c < b.chunkMeta.length,
      let (bC, nPC) := b.chunkMeta.getD c (0, 0)
      let bkQ := chunkBanksQ.getD c []
      bkQ.length = b.groups.length ∧
      (∀ g ∈ b.groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + b.dTile),
        ((batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < b.groups.length, ∀ q3 < 4, quadElem (bkQ.getD idx (0, 0, 0, 0)) q3 =
        word (2 ^ 21) (nPC * 2 ^ (8 + b.dTile)) (fun r =>
          (slotRowVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (b.groups.getD idx []) >>> (18 * q3)) % 2 ^ 18)) ∧
      (∀ r < nPC * 2 ^ (8 + b.dTile),
        clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r)) ≤ b.maxSpan) := fun c hc => by
    have hcm_c := hcm_sound.2 c hc
    have hce := hcb_sp.2 c hc
    rcases hb_p : b.chunkMeta.getD c (0, 0) with ⟨bC, nPC⟩
    rw [hb_p] at hcm_c hce
    dsimp only at hcm_c hce ⊢
    have hm288 : Nat.sub (Nat.shiftLeft 1 288) 1 = 2 ^ 288 - 1 := by simp [Nat.shiftLeft_eq]
    have hm48 : Nat.sub (Nat.shiftLeft 1 48) 1 = 2 ^ 48 - 1 := by simp [Nat.shiftLeft_eq]
    rw [hm288, hm48] at hce
    exact evalChunkPack21Q_eq hu hm _ b.specs b.maxSpan (p72Of b.n72) (p72Log b.n72) hp72_sp.2.2
      rfl hsp_c.1 hG_p72 hp72_pos hp72_sp.2.1 hspanCap hqSpan
      b.bPageLo (b.nPages * 2 ^ b.dTile) (by omega)
      (fun t ht1 ht2 => hp t (by omega) (by omega)) hpg_mono b.dTile bC nPC b.groups hgs_ok
      (chunkBanksQ.getD c []) hcm_c.1 hcm_c.2.1 hce.1 hcm_c.2.2.1 hcm_c.2.2.2.2 hce.2
  unfold verifyModFromBank21Q_21_body at hok
  by_cases hmeta_st : (verifyMod21Meta b m modGroups modSlots && st.ok) = true
  · simp only [hmeta_st, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true] at hmeta_st
    rcases hmeta_st with ⟨hmeta, hst_ok⟩
    have hmeta' := hmeta
    unfold verifyMod21Meta at hmeta'
    dsimp only at hmeta'
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hmeta'
    rcases hmeta' with ⟨hh_pos, _, hv_d, hchkU, hmem_sp_b, hmod_slots_chk, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hmem := specInListB_sound m.q m.baseGrp m.gi b.specs hmem_sp_b
    have hq1 := (hqSpan m.q m.baseGrp m.gi hmem).1
    have hv_dims : ValidDims m.dims := validDimsB_sound m.dims hv_d
    have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
    let phiQ := 2 * m.dims.prod * m.h
    have hfe_rng : ∀ r < b.lenB, b.b0 ≤ (b.off + r) / 256 ∧ (b.off + r) / 256 < b.b0 + b.nMax ∧
        b.b0 ≤ (b.off + r + 1) / 256 ∧ (b.off + r + 1) / 256 < b.b0 + b.nMax := fun r hr => by
      have hq0 : b.off / 256 ≤ (b.off + r) / 256 := Nat.div_le_div_right (Nat.le_add_right _ _)
      have hq1' : (b.off + r + 1) / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq0' : b.off / 256 ≤ (b.off + r + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq1'' : (b.off + r) / 256 ≤ (b.bb + 1) / 256 := Nat.div_le_div_right (by omega)
      omega
    have hbij_units : ∀ i < phiQ, 1 ≤ unitElem m.q m.dims m.h m.genVals i ∧ unitElem m.q m.dims m.h m.genVals i < m.q := fun i hi => by
      have hi' := mem_unitsFinset_iff.mp (hbij.1 i hi)
      refine ⟨?_, hi'.1⟩
      by_contra h0
      have hz : unitElem m.q m.dims m.h m.genVals i = 0 := by omega
      have := hi'.2; rw [hz] at this; simp at this; omega
    obtain ⟨T1, hT1_def, hok⟩ := of_forceListN hok
    have hT1_sp := unpackModT1From21Q_eq hM_pos hu hm b.specs hsp_c.1 (p72Of b.n72) b.b0 b.nMax b.maxSpan
      b.bPageLo b.nPages b.dTile b.off b.skip0 b.lenB hG_p72 hqSpan hp hfe_rng (fun r _ => by omega) hoff_pg hsk_cov
      b.groups hgs_ok b.chunkMeta chunkBanksQ hcm_len hcb_sp.1 hcm_sound.1
      (fun c hc => ⟨(hcm_sound.2 c hc).1, (hcm_sound.2 c hc).2.2.2.1⟩)
      hcb_eval_spec m.q m.baseGrp m.gi hmem m.dims m.h m.genVals hbij_units modGroups modSlots hmod_slots_chk
    dsimp only at hT1_sp
    rw [← hT1_def] at hT1_sp
    exact verifyModCore21_sound hb hmicro rfl htiles hdlog hewin hPer hst_def hmeta hst_ok hT1_sp.1 hT1_sp.2 hok
  · simp only [hmeta_st, Bool.not_false, ↓reduceIte] at hok; exact False.elim (by cases hok)


theorem verifyModFromBank21Q_21_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hok : verifyModFromBank21Q_21 b dLogWord ewinTiles chunkBanksQ m modGroups modSlots = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  unfold verifyModFromBank21Q_21 at hok
  rw [forceRefZonesAcc_eq] at hok
  exact verifyModFromBank21Q_21_body_sound hb hmicro htile htiles hdlog hewin hchunks hPer rfl hok


theorem verifyModFromBank21Q_21_withRef_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hst_def : st = buildModRefZones b dLogWord ewinTiles m)
    (hok : verifyModFromBank21Q_21_withRef b chunkBanksQ m modGroups modSlots st = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  verifyModFromBank21Q_21_body_sound hb hmicro htile htiles hdlog hewin hchunks hPer hst_def hok

end Bmor10797aEngine
end
