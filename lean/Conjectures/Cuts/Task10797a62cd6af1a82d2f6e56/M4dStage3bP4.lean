import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bP3

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


private lemma hes_get_bd_aux {nSteps stride3 jMin jMax winTileLo winDrop nTilesWin i : ℕ}
    (hjLt : jMin < jMax) (hmS : 3 * stride3 ≤ jMin)
    (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (hm1 : 256 * winTileLo + winDrop ≤ jMin - 3 * stride3)
    (hm2 : jMax + 3 * stride3 + 1 - (256 * winTileLo + winDrop) ≤ 256 * nTilesWin - winDrop)
    (hi : i < nSteps + 3) :
    jMin - 3 * stride3 - (256 * winTileLo + winDrop) + i * (3 * stride3) <
      256 * nTilesWin - winDrop := by
  have hi2 : i ≤ nSteps + 2 := by omega
  have hmul : i * (3 * stride3) ≤ (nSteps + 2) * (3 * stride3) := Nat.mul_le_mul_right _ hi2
  have hmul2 : (nSteps + 2) * (3 * stride3) = nSteps * (3 * stride3) + 2 * (3 * stride3) := by ring
  omega


private lemma hes_get_idx_aux {stride3 jMin winTileLo winDrop i : ℕ}
    (hm1 : 256 * winTileLo + winDrop ≤ jMin - 3 * stride3) :
    256 * winTileLo + winDrop + (jMin - 3 * stride3 - (256 * winTileLo + winDrop) + i * (3 * stride3)) =
      jMin - 3 * stride3 + i * (3 * stride3) := by omega


lemma hj_tile_aux {b0 nMax jMin jMax stride3 j : ℕ}
    (hb0 : b0 ≤ (jMin - 3 * stride3) / 256)
    (hnM : (jMax + 3 * stride3) / 256 < b0 + nMax)
    (hj1 : jMin ≤ j) (hj2 : j ≤ jMax) :
    b0 ≤ j / 256 ∧ j / 256 < b0 + nMax := by
  have h1 : (jMin - 3 * stride3) / 256 ≤ j / 256 := Nat.div_le_div_right (by omega)
  have h2 : j / 256 ≤ (jMax + 3 * stride3) / 256 := Nat.div_le_div_right (by omega)
  omega


private lemma hnSteps_fuel_aux {nSteps stride3 jMin jMax winBase mBlk : ℕ}
    (hmS : 0 < stride3) (hjMin : jMin = winBase + 8)
    (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk) (hwinLen : 3 * mBlk < 2 ^ 19) :
    nSteps + 1 ≤ 2 ^ 20 := by
  have hm3 : nSteps * (3 * stride3) < 2 ^ 19 := by omega
  have hle : nSteps ≤ nSteps * (3 * stride3) := Nat.le_mul_of_pos_right nSteps (by omega)
  omega


set_option maxRecDepth 65536 in
private lemma mkModS3BCtx_refLo2 (off nCol81 : ℕ) (m : ModCfg) (len7s : ℕ) (st : RefTreeStateStride) :
    (mkModS3BCtx off nCol81 m len7s st).refLo2Sh = Nat.shiftLeft (shl162 st.loW) 81 := by
  unfold mkModS3BCtx; dsimp only


set_option maxRecDepth 65536 in
private lemma mkModS3BCtx_refHi2 (off nCol81 : ℕ) (m : ModCfg) (len7s : ℕ) (st : RefTreeStateStride) :
    (mkModS3BCtx off nCol81 m len7s st).refHi2Sh =
      Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
        (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 m.mBlk) (Nat.shiftLeft 1 73)) (shl162 st.hiDiffW)) 81) := by
  unfold mkModS3BCtx; dsimp only


set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
theorem verifyModFromBatch_sound {cfg : BatchCfg} {edgesWin dLogList tb : List ℕ} {m : ModCfg}
    (hM : 0 < cfg.M) (hM_lt : cfg.M < 100000) (hbM : cfg.M ≤ cfg.bb)
    (hu : Covers cfg.M 1 cfg.unit) (hm : checkMicro cfg.unit cfg.loWord cfg.hiWord = true)
    (hp : ∀ t, cfg.b0 ≤ t → t < cfg.b0 + cfg.nMax → tilePasses cfg.loWord cfg.hiWord (atIndex (atIndex cfg.unit 256)) t = true)
    (hdMax37 : 37 ≤ cfg.dMaxBatch) (hdMax_b : cfg.dMaxBatch < 9409)
    (hdLen : dLogList.length = cfg.dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ cfg.dMaxBatch → dLogList.getD d 0 = logBin cfg.M d)
    (hed_len : edgesWin.length = 256 * cfg.nTilesWin - cfg.winDrop)
    (hed_get : ∀ i < 256 * cfg.nTilesWin - cfg.winDrop,
      edgesWin.getD i 0 = fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (256 * cfg.winTileLo + cfg.winDrop + i))
    (hoff_pos : 1 ≤ cfg.off) (hoff_rng : cfg.b0 ≤ cfg.off / 256 ∧ cfg.off / 256 < cfg.b0 + cfg.nMax)
    (hbb_rng : cfg.b0 ≤ cfg.bb / 256 ∧ cfg.bb / 256 < cfg.b0 + cfg.nMax ∧
               cfg.b0 ≤ (cfg.bb + 1) / 256 ∧ (cfg.bb + 1) / 256 < cfg.b0 + cfg.nMax)
    (hoff_37 : fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) cfg.off ≤ 37)
    (hbb_le : fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) cfg.bb ≤ B0)
    (hbb_gt : B0 < fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (cfg.bb + 1))
    (hbb_eq : cfg.off + cfg.lenB = cfg.bb + 1)
    (hlenB_cap : cfg.lenB ≤ 2097152)
    (hlenB_col : cfg.lenB ≤ 3 * cfg.nCol81) (hnCol : cfg.nCol81 ≤ 520000)
    (n72Out : ℕ) (specs : List (ℕ × ℕ × ℕ)) (hc_sp : specsContig 0 specs)
    (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72Out)
    (htb_len : tb.length = 3 * n72Out)
    (htb_get : ∀ g < 3 * n72Out, tb.getD g 0 = word (2 ^ 27) cfg.lenB (fun r => batchCellGroupVal specs (atIndex (atIndex cfg.unit 256)) cfg.unit (cfg.off + r) g))
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ cfg.maxSpan ≤ 253 * q)
    (hsp_edge : ∀ r < cfg.lenB, clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (cfg.off + r + 1)) -
      clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (cfg.off + r)) ≤ cfg.maxSpan)
    (hmem : (m.q, m.baseGrp, m.gi) ∈ specs)
    (hed_m1 : 256 * cfg.winTileLo + cfg.winDrop ≤ m.jMin - 3 * m.stride3)
    (hed_m2 : m.jMax + 3 * m.stride3 + 1 - (256 * cfg.winTileLo + cfg.winDrop) ≤ 256 * cfg.nTilesWin - cfg.winDrop)
    (hBase : BaseBounds m.base m.phiBase m.dLo m.dHi)
    (hok : verifyModFromBatch cfg edgesWin dLogList tb m = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  unfold verifyModFromBatch at hok
  simp only [Bmor10797aConv.forceN_eq, Bmor10797aConv.forceListN_eq, forceRefTreeStride_eq, forceS3BCtx_eq] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, nat_mod_eq, and_assoc] at hok
  rcases hok with ⟨hh_pos, hphi_ub, hv_d, hchkU, hwb_ge, hwb_lt, hmBlk_pos, hwinLen, hmBlk_kB, hkBits,
    hwb2, hwb3, hwb4, hwb5, hwb6, hwb7, hsh7_le, hlen7_ge, hp2_col, hlen2_cap, hlen2_le, hlen7_cap,
    hmS_pos, hmS_jMin, hjMin, hjLt, hjMod, hjMax_ub, hdMax_le, hj_b0, hj_nMax, hs2_m, hs3_m, hs4_m, hs5_m, hs6_m, hs7_m,
    hm1, hm2, hm3, hm4, hm5, hm6, hm7, htail⟩
  have hmBlk_lt : m.mBlk < 2 ^ 18 := by omega
  cases hadv : advanceRegNat m.W (420 * F * phiWheel * B0) (cfg.bb - cfg.M) 36 0 (dLogList.drop 1) RegNat.empty with
  | none => rw [hadv] at htail; contradiction
  | some p =>
    rcases p with ⟨dCur, dLogs, rCur⟩
    simp only [hadv, Bool.and_eq_true] at htail
    rcases htail with ⟨hst_ok, ⟨hloop, hep_ok⟩, hden_ok⟩
    have hv_dims : ValidDims m.dims := validDimsB_sound m.dims hv_d
    have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
    obtain ⟨E, hW, hWeq, hdiv, hden, hE0, hD⟩ := checkDensityCfg_sound hBase hden_ok
    obtain ⟨hq1, hwd, hW1, hep⟩ := checkEndpointCfg_sound hep_ok
    have hw1 : 1 < m.W := by
      have hwl : 1 < wheel := by decide
      exact lt_of_lt_of_le hwl (Nat.le_of_dvd hW1 hW)
    have hlenB_pos : 0 < cfg.lenB := by
      have : cfg.off < cfg.bb + 1 := by
        have h37 := (fastEdge_le_index hM hu hm (seedPow_covers hu)
          (by simpa [tileSize] using hp _ hoff_rng.1 hoff_rng.2) (by decide : 0 < 37)).mp hoff_37
        have hbb := fastEdge_le_index hM hu hm (seedPow_covers hu)
          (by simpa [tileSize] using hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) (by decide : 0 < 37)
        by_contra hnot
        have : cfg.bb + 1 ≤ cfg.off := by omega
        have := hbb.mpr (this.trans h37)
        omega
      omega
    have hfe_rng : ∀ r < cfg.lenB, cfg.b0 ≤ (cfg.off + r) / 256 ∧ (cfg.off + r) / 256 < cfg.b0 + cfg.nMax ∧
        cfg.b0 ≤ (cfg.off + r + 1) / 256 ∧ (cfg.off + r + 1) / 256 < cfg.b0 + cfg.nMax := fun r hr => by
      have hq0 : cfg.off / 256 ≤ (cfg.off + r) / 256 := Nat.div_le_div_right (Nat.le_add_right _ _)
      have hq1' : (cfg.off + r + 1) / 256 ≤ (cfg.bb + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq0' : cfg.off / 256 ≤ (cfg.off + r + 1) / 256 := Nat.div_le_div_right (by omega)
      have hq1'' : (cfg.off + r) / 256 ≤ (cfg.bb + 1) / 256 := Nat.div_le_div_right (by omega)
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
    let mLenB := fastOnes 27 cfg.lenB * 255
    let T1 := (List.range phiQ).map fun i => extractRes tb m.baseGrp mLenB (unitElem m.q m.dims m.h m.genVals i)
    have hT1_len : T1.length = phiQ := by simp [T1]
    have hT1_ext : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 27) cfg.lenB (fun r => count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i) (cfg.off + r)) ∧
        ∀ r < cfg.lenB, count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i) (cfg.off + r) < 256 := fun i hi => by
      have him := hbij.1 i hi
      have hi' := mem_unitsFinset_iff.mp him
      have ha1 : 1 ≤ unitElem m.q m.dims m.h m.genVals i := by
        by_contra h0
        have hz : unitElem m.q m.dims m.h m.genVals i = 0 := by omega
        have := hi'.2; rw [hz] at this; simp at this; omega
      have hex := extractRes_eq hM hu hm specs hc_sp n72Out cfg.off cfg.lenB cfg.b0 cfg.nMax cfg.maxSpan hG
        hfe_rng hp tb htb_len htb_get hqSpan hsp_edge (fun r hr => by omega) m.q m.baseGrp m.gi hmem
        (unitElem m.q m.dims m.h m.genVals i) ha1 hi'.1
      rw [getD_map_range _ 0 phiQ i hi]
      exact hex
    have hT1_eq : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 27) cfg.lenB (fun r => count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi)
      simpa [Nat.mod_eq_of_lt him.1] using (hT1_ext i hi).1
    have hT1_lt27 : ∀ i < phiQ, ∀ r < cfg.lenB, count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i) (cfg.off + r) < 2 ^ 27 :=
      fun i hi r hr => ((hT1_ext i hi).2 r hr).trans (by decide)
    have hc1_27 : ∀ a ∈ unitsFinset m.q, ∀ r < cfg.lenB, count m.q wheel B0 (logBin cfg.M) 1 a (cfg.off + r) < 2 ^ 27 := fun a ha r hr => by
      obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hT1_lt27 i hi r hr
    have hs1_eq : sumT1Vec T1 = word (2 ^ 27) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) :=
      sumT1Vec_eq_27 m.q cfg.off cfg.lenB cfg.M m.dims hv_dims m.h m.genVals hchkU hh_pos hq1 T1 hT1_len hT1_eq
    have htc1_27 : ∀ r < cfg.lenB, totalCount m.q cfg.M 1 (cfg.off + r) < 2 ^ 27 := fun r hr => by
      unfold totalCount
      have hcard : (unitsFinset m.q).card ≤ phiQ := by
        have hsub : unitsFinset m.q ⊆ (Finset.range phiQ).image (unitElem m.q m.dims m.h m.genVals) := fun a ha => by
          obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
      have hle : ∀ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin cfg.M) 1 c (cfg.off + r) ≤ 256 := fun c hc => by
        obtain ⟨i, hi, rfl⟩ := hbij.2.2 c hc
        exact ((hT1_ext i hi).2 r hr).le
      calc ∑ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin cfg.M) 1 c (cfg.off + r)
          ≤ ∑ _c ∈ unitsFinset m.q, 256 := Finset.sum_le_sum hle
        _ = (unitsFinset m.q).card * 256 := by simp
        _ ≤ 256 * 256 := Nat.mul_le_mul_right _ (hcard.trans hphi_ub)
        _ < 2 ^ 27 := by decide
    let pref2 := m.winBase - 2 * cfg.off
    let pref3 := m.winBase - 3 * cfg.off
    let pref4 := m.winBase - 4 * cfg.off
    let pref5 := m.winBase - 5 * cfg.off
    let pref6 := m.winBase - 6 * cfg.off
    let sh7 := 7 * cfg.off - m.winBase
    let winLen := 3 * m.mBlk
    let len2 := pref2 + winLen
    let len3 := pref3 + winLen
    let len4 := pref4 + winLen
    let len5 := pref5 + winLen
    let len6 := pref6 + winLen
    let len7 := winLen - sh7
    let len7s := len7 - 7
    have hlen_ord : len7 ≤ len6 ∧ len6 ≤ len5 ∧ len5 ≤ len4 ∧ len4 ≤ len3 ∧ len3 ≤ len2 := by
      dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
    have hlen_pos : 0 < len2 ∧ 0 < len3 ∧ 0 < len4 ∧ 0 < len5 ∧ 0 < len6 ∧ 0 < len7 := by
      dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
    have hlen_cap : len2 ≤ 2097152 ∧ len3 ≤ 2097152 ∧ len4 ≤ 2097152 ∧ len5 ≤ 2097152 ∧ len6 ≤ 2097152 ∧ len7 ≤ 2097152 := by omega
    have hlenB_cap' : cfg.lenB ≤ 2 ^ 21 := hlenB_cap
    have hbb_rng' : cfg.b0 ≤ (cfg.bb + 1) / 256 ∧ (cfg.bb + 1) / 256 < cfg.b0 + cfg.nMax := ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩
    let s1w := Bmor10797aConv.widenWord 27 80 (Nat.log2 cfg.lenB + 1) (sumT1Vec T1)
    have hs1w_eq : s1w = word (2 ^ 80) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) := by
      dsimp [s1w]; rw [hs1_eq]
      let dW := Nat.log2 cfg.lenB + 1
      have hlen_lt : cfg.lenB ≤ 2 ^ dW := ((Nat.log2_lt hlenB_pos.ne').mp (Nat.lt_succ_self _)).le
      let g := fun r => if r < cfg.lenB then totalCount m.q cfg.M 1 (cfg.off + r) else 0
      have hext : word (2 ^ 27) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) =
          word (2 ^ 27) (2 ^ dW) g := by
        have h0 : word (2 ^ 27) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) = word (2 ^ 27) cfg.lenB g :=
          word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm
        rw [h0]
        exact word_zero_tail (2 ^ 27) cfg.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
      have hext_out : word (2 ^ 80) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) =
          word (2 ^ 80) (2 ^ dW) g := by
        have h0 : word (2 ^ 80) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r)) = word (2 ^ 80) cfg.lenB g :=
          word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm
        rw [h0]
        exact word_zero_tail (2 ^ 80) cfg.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
      have hg : ∀ r < 2 ^ dW, g r < 2 ^ 27 := fun r _ => by
        dsimp [g]; split_ifs with h; exact htc1_27 r h; positivity
      have hmid : Bmor10797aConv.widenWord 27 80 dW (word (2 ^ 27) cfg.lenB (fun r => totalCount m.q cfg.M 1 (cfg.off + r))) =
          word (2 ^ 80) (2 ^ dW) g := by
        rw [hext]
        exact Bmor10797aConv.widenWord_eq 27 80 dW (word (2 ^ 27) (2 ^ dW) g) g (by decide) hg rfl
      exact hmid.trans hext_out.symm
    let s2w := sMulStep80 s1w s1w (Nat.min cfg.lenB len2) (Nat.min cfg.lenB len2) len2
    let s3w := sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min cfg.lenB len3) len3
    let s4w := sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4
    let s5w := sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min cfg.lenB len5) len5
    let s6w := sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min cfg.lenB len6) len6
    let s7w := sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min cfg.lenB len7) len7
    obtain ⟨u2, hs2_w, htc2_u, hu2_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlenB_pos hlenB_pos hlen_pos.1 hlen_cap.1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hs1w_eq hs1w_eq htc1_27 htc1_27 (fun _ _ => by rw [one_mul]) (fun _ _ => by rw [one_mul]) hs2_m
    obtain ⟨u3, hs3_w, htc3_u, hu3_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.1 hlenB_pos hlen_pos.2.1 hlen_cap.2.1 (Or.inr hlen_ord.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) hs2_w hs1w_eq hu2_27 htc1_27 htc2_u (fun _ _ => by rw [one_mul]) hs3_m
    obtain ⟨u4, hs4_w, htc4_u, hu4_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.1 hlen_pos.1 hlen_pos.2.2.1 hlen_cap.2.2.1 (Or.inr (by omega)) (Or.inr (by omega)) hs2_w hs2_w hu2_27 hu2_27 htc2_u htc2_u hs4_m
    obtain ⟨u5, hs5_w, htc5_u, hu5_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.1 hlenB_pos hlen_pos.2.2.2.1 hlen_cap.2.2.2.1 (Or.inr hlen_ord.2.2.1) (Or.inl ⟨rfl, rfl⟩) hs4_w hs1w_eq hu4_27 htc1_27 htc4_u (fun _ _ => by rw [one_mul]) hs5_m
    obtain ⟨u6, hs6_w, htc6_u, hu6_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.1 hlen_cap.2.2.2.2.1 (Or.inr hlen_ord.2.1) (Or.inl ⟨rfl, rfl⟩) hs5_w hs1w_eq hu5_27 htc1_27 htc5_u (fun _ _ => by rw [one_mul]) hs6_m
    obtain ⟨u7, hs7_w, htc7_u, hu7_27⟩ := sMul_bound_step hM hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.2 hlen_cap.2.2.2.2.2 (Or.inr hlen_ord.1) (Or.inl ⟨rfl, rfl⟩) hs6_w hs1w_eq hu6_27 htc1_27 htc6_u (fun _ _ => by rw [one_mul]) hs7_m
    have hc2_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len2, count m.q wheel B0 (logBin cfg.M) 2 a (2 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc2_u r hr) (hu2_27 r hr))
    have hc3_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len3, count m.q wheel B0 (logBin cfg.M) 3 a (3 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc3_u r hr) (hu3_27 r hr))
    have hc4_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len4, count m.q wheel B0 (logBin cfg.M) 4 a (4 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc4_u r hr) (hu4_27 r hr))
    have hc5_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len5, count m.q wheel B0 (logBin cfg.M) 5 a (5 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc5_u r hr) (hu5_27 r hr))
    have hc6_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len6, count m.q wheel B0 (logBin cfg.M) 6 a (6 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc6_u r hr) (hu6_27 r hr))
    have hc7_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len7, count m.q wheel B0 (logBin cfg.M) 7 a (7 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc7_u r hr) (hu7_27 r hr))
    have hc1_27' : ∀ a ∈ unitsFinset m.q, ∀ r < cfg.lenB, count m.q wheel B0 (logBin cfg.M) 1 a (1 * cfg.off + r) < 2 ^ 27 :=
      fun a ha r hr => by simpa only [one_mul] using hc1_27 a ha r hr
    have hT1_eq' : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 27) cfg.lenB (fun r => count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * cfg.off + r)) :=
      fun i hi => by simpa only [one_mul] using (hT1_ext i hi).1
    let T2 := runSq27 m.dims m.h (27 * (cfg.lenB + cfg.lenB) + 16) len2 T1
    let T3 := runCyc27 m.dims m.h (27 * (len2 + cfg.lenB) + 16) len3 T2 T1
    let T4 := runSq27 m.dims m.h (27 * (len2 + len2) + 16) len4 T2
    let T5 := runCyc27 m.dims m.h (27 * (len4 + cfg.lenB) + 16) len5 T4 T1
    let T6 := runCyc27 m.dims m.h (27 * (len5 + cfg.lenB) + 16) len6 T5 T1
    let T7 := runCyc27 m.dims m.h (27 * (len6 + cfg.lenB) + 16) len7 T6 T1
    obtain ⟨hT2_len, hT2_raw⟩ := runSq27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 1 cfg.lenB len2 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.1 hlen2_le (Or.inl ⟨rfl, rfl⟩) T1 hT1_len hT1_eq' hc1_27' hc2_27 T2 rfl
    obtain ⟨hT3_len, hT3_raw⟩ := runCyc27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 2 1 len2 cfg.lenB len3 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.1 (by omega) (Or.inr hlen_ord.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) T2 T1 hT2_len hT1_len hT2_raw hT1_eq' hc2_27 hc1_27' hc3_27 T3 rfl
    obtain ⟨hT4_len, hT4_raw⟩ := runSq27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 2 len2 len4 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.1 (by omega) (Or.inr (by omega)) T2 hT2_len hT2_raw hc2_27 hc4_27 T4 rfl
    obtain ⟨hT5_len, hT5_raw⟩ := runCyc27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 4 1 len4 cfg.lenB len5 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.1 (by omega) (Or.inr hlen_ord.2.2.1) (Or.inl ⟨rfl, rfl⟩) T4 T1 hT4_len hT1_len hT4_raw hT1_eq' hc4_27 hc1_27' hc5_27 T5 rfl
    obtain ⟨hT6_len, hT6_raw⟩ := runCyc27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 5 1 len5 cfg.lenB len6 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.1 (by omega) (Or.inr hlen_ord.2.1) (Or.inl ⟨rfl, rfl⟩) T5 T1 hT5_len hT1_len hT5_raw hT1_eq' hc5_27 hc1_27' hc6_27 T6 rfl
    obtain ⟨hT7_len, hT7_raw⟩ := runCyc27_sound hM hu hm cfg.b0 cfg.nMax cfg.off cfg.bb cfg.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 6 1 len6 cfg.lenB len7 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.2 (by omega) (Or.inr hlen_ord.1) (Or.inl ⟨rfl, rfl⟩) T6 T1 hT6_len hT1_len hT6_raw hT1_eq' hc6_27 hc1_27' hc7_27 T7 rfl
    have hT2_eq : ∀ i < phiQ, T2.getD i 0 = word (2 ^ 27) len2 (fun r => count m.q wheel B0 (logBin cfg.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT2_raw i hi
    have hT3_eq : ∀ i < phiQ, T3.getD i 0 = word (2 ^ 27) len3 (fun r => count m.q wheel B0 (logBin cfg.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT3_raw i hi
    have hT4_eq : ∀ i < phiQ, T4.getD i 0 = word (2 ^ 27) len4 (fun r => count m.q wheel B0 (logBin cfg.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT4_raw i hi
    have hT5_eq : ∀ i < phiQ, T5.getD i 0 = word (2 ^ 27) len5 (fun r => count m.q wheel B0 (logBin cfg.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT5_raw i hi
    have hT6_eq : ∀ i < phiQ, T6.getD i 0 = word (2 ^ 27) len6 (fun r => count m.q wheel B0 (logBin cfg.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT6_raw i hi
    have hT7_eq : ∀ i < phiQ, T7.getD i 0 = word (2 ^ 27) len7 (fun r => count m.q wheel B0 (logBin cfg.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * cfg.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT7_raw i hi
    have hT1_lt20 : ∀ i < phiQ, ∀ r < cfg.lenB, count m.q wheel B0 (logBin cfg.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm1 (fun i hi => hT1_eq i (Nat.lt_of_lt_of_eq hi hT1_len)) (fun i hi r hr => by
        have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT1_len)); simpa [Nat.mod_eq_of_lt him.1] using hT1_lt27 i (Nat.lt_of_lt_of_eq hi hT1_len) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT1_len.symm) r hr
    have hT2_lt20 : ∀ i < phiQ, ∀ r < len2, count m.q wheel B0 (logBin cfg.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm2 (fun i hi => hT2_eq i (Nat.lt_of_lt_of_eq hi hT2_len)) (fun i hi r hr => by
        exact hc2_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT2_len.symm) r hr
    have hT3_lt20 : ∀ i < phiQ, ∀ r < len3, count m.q wheel B0 (logBin cfg.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * cfg.off + r) < 2 ^ 21 := by
      have hl := lane_lt21_of_word_mask hm3 (fun i hi => hT3_eq i (Nat.lt_of_lt_of_eq hi hT3_len)) (fun i hi r hr => by
        exact hc3_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT3_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT3_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT3_len.symm) r hr
    have hT4_lt20 : ∀ i < phiQ, ∀ r < len4, count m.q wheel B0 (logBin cfg.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm4 (fun i hi => hT4_eq i (Nat.lt_of_lt_of_eq hi hT4_len)) (fun i hi r hr => by
        exact hc4_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT4_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT4_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT4_len.symm) r hr
    have hT5_lt20 : ∀ i < phiQ, ∀ r < len5, count m.q wheel B0 (logBin cfg.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm5 (fun i hi => hT5_eq i (Nat.lt_of_lt_of_eq hi hT5_len)) (fun i hi r hr => by
        exact hc5_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT5_len.symm) r hr
    have hT6_lt20 : ∀ i < phiQ, ∀ r < len6, count m.q wheel B0 (logBin cfg.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm6 (fun i hi => hT6_eq i (Nat.lt_of_lt_of_eq hi hT6_len)) (fun i hi r hr => by
        exact hc6_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT6_len.symm) r hr
    have hT7_lt20 : ∀ i < phiQ, ∀ r < len7, count m.q wheel B0 (logBin cfg.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * cfg.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm7 (fun i hi => hT7_eq i (Nat.lt_of_lt_of_eq hi hT7_len)) (fun i hi r hr => by
        exact hc7_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT7_len.symm) r hr
    have hadv_s := advanceRegNat_sound hM hW hdMax_b dLogList hdLen hdGet 36 0 (dLogList.drop 1)
      RegNat.empty rCur dCur dLogs (by omega) rfl (RegNat.empty_inv _ _)
      (by rw [RegNat.empty_toReg]; exact Reg.empty_correct cfg.M m.W) hadv
    rcases hadv_s with ⟨rfl, rfl, hinv_36, hcor_36⟩
    let stepS := 3 * m.stride3
    let nSteps := (m.jMax - m.jMin) / stepS
    have hstepS_pos : 0 < stepS := by dsimp [stepS]; omega
    have hjMax : m.jMax = m.jMin + nSteps * stepS := by
      have hdm := Nat.div_add_mod (m.jMax - m.jMin) stepS
      rw [show stepS = 3 * m.stride3 from rfl, hjMod, add_zero, mul_comm] at hdm
      change nSteps * stepS = m.jMax - m.jMin at hdm
      omega
    have hes_bd : m.jMin - stepS - (256 * cfg.winTileLo + cfg.winDrop) + (nSteps + 3 - 1) * stepS < edgesWin.length := by
      rw [hed_len]
      exact hes_bd_aux hjLt hmS_jMin hjMax hed_m1 hed_m2
    let esMod := takeStride stepS (nSteps + 3) (edgesWin.drop (m.jMin - stepS - (256 * cfg.winTileLo + cfg.winDrop)))
    have hes_sp := takeStride_drop_spec stepS hstepS_pos edgesWin (nSteps + 3)
      (m.jMin - stepS - (256 * cfg.winTileLo + cfg.winDrop)) (Or.inr hes_bd)
    have hes_len : esMod.length = nSteps + 3 := hes_sp.1
    have hes_get : ∀ i < nSteps + 3, esMod.getD i 0 =
        fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (m.jMin - 3 * m.stride3 + i * (3 * m.stride3)) := fun i hi => by
      dsimp [esMod]
      rw [hes_sp.2 i hi, hed_get _ (hes_get_bd_aux hjLt hmS_jMin hjMax hed_m1 hed_m2 hi)]
      exact congrArg (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256))) (hes_get_idx_aux hed_m1)
    have hj_tile : ∀ j, m.jMin ≤ j → j ≤ m.jMax → cfg.b0 ≤ j / 256 ∧ j / 256 < cfg.b0 + cfg.nMax := fun j hj1 hj2 =>
      hj_tile_aux hj_b0 hj_nMax hj1 hj2
    have hnSteps_fuel : nSteps + 1 ≤ 2 ^ 20 :=
      hnSteps_fuel_aux hmS_pos hjMin hjMax hjMax_ub hwinLen
    generalize hst_def : buildRefTreeStride m.stride3 cfg.M (cfg.bb - cfg.M) m.D phiQ (420 * cfg.M * F * m.wd)
      (F * m.wd) (420 * phiWheel) (420 * F * phiWheel * B0) m.W m.resv m.winBase m.jMin m.jMax m.hiBound
      cfg.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) 20 0 (nSteps + 1) esMod (0 + 36) (dLogList.drop (0 + 36 + 1)) rCur = st at hst_ok hloop
    exact between_of_s3_sound hM hM_lt hbM hu hm hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_le hbb_gt hbb_eq
      hwb_ge hwb_lt hmBlk_pos hwinLen hmBlk_kB hnCol hlenB_col hwd hW hWeq hw1 hq1 hdiv hphiQ rfl rfl rfl rfl hdMax_b
      hden hep hE0 (by positivity) hD (hbM.trans ((Nat.le_succ cfg.bb).trans hwb_ge)) hmS_pos hmS_jMin hjMin hjMax hjMax_ub hjLt hj_tile
      m.dims hv_dims m.h m.genVals hh_pos hchkU (mkModS3BCtx cfg.off cfg.nCol81 m len7s st)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 rfl rfl rfl rfl rfl (Nat.add_sub_of_le hsh7_le) (Nat.sub_add_cancel hlen7_ge)
      hp2_col ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hphi_ub
      esMod dLogList hes_len hes_get hdLen hdGet 20 (0 + 36) hnSteps_fuel rCur hinv_36 hcor_36 (Nat.le_of_succ_le hdMax37)
      st hst_def.symm hst_ok (mkModS3BCtx_refLo2 cfg.off cfg.nCol81 m len7s st) (mkModS3BCtx_refHi2 cfg.off cfg.nCol81 m len7s st)
      T1 T2 T3 T4 T5 T6 T7 hT1_len hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq
      hT1_lt20 hT2_lt20 hT3_lt20 hT4_lt20 hT5_lt20 hT6_lt20 hT7_lt20 hloop


theorem verifyBatch_sound (cfg : BatchCfg)
    (hBases : ∀ m ∈ cfg.mods, BaseBounds m.base m.phiBase m.dLo m.dHi)
    (hok : verifyBatch cfg = true) :
    ∀ m ∈ cfg.mods,
      ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
        |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  unfold verifyBatch at hok
  simp only [Bmor10797aConv.forceN_eq, Bmor10797aConv.forceListN_eq, forcePairs_eq, forceTriplesA_eq, forcePlan_eq, edgesWinGStrict_eq] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hok
  rcases hok with ⟨hmOk, hM, hM_lt, hbM, hnMax_pos, hbd_16k, hnTilesDL_pos, hdMax37, hdMax9409, hdl_bd,
    hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, _, hbb_eq, hlenB_cap, hlenB_col, hnCol, hoff_37, hbb_le, hbb_gt,
    hwin_lo, hwin_hi, hnPages_pos, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
    hspecs, hG_ub, hmods_sp, hmicro_fast, htiles, htail⟩
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hpg_hi
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hsk_cov
  have hu : Covers cfg.M 1 cfg.unit := by
    apply unit_covers_of_M cfg.M cfg.unit
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hmOk
    rcases hmOk with (((((h | h) | h) | h) | h) | h) | h
    · left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; left; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · right; right; right; right; right; right; exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩
  have hm := checkMicro_of_fast cfg.unit cfg.loWord cfg.hiWord hmicro_fast
  have hp : ∀ t, cfg.b0 ≤ t → t < cfg.b0 + cfg.nMax → tilePasses cfg.loWord cfg.hiWord (atIndex (atIndex cfg.unit 256)) t = true :=
    checkTilesAt_ok (Nat.le_trans (Nat.le_add_left _ _) hbd_16k) hbd_16k htiles
  cases hdl : buildDLogListG (mkUnpackMasks 8) cfg.loWord (atIndex cfg.unit 256) cfg.b0 cfg.nTilesDLog cfg.dMaxBatch with
  | none => simp [hdl] at htail
  | some dLogList =>
    simp only [hdl] at htail
    have ⟨hdLen, hdGet⟩ := buildDLogListG_sound hM hu hm cfg.b0 cfg.nTilesDLog cfg.dMaxBatch rfl
      hdMax37 hnTilesDL_pos (by omega) (fun t ht1 ht2 => hp t ht1 (by omega)) dLogList hdl
    let specs := cfg.mods.map fun m => (m.q, m.baseGrp, m.gi)
    let ps := specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg)
    change (match evalBatchPagesTree ps cfg.maxSpan (p72Of cfg.n72) (p72Log cfg.n72) cfg.loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex cfg.unit 256) cfg.dTile cfg.bPageLo cfg.nPages with
      | none => false
      | some bank => _) = true at htail
    cases hbank : evalBatchPagesTree ps cfg.maxSpan (p72Of cfg.n72) (p72Log cfg.n72) cfg.loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex cfg.unit 256) cfg.dTile cfg.bPageLo cfg.nPages with
    | none => simp only [hbank] at htail; cases htail
    | some bank =>
      simp only [hbank, List.all_eq_true] at htail
      have hsp_c := checkSpecsAux_sound 0 specs ((specs.map fun t => t.2.2).sum) hspecs
      have hmods_all : ∀ m ∈ cfg.mods, 1 < m.q ∧ cfg.maxSpan ≤ 253 * m.q ∧
          256 * cfg.winTileLo + cfg.winDrop ≤ m.jMin - 3 * m.stride3 ∧
          m.jMax + 3 * m.stride3 + 1 - (256 * cfg.winTileLo + cfg.winDrop) ≤ 256 * cfg.nTilesWin - cfg.winDrop := by
        intro m hm_mem
        have h' := List.all_eq_true.mp hmods_sp m hm_mem
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq, nat_sub_eq] at h'
        exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
      have hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ cfg.maxSpan ≤ 253 * q := by
        intro q bg gi hmem
        dsimp [specs] at hmem
        rcases List.mem_map.mp hmem with ⟨m, hm_m, hEq⟩
        cases hEq
        exact ⟨(hmods_all m hm_m).1, (hmods_all m hm_m).2.1⟩
      have hn72_ub : cfg.n72 ≤ 128 := by simpa using hn72_hi
      have hpg_mono : ∀ j, 256 * cfg.bPageLo ≤ j → j < 256 * (cfg.bPageLo + cfg.nPages * 2 ^ cfg.dTile) →
          clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) j) ≤
          clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (j + 1)) := fun j hj1 hj2 => by
        have ht0 : cfg.b0 ≤ j / 256 ∧ j / 256 < cfg.b0 + cfg.nMax := by
          have : cfg.bPageLo ≤ j / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; exact hj1)
          have : j / 256 < cfg.bPageLo + cfg.nPages * 2 ^ cfg.dTile := Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; exact hj2)
          omega
        have ht1 : cfg.b0 ≤ (j + 1) / 256 ∧ (j + 1) / 256 < cfg.b0 + cfg.nMax := by
          have : cfg.bPageLo ≤ (j + 1) / 256 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [mul_comm]; omega)
          have hlt256 : (j + 1) / 256 < cfg.b0 + cfg.nMax :=
            Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by rw [mul_comm]; omega)
          exact ⟨by omega, hlt256⟩
        have hp0 := hp _ ht0.1 ht0.2
        have hp1 := hp _ ht1.1 ht1.2
        have hpos1 : 0 < fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (j + 1) := by
          have := fastEdge_ge_exp hM hu hm (seedPow_covers hu) hp1
          have h0 : (0 : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) / cfg.M) := Real.exp_pos _
          exact_mod_cast h0.trans_le this
        have hle1 : j + 1 ≤ logBin cfg.M (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (j + 1)) :=
          (fastEdge_le_index hM hu hm (seedPow_covers hu) hp1 hpos1).mp le_rfl
        have hfe_le : fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) j ≤ fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (j + 1) :=
          (fastEdge_le_index hM hu hm (seedPow_covers hu) hp0 hpos1).mpr (by omega)
        exact clampEdge_mono hfe_le
      have hp72_sp := p72Of_spec cfg.n72 hn72_lo hn72_ub
      have hp72_pos := p72Of_pos cfg.n72 hn72_lo hn72_ub
      have hG_p72 : (specs.map fun t => t.2.2).sum ≤ 3 * p72Of cfg.n72 :=
        hG_ub.trans (Nat.mul_le_mul_left 3 hp72_sp.1)
      have hev := evalBatchPagesTree_eq hu hm ps specs cfg.maxSpan (p72Of cfg.n72) (p72Log cfg.n72) hp72_sp.2.2
        rfl hsp_c.1 hG_p72 hp72_pos hp72_sp.2.1 hspanCap hqSpan
        cfg.bPageLo (cfg.nPages * 2 ^ cfg.dTile) (by omega)
        (fun t ht1 ht2 => hp t (by omega) (by omega)) hpg_mono cfg.dTile
        cfg.bPageLo cfg.nPages bank hnPages_pos le_rfl le_rfl hbank
      let tb := trimBatchBank cfg.skip0 (fastOnes 27 cfg.lenB * (2 ^ 24 - 1)) bank
      have htrim := trimBatchBank_eq specs (atIndex (atIndex cfg.unit 256)) cfg.unit
        cfg.bPageLo cfg.nPages cfg.dTile cfg.off cfg.skip0 cfg.lenB (p72Of cfg.n72) cfg.maxSpan
        hoff_pg hsk_cov hqSpan bank hev.1 hev.2.1 hev.2.2
      let edgesWin := edgesWinG (mkUnpackMasks 8) cfg.loWord (atIndex cfg.unit 256) cfg.winTileLo cfg.winDrop cfg.nTilesWin
      have hed := edgesWinG_sound hu hm (256 * cfg.winTileLo + cfg.winDrop + 1) cfg.winTileLo cfg.winDrop cfg.nTilesWin rfl
        (by omega) (by omega) (by omega) (fun t ht1 ht2 => hp t (by omega) (by omega))
      have hsp_edge : ∀ r < cfg.lenB, clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (cfg.off + r + 1)) -
          clampEdge (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (cfg.off + r)) ≤ cfg.maxSpan := fun r hr => by
        simpa [hoff_pg, Nat.add_assoc] using hev.2.2 (cfg.skip0 + r) (by omega)
      have hoff_rng' : cfg.b0 ≤ cfg.off / 256 ∧ cfg.off / 256 < cfg.b0 + cfg.nMax := ⟨hoff_b0, by
        have : cfg.off / 256 ≤ (cfg.bb + 1) / 256 := Nat.div_le_div_right (by omega)
        omega⟩
      have hbb_rng' : cfg.b0 ≤ cfg.bb / 256 ∧ cfg.bb / 256 < cfg.b0 + cfg.nMax ∧
          cfg.b0 ≤ (cfg.bb + 1) / 256 ∧ (cfg.bb + 1) / 256 < cfg.b0 + cfg.nMax := by
        have h1 : cfg.off / 256 ≤ cfg.bb / 256 := Nat.div_le_div_right (by omega)
        have h2 : cfg.bb / 256 ≤ (cfg.bb + 1) / 256 := Nat.div_le_div_right (by omega)
        exact ⟨by omega, by omega, by omega, hbb_nMax⟩
      intro m hm_mem
      have hmem_sp : (m.q, m.baseGrp, m.gi) ∈ specs := List.mem_map.mpr ⟨m, hm_mem, rfl⟩
      exact verifyModFromBatch_sound hM hM_lt hbM hu hm hp hdMax37 hdMax9409 hdLen hdGet hed.1
        (fun i hi => by simpa [Nat.add_sub_cancel] using hed.2 i hi)
        hoff_pos hoff_rng' hbb_rng' hoff_37 hbb_le hbb_gt hbb_eq hlenB_cap hlenB_col hnCol
        (p72Of cfg.n72) specs hsp_c.1 hG_p72 htrim.1 htrim.2 hqSpan hsp_edge hmem_sp
        (hmods_all m hm_mem).2.2.1 (hmods_all m hm_mem).2.2.2 (hBases m hm_mem) (htail m hm_mem)


-- ============================================================
-- Stage 3B (Bank72 + Truncated Stage 2 + Per-Modulus Unpack)
-- ============================================================

structure BucketCfg where
  M : ℕ
  unit : ℕ × ℕ
  loWord : ℕ
  hiWord : ℕ
  b0 : ℕ
  nMax : ℕ
  dTile : ℕ
  nTilesDLog : ℕ
  dMaxBatch : ℕ
  winTileLo : ℕ
  winDrop : ℕ
  nTilesWin : ℕ
  off : ℕ
  bb : ℕ
  lenB : ℕ
  bPageLo : ℕ
  nPages : ℕ
  skip0 : ℕ
  n72 : ℕ
  nCol81 : ℕ
  maxSpan : ℕ
  specs : List (ℕ × ℕ × ℕ)
  groups : List (List (ℕ × ℕ))
  chunkMeta : List (ℕ × ℕ)


def checkBucketMeta (b : BucketCfg) : Bool :=
  let mOk :=
    (Nat.beq b.M 8192 && Nat.beq b.unit.1 unit8192.1 && Nat.beq b.unit.2 unit8192.2) ||
    (Nat.beq b.M 6656 && Nat.beq b.unit.1 unit6656.1 && Nat.beq b.unit.2 unit6656.2) ||
    (Nat.beq b.M 10240 && Nat.beq b.unit.1 unit10240.1 && Nat.beq b.unit.2 unit10240.2) ||
    (Nat.beq b.M 24576 && Nat.beq b.unit.1 unit24576.1 && Nat.beq b.unit.2 unit24576.2) ||
    (Nat.beq b.M 13312 && Nat.beq b.unit.1 unit13312.1 && Nat.beq b.unit.2 unit13312.2) ||
    (Nat.beq b.M 14336 && Nat.beq b.unit.1 unit14336.1 && Nat.beq b.unit.2 unit14336.2) ||
    (Nat.beq b.M 19456 && Nat.beq b.unit.1 unit19456.1 && Nat.beq b.unit.2 unit19456.2)
  let specsG := (b.specs.map fun t => t.2.2).sum
  mOk &&
  Nat.blt 0 b.M && Nat.blt b.M 100000 &&
  Nat.ble b.M b.bb &&
  Nat.blt 0 b.nMax &&
  Nat.blt (Nat.add b.b0 b.nMax) 16384 &&
  Nat.blt 0 b.nTilesDLog &&
  Nat.ble 37 b.dMaxBatch &&
  Nat.blt b.dMaxBatch 9409 &&
  Nat.ble (Nat.add b.b0 b.nTilesDLog) (Nat.add b.b0 b.nMax) &&
  Nat.ble 1 b.off &&
  Nat.ble b.off b.bb &&
  Nat.ble b.b0 (Nat.div b.off 256) &&
  Nat.blt (Nat.div (Nat.add b.bb 1) 256) (Nat.add b.b0 b.nMax) &&
  Nat.beq (Nat.add b.off b.lenB) (Nat.add b.bb 1) &&
  Nat.ble b.lenB 2097152 &&
  Nat.ble b.lenB (Nat.mul 3 b.nCol81) &&
  Nat.ble b.nCol81 520000 &&
  Nat.ble (fastEdge b.unit (atIndex (atIndex b.unit 256)) b.off) 37 &&
  Nat.ble (fastEdge b.unit (atIndex (atIndex b.unit 256)) b.bb) B0 &&
  Nat.blt B0 (fastEdge b.unit (atIndex (atIndex b.unit 256)) (Nat.add b.bb 1)) &&
  Nat.ble b.b0 b.winTileLo &&
  Nat.ble (Nat.add b.winTileLo b.nTilesWin) (Nat.add b.b0 b.nMax) &&
  Nat.blt 0 b.nPages &&
  Nat.ble b.b0 b.bPageLo &&
  Nat.ble (Nat.add b.bPageLo (Nat.mul b.nPages (Nat.shiftLeft 1 b.dTile))) (Nat.sub (Nat.add b.b0 b.nMax) 1) &&
  Nat.beq b.off (Nat.add (Nat.mul 256 b.bPageLo) b.skip0) &&
  Nat.ble (Nat.add b.skip0 b.lenB) (Nat.mul b.nPages (Nat.shiftLeft 1 (Nat.add 8 b.dTile))) &&
  Nat.ble 1 b.n72 && Nat.ble b.n72 128 &&
  Nat.ble b.maxSpan cap &&
  checkSpecsAux 0 b.specs specsG &&
  Nat.ble specsG (Nat.mul 3 (p72Of b.n72)) &&
  checkGroupsValid (p72Of b.n72) b.groups &&
  checkChunksContig b.bPageLo b.dTile b.nPages b.chunkMeta &&
  Nat.ble b.chunkMeta.length 256 &&
  b.specs.all fun t => Nat.blt 1 t.1 && Nat.ble b.maxSpan (Nat.mul 253 t.1)


inductive ChunksEvalOk (ps : List (ℕ × ℕ × ℕ)) (maxSpan p72 d72 loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) : List (ℕ × ℕ) → List (List ℕ) → Prop
  | nil : ChunksEvalOk ps maxSpan p72 d72 loWord tileUnit dTile groups [] []
  | cons {bC nPC bk restM restB} :
      evalChunkPack72 ps maxSpan p72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bC nPC groups = some bk →
      ChunksEvalOk ps maxSpan p72 d72 loWord tileUnit dTile groups restM restB →
      ChunksEvalOk ps maxSpan p72 d72 loWord tileUnit dTile groups ((bC, nPC) :: restM) (bk :: restB)


theorem ChunksEvalOk.spec {ps : List (ℕ × ℕ × ℕ)} {maxSpan p72 d72 loWord : ℕ} {tileUnit : ℕ × ℕ} {dTile : ℕ}
    {groups : List (List (ℕ × ℕ))} :
    ∀ {cm : List (ℕ × ℕ)} {cb : List (List ℕ)},
      ChunksEvalOk ps maxSpan p72 d72 loWord tileUnit dTile groups cm cb →
      cb.length = cm.length ∧
      ∀ c < cm.length,
        let (bC, nPC) := cm.getD c (0, 0)
        evalChunkPack72 ps maxSpan p72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          tileUnit dTile bC nPC groups = some (cb.getD c [])
  | [], [], .nil => ⟨rfl, fun _ h => by simp at h⟩
  | (_ :: restM), _ :: _, .cons hhd htl => by
    have ih := ChunksEvalOk.spec htl
    refine ⟨by simp [ih.1], fun c hc => ?_⟩
    cases c with
    | zero => simpa [List.getD_cons_zero] using hhd
    | succ k =>
      have hk : k < restM.length := by simp at hc; omega
      simpa [List.getD_cons_succ] using ih.2 k hk


theorem eq_some_getD_of_opt {α : Type} (x y : Option α) (a : α)
    (hx : x = y) (hs : x.isSome = true) : y = some (x.getD a) := by
  cases x with
  | none => simp at hs
  | some v => rw [← hx]; rfl


def specInListB (q bg gi : ℕ) (specs : List (ℕ × ℕ × ℕ)) : Bool :=
  specs.any fun t => Nat.beq t.1 q && Nat.beq t.2.1 bg && Nat.beq t.2.2 gi


theorem specInListB_sound (q bg gi : ℕ) (specs : List (ℕ × ℕ × ℕ))
    (h : specInListB q bg gi specs = true) : (q, bg, gi) ∈ specs := by
  unfold specInListB at h
  rcases List.any_eq_true.mp h with ⟨t, ht, hbeq⟩
  simp only [Bool.and_eq_true, Nat.beq_eq] at hbeq
  rcases t with ⟨t1, t2, t3⟩
  dsimp only at hbeq
  rcases hbeq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact ht


def extractStrideTilesAux (mask288 stepS : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | cnt + 1, pos, tiles =>
    match tiles with
    | [] => []
    | pw :: rest =>
      let lane := Nat.land (Nat.shiftRight pw (Nat.mul 288 pos)) mask288
      let nextPos := Nat.add pos stepS
      if Nat.blt nextPos 256 then
        Bmor10797aEngine.forceN lane fun l =>
        Bmor10797aEngine.forceN nextPos fun np =>
        l :: extractStrideTilesAux mask288 stepS cnt np (pw :: rest)
      else
        let q := Nat.div nextPos 256
        let r := Nat.mod nextPos 256
        Bmor10797aEngine.forceN lane fun l =>
        Bmor10797aEngine.forceN r fun r' =>
        l :: extractStrideTilesAux mask288 stepS cnt r' (dropN q (pw :: rest))


private theorem packedTileFast_lane_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b pos : ℕ) (hb : b < 16384) (hpos : pos < 256)
    (hp : tilePasses loWord hiWord (atIndex (atIndex unit 256)) b = true) :
    Nat.land (Nat.shiftRight (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) b).1) (Nat.mul 288 pos))
      (Nat.sub (Nat.shiftLeft 1 288) 1) = fastEdge unit (atIndex (atIndex unit 256)) (256 * b + pos) := by
  rw [seedPowS_eq (atIndex unit 256) b hb, packedTileFast_eq]
  change ((packedTile loWord (atIndex (atIndex unit 256) b).1 >>> (288 * pos)) &&& ((1 <<< 288) - 1)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact packedTile_fastEdge hu hm (seedPow_covers hu b) hp (by simpa [tileSize] using hpos)


theorem extractStrideTilesAux_spec {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (bStart bEnd stepS : ℕ) (hbEnd : bEnd ≤ 16384)
    (hp : ∀ t, bStart ≤ t → t < bEnd → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) :
    ∀ cnt baseTile pos (tiles : List ℕ),
      bStart ≤ baseTile →
      pos < 256 →
      (∀ k, baseTile + k < bEnd → k < tiles.length ∧
        tiles.getD k 0 = packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (baseTile + k)).1) →
      (cnt = 0 ∨ baseTile + (pos + (cnt - 1) * stepS) / 256 < bEnd) →
      let out := extractStrideTilesAux (Nat.sub (Nat.shiftLeft 1 288) 1) stepS cnt pos tiles
      out.length = cnt ∧
      ∀ i < cnt, out.getD i 0 = fastEdge unit (atIndex (atIndex unit 256)) (256 * baseTile + pos + i * stepS)
  | 0, _, _, _, _, _, _, _ => ⟨rfl, fun _ h => by simp at h⟩
  | cnt + 1, baseTile, pos, tiles, hbase_ge, hpos, hTile, hcov => by
    have hcov' : baseTile + (pos + cnt * stepS) / 256 < bEnd := by
      rcases hcov with h0 | h1
      · cases h0
      · simpa using h1
    have hbase_lt : baseTile < bEnd := by
      have hdiv_ge : 0 ≤ (pos + cnt * stepS) / 256 := Nat.zero_le _
      omega
    have h0 := hTile 0 (by simpa using hbase_lt)
    cases hts : tiles with
    | nil => rw [hts] at h0; simp at h0
    | cons pw rest =>
      have hpw_eq : pw = packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) baseTile).1 := by
        have hg0 := h0.2
        rw [hts, List.getD_cons_zero, Nat.add_zero] at hg0
        exact hg0
      have hlane : Nat.land (Nat.shiftRight pw (Nat.mul 288 pos)) (Nat.sub (Nat.shiftLeft 1 288) 1) =
          fastEdge unit (atIndex (atIndex unit 256)) (256 * baseTile + pos) := by
        rw [hpw_eq]
        exact packedTileFast_lane_eq hu hm baseTile pos (lt_of_lt_of_le hbase_lt hbEnd) hpos (hp baseTile hbase_ge hbase_lt)
      dsimp only
      unfold extractStrideTilesAux
      by_cases hnp : pos + stepS < 256
      · have hblt : Nat.blt (Nat.add pos stepS) 256 = true := Nat.blt_eq.mpr hnp
        simp only [hblt, ↓reduceIte, Bmor10797aEngine.forceN_eq]
        rw [nat_add_eq pos stepS]
        have hcov_rec : cnt = 0 ∨ baseTile + (pos + stepS + (cnt - 1) * stepS) / 256 < bEnd := by
          cases cnt with
          | zero => left; rfl
          | succ cnt' =>
            right
            rw [show pos + stepS + ((cnt' + 1) - 1) * stepS = pos + (cnt' + 1) * stepS by simp only [Nat.add_sub_cancel]; ring]
            exact hcov'
        have ih := extractStrideTilesAux_spec hu hm bStart bEnd stepS hbEnd hp cnt baseTile (pos + stepS) (pw :: rest)
          hbase_ge hnp (fun k hk => by rw [← hts]; exact hTile k hk) hcov_rec
        dsimp only at ih
        refine ⟨by rw [List.length_cons, ih.1], fun i hi => ?_⟩
        cases i with
        | zero => rw [List.getD_cons_zero, hlane]; simp only [Nat.zero_mul, Nat.add_zero]
        | succ i' =>
          simp only [List.getD_cons_succ]
          rw [ih.2 i' (Nat.lt_of_succ_lt_succ hi)]
          congr 1; ring
      · have hblt : Nat.blt (Nat.add pos stepS) 256 = false := by
          cases h : Nat.blt (Nat.add pos stepS) 256
          · rfl
          · exfalso; exact hnp (Nat.blt_eq.mp (by rw [nat_add_eq] at h; exact h))
        simp only [hblt, Bool.false_eq_true, ↓reduceIte, Bmor10797aEngine.forceN_eq]
        set q := Nat.div (Nat.add pos stepS) 256
        set r := Nat.mod (Nat.add pos stepS) 256
        have hdm : 256 * q + r = pos + stepS := by
          change 256 * ((pos + stepS) / 256) + (pos + stepS) % 256 = pos + stepS
          exact Nat.div_add_mod (pos + stepS) 256
        have hr_lt : r < 256 := Nat.mod_lt _ (by decide)
        have hTile_drop : ∀ k, baseTile + q + k < bEnd →
            k < (dropN q (pw :: rest)).length ∧
            (dropN q (pw :: rest)).getD k 0 = packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
              ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (baseTile + q + k)).1 := by
          intro k hk
          have hk' := hTile (q + k) (by rw [← Nat.add_assoc]; exact hk)
          rw [dropN_eq, ← hts, List.length_drop, Nat.add_assoc]
          refine ⟨by omega, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
          exact hk'.2
        have hcov_rec : cnt = 0 ∨ (baseTile + q) + (r + (cnt - 1) * stepS) / 256 < bEnd := by
          cases cnt with
          | zero => left; rfl
          | succ cnt' =>
            right
            have hadd : r + ((cnt' + 1) - 1) * stepS + 256 * q = pos + (cnt' + 1) * stepS := by
              have hc : (cnt' + 1) - 1 = cnt' := Nat.add_sub_cancel _ 1
              rw [hc]
              linarith
            have hdiv : (r + ((cnt' + 1) - 1) * stepS) / 256 + q = (pos + (cnt' + 1) * stepS) / 256 := by
              rw [← hadd, Nat.add_mul_div_left _ _ (by decide)]
            omega
        have ih := extractStrideTilesAux_spec hu hm bStart bEnd stepS hbEnd hp cnt (baseTile + q) r (dropN q (pw :: rest))
          (by omega) hr_lt hTile_drop hcov_rec
        dsimp only at ih
        refine ⟨by rw [List.length_cons, ih.1], fun i hi => ?_⟩
        cases i with
        | zero => rw [List.getD_cons_zero, hlane]; simp only [Nat.zero_mul, Nat.add_zero]
        | succ i' =>
          simp only [List.getD_cons_succ]
          rw [ih.2 i' (Nat.lt_of_succ_lt_succ hi)]
          congr 1; linarith


def verifyModFromBank72 (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ) (chunkBanks : List (List ℕ))
    (m : ModCfg) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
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
  let stepS := Nat.mul 3 m.stride3
  Nat.blt 0 m.h &&
  Nat.ble (Nat.mul (Nat.mul 2 m.dims.prod) m.h) 256 &&
  validDimsB m.dims &&
  checkUnitTable m.q m.dims m.h m.genVals &&
  specInListB m.q m.baseGrp m.gi b.specs &&
  checkModPackSlots m.q m.baseGrp m.dims m.h m.genVals b.groups modGroups modSlots &&
  Nat.ble (Nat.add b.bb 1) m.winBase &&
  Nat.blt m.winBase (2 ^ 22) &&
  Nat.blt 0 m.mBlk &&
  Nat.blt (Nat.mul 3 m.mBlk) (2 ^ 19) &&
  Nat.ble m.mBlk (2 ^ m.kBits) &&
  Nat.ble m.kBits 20 &&
  Nat.ble (Nat.add (Nat.mul 2 b.off) 2) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 3 b.off) 3) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 4 b.off) 4) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 5 b.off) 5) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 6 b.off) 6) m.winBase &&
  Nat.ble m.winBase (Nat.mul 7 b.off) &&
  Nat.ble sh7 winLen &&
  Nat.ble 7 len7 &&
  Nat.ble pref2 (Nat.mul 3 b.nCol81) &&
  Nat.ble len2 2097152 &&
  Nat.ble len2 (Nat.add b.lenB b.lenB) &&
  Nat.ble len7 2097152 &&
  Nat.blt 0 m.stride3 &&
  Nat.ble stepS m.jMin &&
  Nat.beq m.jMin (Nat.add m.winBase 8) &&
  Nat.blt m.jMin m.jMax &&
  Nat.beq (Nat.mod (Nat.sub m.jMax m.jMin) stepS) 0 &&
  Nat.ble (Nat.add m.jMax 1) (Nat.add m.winBase winLen) &&
  Nat.ble m.dMax b.dMaxBatch &&
  Nat.ble b.b0 (Nat.div (Nat.sub m.jMin stepS) 256) &&
  Nat.blt (Nat.div (Nat.add m.jMax stepS) 256) (Nat.add b.b0 b.nMax) &&
  Nat.ble b.winTileLo (Nat.div (Nat.sub m.jMin stepS) 256) &&
  Nat.blt (Nat.div (Nat.add m.jMax stepS) 256) (Nat.add b.winTileLo b.nTilesWin) &&
  let phiQ := Nat.mul (Nat.mul 2 m.dims.prod) m.h
  Bmor10797aEngine.forceListN (unpackModT1From72 b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanks modGroups modSlots) fun T1 =>
  fBeq (sumT1Vec T1) fun s1 =>
  fBeq (Bmor10797aConv.widenWord 27 80 (Nat.add (Nat.log2 b.lenB) 1) s1) fun s1w =>
  fBeq (sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2) fun s2w =>
  fBeq (sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3) fun s3w =>
  fBeq (sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4) fun s4w =>
  fBeq (sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5) fun s5w =>
  fBeq (sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6) fun s6w =>
  fBeq (sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7) fun s7w =>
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
  Bmor10797aEngine.forceListN (runSq27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add l1_2 l1_2)) 16) len2 (truncVec27 l1_2 T1)) fun T2 =>
  Bmor10797aEngine.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len3 l1_3)) 16) len3 (truncVec27 len3 T2) (truncVec27 l1_3 T1)) fun T3 =>
  Bmor10797aEngine.forceListN (runSq27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len4 len4)) 16) len4 (truncVec27 len4 T2)) fun T4 =>
  Bmor10797aEngine.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len5 l1_5)) 16) len5 (truncVec27 len5 T4) (truncVec27 l1_5 T1)) fun T5 =>
  Bmor10797aEngine.forceListN (runSq27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len6 len6)) 16) len6 (truncVec27 len6 T3)) fun T6 =>
  Bmor10797aEngine.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len7 l1_7)) 16) len7 (truncVec27 len7 T6) (truncVec27 l1_7 T1)) fun T7 =>
  let m20 := Nat.sub (2 ^ 20) 1
  let m21 := Nat.sub (2 ^ 21) 1
  checkWordMask (Nat.mul (fastOnes 27 b.lenB) m20) T1 &&
  checkWordMask (Nat.mul (fastOnes 27 len2) m20) T2 &&
  checkWordMask (Nat.mul (fastOnes 27 len3) m21) T3 &&
  checkWordMask (Nat.mul (fastOnes 27 len4) m20) T4 &&
  checkWordMask (Nat.mul (fastOnes 27 len5) m20) T5 &&
  checkWordMask (Nat.mul (fastOnes 27 len6) m20) T6 &&
  checkWordMask (Nat.mul (fastOnes 27 len7) m20) T7 &&
  Bmor10797aEngine.forceN (Nat.mul (Nat.mul (Nat.mul 420 b.M) F) m.wd) fun dDen =>
  Bmor10797aEngine.forceN (Nat.mul F m.wd) fun fWd =>
  Bmor10797aEngine.forceN (Nat.mul 420 phiWheel) fun c420phi =>
  Bmor10797aEngine.forceN (Nat.mul (Nat.mul (Nat.mul 420 F) phiWheel) B0) fun c420FphiB =>
  let dLogList := unpack24Tree 14 dLogWord (Nat.add b.dMaxBatch 1) []
  match advanceRegNat m.W c420FphiB (Nat.sub b.bb b.M) 36 0 (dropN 1 dLogList) RegNat.empty with
  | none => false
  | some (dCur, dLogs, rCur) =>
    let nSteps := Nat.div (Nat.sub m.jMax m.jMin) stepS
    let tLo := Nat.sub (Nat.div (Nat.sub m.jMin stepS) 256) b.winTileLo
    let localDrop := Nat.sub (Nat.sub m.jMin stepS) (Nat.mul 256 (Nat.add b.winTileLo tLo))
    Bmor10797aEngine.forceN (Nat.sub (Nat.shiftLeft 1 288) 1) fun m288 =>
    let esMod := extractStrideTilesAux m288 stepS (Nat.add nSteps 3) localDrop (dropN tLo ewinTiles)
    forceRefTreeStride (buildRefTreeStride m.stride3 b.M (Nat.sub b.bb b.M) m.D phiQ dDen fWd c420phi c420FphiB
      m.W m.resv m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
      20 0 (Nat.add nSteps 1) esMod dCur dLogs rCur) fun st =>
    st.ok &&
    forceS3BCtx (mkModS3BCtx b.off b.nCol81 m len7s st) fun ctx =>
    loopS3B27 ctx 1 T1 T2 T3 T4 T5 T6 T7 &&
    checkEndpointCfg m.q m.wd m.W m.pDiv m.epPairs m.E0 &&
    checkDensityCfg m.q m.base m.phiBase m.dLo m.dHi m.inv m.wd m.W m.pDiv m.pExtra m.errNum m.E0 m.D


private theorem win_slice_cov_aux {winTileLo nTilesWin nMax b0 stride3 jMin jMax nSteps : ℕ}
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hS : 0 < stride3) (hjS : 3 * stride3 ≤ jMin) (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (htLo_le : winTileLo ≤ (jMin - 3 * stride3) / 256)
    (htHi_lt : (jMax + 3 * stride3) / 256 < winTileLo + nTilesWin) :
    let stepS := 3 * stride3
    let tLo := (jMin - stepS) / 256 - winTileLo
    let tHi := (jMax + stepS) / 256
    let tCnt := tHi - (winTileLo + tLo) + 1
    let localDrop := (jMin - stepS) - 256 * (winTileLo + tLo)
    tLo + tCnt ≤ nTilesWin ∧
    winTileLo + nTilesWin ≤ 16384 ∧
    (∀ t, winTileLo + tLo ≤ t → t < winTileLo + tLo + tCnt → b0 ≤ t ∧ t < b0 + nMax) ∧
    localDrop + (nSteps + 3 - 1) * stepS < 256 * tCnt ∧
    (∀ i < nSteps + 3, localDrop + i * stepS < 256 * tCnt ∧
      256 * (winTileLo + tLo) + (localDrop + i * stepS) = jMin - stepS + i * stepS) := by
  dsimp only
  have hj_le : jMin - 3 * stride3 ≤ jMax + 3 * stride3 := by omega
  have hdiv_le : (jMin - 3 * stride3) / 256 ≤ (jMax + 3 * stride3) / 256 := Nat.div_le_div_right hj_le
  have hwt_eq : winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo) = (jMin - 3 * stride3) / 256 := by omega
  have htc_eq : winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo) + ((jMax + 3 * stride3) / 256 - (winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo)) + 1) = (jMax + 3 * stride3) / 256 + 1 := by omega
  have hcov : ((jMin - 3 * stride3) / 256 - winTileLo) + ((jMax + 3 * stride3) / 256 - (winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo)) + 1) ≤ nTilesWin := by omega
  have hmul_lo : 256 * ((jMin - 3 * stride3) / 256) ≤ jMin - 3 * stride3 := by
    have := Nat.div_mul_le_self (jMin - 3 * stride3) 256; linarith
  have hmul_hi : jMax + 3 * stride3 < 256 * ((jMax + 3 * stride3) / 256 + 1) := by
    have := Nat.lt_div_mul_add (a := jMax + 3 * stride3) (by decide : 0 < 256); linarith
  have hlast : (jMin - 3 * stride3 - 256 * (winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo))) + (nSteps + 3 - 1) * (3 * stride3) <
      256 * ((jMax + 3 * stride3) / 256 - (winTileLo + ((jMin - 3 * stride3) / 256 - winTileLo)) + 1) := by
    have h1 : (nSteps + 3 - 1) * (3 * stride3) = nSteps * (3 * stride3) + 2 * (3 * stride3) := by
      rw [show nSteps + 3 - 1 = nSteps + 2 by omega]; ring
    rw [hwt_eq]
    have h2 : 256 * ((jMax + 3 * stride3) / 256 - (jMin - 3 * stride3) / 256 + 1) =
        256 * ((jMax + 3 * stride3) / 256 + 1) - 256 * ((jMin - 3 * stride3) / 256) := by
      rw [← Nat.sub_add_comm hdiv_le, Nat.mul_sub_left_distrib]
    omega
  refine ⟨hcov, by omega, fun t ht1 ht2 => ⟨by omega, by omega⟩, hlast, fun i hi => ?_⟩
  have hle_i : i * (3 * stride3) ≤ (nSteps + 3 - 1) * (3 * stride3) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, ?_⟩
  rw [hwt_eq]
  omega


private theorem localDrop_lt_256 {winTileLo stepS jMin : ℕ}
    (htLo_le : winTileLo ≤ (jMin - stepS) / 256) :
    (jMin - stepS) - 256 * (winTileLo + ((jMin - stepS) / 256 - winTileLo)) < 256 := by
  have hwt : winTileLo + ((jMin - stepS) / 256 - winTileLo) = (jMin - stepS) / 256 := by omega
  rw [hwt]
  have hlt := Nat.lt_div_mul_add (a := jMin - stepS) (by decide : 0 < 256)
  have hle := Nat.div_mul_le_self (jMin - stepS) 256
  omega


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem verifyModFromBank72_sound {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanks : List (List ℕ)} {m : ModCfg} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : buildDLogPack24 (mkUnpackMasks 8) b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch = some dLogWord)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanks)
    (hBase : BaseBounds m.base m.phiBase m.dLo m.dHi)
    (hok : verifyModFromBank72 b dLogWord ewinTiles chunkBanks m modGroups modSlots = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, 10000000000 < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  subst htile
  have hb' := hb
  unfold checkBucketMeta at hb'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
  rcases hb' with ⟨hmOk, hM_pos, hM_lt, hbM, hnMax_pos, hbd_16k, hnTilesDL_pos, hdMax37, hdMax9409, hdl_bd,
    hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, hlenB_cap, hlenB_col, hnCol, hoff_37, hbb_le, hbb_gt,
    hwin_lo, hwin_hi, hnPages_pos, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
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
  have hdl_sound := buildDLogPack24_sound hM_pos hu hm b.b0 b.nTilesDLog b.dMaxBatch rfl
    hdMax37 hnTilesDL_pos (by omega) (fun t ht1 ht2 => hp t ht1 (by omega)) dLogWord hdlog
  dsimp only at hdl_sound
  rcases hdl_sound with ⟨hdLen, hdGet⟩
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
  unfold verifyModFromBank72 at hok
  simp only [fBeq_eq, Bmor10797aEngine.forceN_eq, Bmor10797aEngine.forceListN_eq, forceRefTreeStride_eq, forceS3BCtx_eq] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, nat_mod_eq, and_assoc] at hok
  rcases hok with ⟨hh_pos, hphi_ub, hv_d, hchkU, hmem_sp_b, hmod_slots_chk, hwb_ge, hwb_lt, hmBlk_pos, hwinLen, hmBlk_kB, hkBits,
    hwb2, hwb3, hwb4, hwb5, hwb6, hwb7, hsh7_le, hlen7_ge, hp2_col, hlen2_cap, hlen2_le, hlen7_cap,
    hmS_pos, hmS_jMin, hjMin, hjLt, hjMod, hjMax_ub, hdMax_le, hj_b0, hj_nMax, hwin_tLo_le, hwin_tHi_lt,
    hs2_m, hs3_m, hs4_m, hs5_m, hs6_m, hs7_m, hm1, hm2, hm3, hm4, hm5, hm6, hm7, htail⟩
  have hmem := specInListB_sound m.q m.baseGrp m.gi b.specs hmem_sp_b
  have hmBlk_lt : m.mBlk < 2 ^ 18 := by omega
  cases hadv : advanceRegNat m.W (420 * F * phiWheel * B0) (b.bb - b.M) 36 0
      (dropN 1 (unpack24Tree 14 dLogWord (b.dMaxBatch + 1) [])) RegNat.empty with
  | none => simp only [hadv] at htail; cases htail
  | some p =>
    rcases p with ⟨dCur, dLogs, rCur⟩
    simp only [hadv, Bool.and_eq_true] at htail
    rcases htail with ⟨hst_ok, ⟨hloop, hep_ok⟩, hden_ok⟩
    have hv_dims : ValidDims m.dims := validDimsB_sound m.dims hv_d
    have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
    obtain ⟨E, hW, hWeq, hdiv, hden, hE0, hD⟩ := checkDensityCfg_sound hBase hden_ok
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
    let T1 := unpackModT1From72 b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanks modGroups modSlots
    have hT1_sp := unpackModT1From72_eq hM_pos hu hm b.specs hsp_c.1 (p72Of b.n72) b.b0 b.nMax b.maxSpan
      b.bPageLo b.nPages b.dTile b.off b.skip0 b.lenB hG_p72 hqSpan hp hfe_rng (fun r _ => by omega) hoff_pg hsk_cov
      b.groups hgs_ok b.chunkMeta chunkBanks hcm_len hcb_sp.1 hcm_sound.1
      (fun c hc => ⟨(hcm_sound.2 c hc).1, (hcm_sound.2 c hc).2.2.2.1⟩)
      hcb_eval_spec m.q m.baseGrp m.gi hmem m.dims m.h m.genVals hbij_units modGroups modSlots hmod_slots_chk
    dsimp only at hT1_sp
    rcases hT1_sp with ⟨hT1_len, hT1_ext⟩
    have hT1_eq : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 27) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi)
      simpa [Nat.mod_eq_of_lt him.1] using (hT1_ext i hi).1
    have hT1_lt27 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 2 ^ 27 :=
      fun i hi r hr => ((hT1_ext i hi).2 r hr).trans (by decide)
    have hc1_27 : ∀ a ∈ unitsFinset m.q, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 a (b.off + r) < 2 ^ 27 := fun a ha r hr => by
      obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hT1_lt27 i hi r hr
    have hs1_eq : sumT1Vec T1 = word (2 ^ 27) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) :=
      sumT1Vec_eq_27 m.q b.off b.lenB b.M m.dims hv_dims m.h m.genVals hchkU hh_pos hq1 T1 hT1_len hT1_eq
    have htc1_27 : ∀ r < b.lenB, totalCount m.q b.M 1 (b.off + r) < 2 ^ 27 := fun r hr => by
      unfold totalCount
      have hcard : (unitsFinset m.q).card ≤ phiQ := by
        have hsub : unitsFinset m.q ⊆ (Finset.range phiQ).image (unitElem m.q m.dims m.h m.genVals) := fun a ha => by
          obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
      have hle : ∀ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r) ≤ 256 := fun c hc => by
        obtain ⟨i, hi, rfl⟩ := hbij.2.2 c hc
        exact ((hT1_ext i hi).2 r hr).le
      calc ∑ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r)
          ≤ ∑ _c ∈ unitsFinset m.q, 256 := Finset.sum_le_sum hle
        _ = (unitsFinset m.q).card * 256 := by simp
        _ ≤ 256 * 256 := Nat.mul_le_mul_right _ (hcard.trans hphi_ub)
        _ < 2 ^ 27 := by decide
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
    have hlen_ord : len7 ≤ len6 ∧ len6 ≤ len5 ∧ len5 ≤ len4 ∧ len4 ≤ len3 ∧ len3 ≤ len2 := by
      dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
    have hlen_pos : 0 < len2 ∧ 0 < len3 ∧ 0 < len4 ∧ 0 < len5 ∧ 0 < len6 ∧ 0 < len7 := by
      dsimp [len2, len3, len4, len5, len6, len7, pref2, pref3, pref4, pref5, pref6, winLen]; omega
    have hlen_cap : len2 ≤ 2097152 ∧ len3 ≤ 2097152 ∧ len4 ≤ 2097152 ∧ len5 ≤ 2097152 ∧ len6 ≤ 2097152 ∧ len7 ≤ 2097152 := by omega
    have hbb_rng' : b.b0 ≤ (b.bb + 1) / 256 ∧ (b.bb + 1) / 256 < b.b0 + b.nMax := ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩
    let s1w := Bmor10797aConv.widenWord 27 80 (Nat.log2 b.lenB + 1) (sumT1Vec T1)
    have hs1w_eq : s1w = word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) := by
      dsimp [s1w]; rw [hs1_eq]
      let dW := Nat.log2 b.lenB + 1
      have hlen_lt : b.lenB ≤ 2 ^ dW := ((Nat.log2_lt hlenB_pos.ne').mp (Nat.lt_succ_self _)).le
      let g := fun r => if r < b.lenB then totalCount m.q b.M 1 (b.off + r) else 0
      have hext : word (2 ^ 27) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 27) (2 ^ dW) g := by
        rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
        exact word_zero_tail (2 ^ 27) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
      have hext_out : word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 80) (2 ^ dW) g := by
        rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
        exact word_zero_tail (2 ^ 80) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
      have hg : ∀ r < 2 ^ dW, g r < 2 ^ 27 := fun r _ => by dsimp [g]; split_ifs with h; exact htc1_27 r h; positivity
      exact (hext ▸ Bmor10797aConv.widenWord_eq 27 80 dW (word (2 ^ 27) (2 ^ dW) g) g (by decide) hg rfl).trans hext_out.symm
    let s2w := sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2
    let s3w := sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3
    let s4w := sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4
    let s5w := sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5
    let s6w := sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6
    let s7w := sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7
    obtain ⟨u2, hs2_w, htc2_u, hu2_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlenB_pos hlenB_pos hlen_pos.1 hlen_cap.1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hs1w_eq hs1w_eq htc1_27 htc1_27 (fun _ _ => by rw [one_mul]) (fun _ _ => by rw [one_mul]) hs2_m
    obtain ⟨u3, hs3_w, htc3_u, hu3_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.1 hlenB_pos hlen_pos.2.1 hlen_cap.2.1 (Or.inr hlen_ord.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) hs2_w hs1w_eq hu2_27 htc1_27 htc2_u (fun _ _ => by rw [one_mul]) hs3_m
    obtain ⟨u4, hs4_w, htc4_u, hu4_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.1 hlen_pos.1 hlen_pos.2.2.1 hlen_cap.2.2.1 (Or.inr (by omega)) (Or.inr (by omega)) hs2_w hs2_w hu2_27 hu2_27 htc2_u htc2_u hs4_m
    obtain ⟨u5, hs5_w, htc5_u, hu5_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.1 hlenB_pos hlen_pos.2.2.2.1 hlen_cap.2.2.2.1 (Or.inr hlen_ord.2.2.1) (Or.inl ⟨rfl, rfl⟩) hs4_w hs1w_eq hu4_27 htc1_27 htc4_u (fun _ _ => by rw [one_mul]) hs5_m
    obtain ⟨u6, hs6_w, htc6_u, hu6_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.1 hlen_cap.2.2.2.2.1 (Or.inr hlen_ord.2.1) (Or.inl ⟨rfl, rfl⟩) hs5_w hs1w_eq hu5_27 htc1_27 htc5_u (fun _ _ => by rw [one_mul]) hs6_m
    obtain ⟨u7, hs7_w, htc7_u, hu7_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
      hlen_pos.2.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.2 hlen_cap.2.2.2.2.2 (Or.inr hlen_ord.1) (Or.inl ⟨rfl, rfl⟩) hs6_w hs1w_eq hu6_27 htc1_27 htc6_u (fun _ _ => by rw [one_mul]) hs7_m
    have hc2_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 a (2 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc2_u r hr) (hu2_27 r hr))
    have hc3_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 a (3 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc3_u r hr) (hu3_27 r hr))
    have hc4_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 a (4 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc4_u r hr) (hu4_27 r hr))
    have hc5_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len5, count m.q wheel B0 (logBin b.M) 5 a (5 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc5_u r hr) (hu5_27 r hr))
    have hc6_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 a (6 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc6_u r hr) (hu6_27 r hr))
    have hc7_27 : ∀ a ∈ unitsFinset m.q, ∀ r < len7, count m.q wheel B0 (logBin b.M) 7 a (7 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => lt_of_le_of_lt (count_le_totalCount_mem ha) (lt_of_le_of_lt (htc7_u r hr) (hu7_27 r hr))
    have hc1_27' : ∀ a ∈ unitsFinset m.q, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 a (1 * b.off + r) < 2 ^ 27 :=
      fun a ha r hr => by simpa only [one_mul] using hc1_27 a ha r hr
    have hT1_eq' : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 27) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) :=
      fun i hi => by simpa only [one_mul] using (hT1_ext i hi).1
    have htr1 (lOut : ℕ) (hle : lOut ≤ b.lenB) :
        let v := truncVec27 lOut T1
        v.length = phiQ ∧
        ∀ i < phiQ, v.getD i 0 = word (2 ^ 27) lOut (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) := by
      have hs := truncVec27_sound b.lenB lOut hle T1 (fun i r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r))
        (fun i hi r hr => by simpa [one_mul] using hT1_lt27 i (Nat.lt_of_lt_of_eq hi hT1_len) r hr)
        (fun i hi => hT1_eq' i (Nat.lt_of_lt_of_eq hi hT1_len))
      exact ⟨hs.1.trans hT1_len, fun i hi => hs.2 i (Nat.lt_of_lt_of_eq hi hT1_len.symm)⟩
    let l1_2 := Nat.min b.lenB len2
    let l1_3 := Nat.min b.lenB len3
    let l1_5 := Nat.min b.lenB len5
    let l1_7 := Nat.min b.lenB len7
    have htr1_2 := htr1 l1_2 (Nat.min_le_left _ _)
    have htr1_3 := htr1 l1_3 (Nat.min_le_left _ _)
    have htr1_5 := htr1 l1_5 (Nat.min_le_left _ _)
    have htr1_7 := htr1 l1_7 (Nat.min_le_left _ _)
    have hlen1_cond (lk : ℕ) : 1 = 1 ∧ Nat.min b.lenB lk = b.lenB ∨ lk ≤ Nat.min b.lenB lk := by
      by_cases hle : b.lenB ≤ lk
      · left; exact ⟨rfl, min_eq_left hle⟩
      · right; exact le_of_eq (min_eq_right (by omega)).symm
    let T2 := runSq27 m.dims m.h (27 * (l1_2 + l1_2) + 16) len2 (truncVec27 l1_2 T1)
    obtain ⟨hT2_len, hT2_raw⟩ := runSq27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 1 l1_2 len2 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.1
      (by
        by_cases hle : b.lenB ≤ len2
        · have hm' : l1_2 = b.lenB := min_eq_left hle; rw [hm']; omega
        · have hm' : l1_2 = len2 := min_eq_right (by omega); rw [hm']; omega)
      (hlen1_cond len2) (truncVec27 l1_2 T1) htr1_2.1 htr1_2.2
      (fun a ha r hr => hc1_27' a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) hc2_27 T2 rfl
    have htr2_3 := truncVec27_sound len2 len3 hlen_ord.2.2.2.2 T2
      (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
      (fun i hi r hr => hc2_27 _ (hbij.1 i (hT2_len ▸ hi)) r hr) (fun i hi => hT2_raw i (hT2_len ▸ hi))
    have htr2_4 := truncVec27_sound len2 len4 (by omega) T2
      (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
      (fun i hi r hr => hc2_27 _ (hbij.1 i (hT2_len ▸ hi)) r hr) (fun i hi => hT2_raw i (hT2_len ▸ hi))
    let T3 := runCyc27 m.dims m.h (27 * (len3 + l1_3) + 16) len3 (truncVec27 len3 T2) (truncVec27 l1_3 T1)
    obtain ⟨hT3_len, hT3_raw⟩ := runCyc27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 2 1 len3 l1_3 len3 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.1 (by omega)
      (Or.inr le_rfl) (hlen1_cond len3) (truncVec27 len3 T2) (truncVec27 l1_3 T1) (by simpa [hT2_len] using htr2_3.1) htr1_3.1
      (fun i hi => htr2_3.2 i (hT2_len ▸ hi)) htr1_3.2
      (fun a ha r hr => hc2_27 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.2.2))
      (fun a ha r hr => hc1_27' a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) hc3_27 T3 rfl
    let T4 := runSq27 m.dims m.h (27 * (len4 + len4) + 16) len4 (truncVec27 len4 T2)
    obtain ⟨hT4_len, hT4_raw⟩ := runSq27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 2 len4 len4 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.1 (by omega)
      (Or.inr le_rfl) (truncVec27 len4 T2) (by simpa [hT2_len] using htr2_4.1) (fun i hi => htr2_4.2 i (hT2_len ▸ hi))
      (fun a ha r hr => hc2_27 a ha r (lt_of_lt_of_le hr (by omega))) hc4_27 T4 rfl
    have htr4_5 := truncVec27_sound len4 len5 hlen_ord.2.2.1 T4
      (fun i r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i) (4 * b.off + r))
      (fun i hi r hr => hc4_27 _ (hbij.1 i (hT4_len ▸ hi)) r hr) (fun i hi => hT4_raw i (hT4_len ▸ hi))
    let T5 := runCyc27 m.dims m.h (27 * (len5 + l1_5) + 16) len5 (truncVec27 len5 T4) (truncVec27 l1_5 T1)
    obtain ⟨hT5_len, hT5_raw⟩ := runCyc27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 4 1 len5 l1_5 len5 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.1 (by omega)
      (Or.inr le_rfl) (hlen1_cond len5) (truncVec27 len5 T4) (truncVec27 l1_5 T1) (by simpa [hT4_len] using htr4_5.1) htr1_5.1
      (fun i hi => htr4_5.2 i (hT4_len ▸ hi)) htr1_5.2
      (fun a ha r hr => hc4_27 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.1))
      (fun a ha r hr => hc1_27' a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) hc5_27 T5 rfl
    have htr3_6 := truncVec27_sound len3 len6 (by omega) T3
      (fun i r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i) (3 * b.off + r))
      (fun i hi r hr => hc3_27 _ (hbij.1 i (hT3_len ▸ hi)) r hr) (fun i hi => hT3_raw i (hT3_len ▸ hi))
    let T6 := runSq27 m.dims m.h (27 * (len6 + len6) + 16) len6 (truncVec27 len6 T3)
    obtain ⟨hT6_len, hT6_raw⟩ := runSq27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 3 len6 len6 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.1 (by omega)
      (Or.inr le_rfl) (truncVec27 len6 T3) (by simpa [hT3_len] using htr3_6.1) (fun i hi => htr3_6.2 i (hT3_len ▸ hi))
      (fun a ha r hr => hc3_27 a ha r (lt_of_lt_of_le hr (by omega))) hc6_27 T6 rfl
    have htr6_7 := truncVec27_sound len6 len7 hlen_ord.1 T6
      (fun i r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i) (6 * b.off + r))
      (fun i hi r hr => hc6_27 _ (hbij.1 i (hT6_len ▸ hi)) r hr) (fun i hi => hT6_raw i (hT6_len ▸ hi))
    let T7 := runCyc27 m.dims m.h (27 * (len7 + l1_7) + 16) len7 (truncVec27 len7 T6) (truncVec27 l1_7 T1)
    obtain ⟨hT7_len, hT7_raw⟩ := runCyc27_sound hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
      m.q 6 1 len7 l1_7 len7 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.2 (by omega)
      (Or.inr le_rfl) (hlen1_cond len7) (truncVec27 len7 T6) (truncVec27 l1_7 T1) (by simpa [hT6_len] using htr6_7.1) htr1_7.1
      (fun i hi => htr6_7.2 i (hT6_len ▸ hi)) htr1_7.2
      (fun a ha r hr => hc6_27 a ha r (lt_of_lt_of_le hr hlen_ord.1))
      (fun a ha r hr => hc1_27' a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) hc7_27 T7 rfl
    have hT2_eq : ∀ i < phiQ, T2.getD i 0 = word (2 ^ 27) len2 (fun r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT2_raw i hi
    have hT3_eq : ∀ i < phiQ, T3.getD i 0 = word (2 ^ 27) len3 (fun r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT3_raw i hi
    have hT4_eq : ∀ i < phiQ, T4.getD i 0 = word (2 ^ 27) len4 (fun r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT4_raw i hi
    have hT5_eq : ∀ i < phiQ, T5.getD i 0 = word (2 ^ 27) len5 (fun r => count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT5_raw i hi
    have hT6_eq : ∀ i < phiQ, T6.getD i 0 = word (2 ^ 27) len6 (fun r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT6_raw i hi
    have hT7_eq : ∀ i < phiQ, T7.getD i 0 = word (2 ^ 27) len7 (fun r => count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r)) := fun i hi => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT7_raw i hi
    have hT1_lt20 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm1 (fun i hi => hT1_eq i (Nat.lt_of_lt_of_eq hi hT1_len)) (fun i hi r hr => by
        have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT1_len)); simpa [Nat.mod_eq_of_lt him.1] using hT1_lt27 i (Nat.lt_of_lt_of_eq hi hT1_len) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT1_len.symm) r hr
    have hT2_lt20 : ∀ i < phiQ, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm2 (fun i hi => hT2_eq i (Nat.lt_of_lt_of_eq hi hT2_len)) (fun i hi r hr => by
        exact hc2_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT2_len.symm) r hr
    have hT3_lt20 : ∀ i < phiQ, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r) < 2 ^ 21 := by
      have hl := lane_lt21_of_word_mask hm3 (fun i hi => hT3_eq i (Nat.lt_of_lt_of_eq hi hT3_len)) (fun i hi r hr => by
        exact hc3_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT3_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT3_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT3_len.symm) r hr
    have hT4_lt20 : ∀ i < phiQ, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm4 (fun i hi => hT4_eq i (Nat.lt_of_lt_of_eq hi hT4_len)) (fun i hi r hr => by
        exact hc4_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT4_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT4_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT4_len.symm) r hr
    have hT5_lt20 : ∀ i < phiQ, ∀ r < len5, count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm5 (fun i hi => hT5_eq i (Nat.lt_of_lt_of_eq hi hT5_len)) (fun i hi r hr => by
        exact hc5_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT5_len.symm) r hr
    have hT6_lt20 : ∀ i < phiQ, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm6 (fun i hi => hT6_eq i (Nat.lt_of_lt_of_eq hi hT6_len)) (fun i hi r hr => by
        exact hc6_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT6_len.symm) r hr
    have hT7_lt20 : ∀ i < phiQ, ∀ r < len7, count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r) < 2 ^ 20 := by
      have hl := lane_lt_of_word_mask hm7 (fun i hi => hT7_eq i (Nat.lt_of_lt_of_eq hi hT7_len)) (fun i hi r hr => by
        exact hc7_27 _ (by rw [Nat.mod_eq_of_lt (mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len))).1]; exact hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len)) r hr)
      intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT7_len.symm) r hr
    let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
    rw [dropN_eq] at hadv
    have hadv_s := advanceRegNat_sound hM_pos hW hdMax9409 dLogList hdLen hdGet 36 0 (dLogList.drop 1)
      RegNat.empty rCur dCur dLogs (by omega) rfl (RegNat.empty_inv _ _)
      (by rw [RegNat.empty_toReg]; exact Reg.empty_correct b.M m.W) hadv
    rcases hadv_s with ⟨rfl, rfl, hinv_36, hcor_36⟩
    let stepS := 3 * m.stride3
    let nSteps := (m.jMax - m.jMin) / stepS
    have hstepS_pos : 0 < stepS := by dsimp [stepS]; omega
    have hjMax : m.jMax = m.jMin + nSteps * stepS := by
      have hdm := Nat.div_add_mod (m.jMax - m.jMin) stepS
      rw [show stepS = 3 * m.stride3 from rfl] at hdm
      rw [hjMod, add_zero, mul_comm] at hdm
      change nSteps * stepS = m.jMax - m.jMin at hdm
      omega
    let tLo := (m.jMin - stepS) / 256 - b.winTileLo
    let tHi := (m.jMax + stepS) / 256
    let tCnt := tHi - (b.winTileLo + tLo) + 1
    let localDrop := (m.jMin - stepS) - 256 * (b.winTileLo + tLo)
    have hwin_aux := win_slice_cov_aux hwin_lo hwin_hi hbd_16k hmS_pos hmS_jMin hjMax hwin_tLo_le hwin_tHi_lt
    dsimp only at hwin_aux
    have hewin_map : ewinTiles = (List.range b.nTilesWin).map fun i =>
        packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) b.loWord (seedPowS (atIndex b.unit 256) (b.winTileLo + i)).1 := by
      rw [hewin]
      unfold buildTileWords
      simp only [fBeq_eq, buildTileWordsAux_spec, List.append_nil]
    have hlocalDrop_lt : localDrop < 256 := localDrop_lt_256 hwin_tLo_le
    have hTile_drop : ∀ k, (b.winTileLo + tLo) + k < b.winTileLo + tLo + tCnt →
        k < (ewinTiles.drop tLo).length ∧
        (ewinTiles.drop tLo).getD k 0 = packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) b.loWord (seedPowS (atIndex b.unit 256) (b.winTileLo + tLo + k)).1 := by
      intro k hk
      have hk_lt_tCnt : k < tCnt := Nat.lt_of_add_lt_add_left hk
      have hk_win : tLo + k < b.nTilesWin := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt_tCnt tLo) hwin_aux.1
      rw [hewin_map, List.length_drop, List.length_map, List.length_range]
      refine ⟨Nat.lt_sub_of_add_lt (by rw [Nat.add_comm]; exact hk_win), ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
        List.getElem?_range hk_win, Option.map_some, Option.getD_some, Nat.add_assoc]
    have hcov_aux : nSteps + 3 = 0 ∨ (b.winTileLo + tLo) + (localDrop + (nSteps + 3 - 1) * stepS) / 256 < b.winTileLo + tLo + tCnt :=
      Or.inr (Nat.add_lt_add_left
        ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by rw [Nat.mul_comm tCnt 256]; exact hwin_aux.2.2.2.1))
        (b.winTileLo + tLo))
    have hes_sp := extractStrideTilesAux_spec hu hm (b.winTileLo + tLo) (b.winTileLo + tLo + tCnt) stepS
      (by rw [Nat.add_assoc]; exact (Nat.add_le_add_left hwin_aux.1 b.winTileLo).trans hwin_aux.2.1)
      (fun t ht1 ht2 => hp t (hwin_aux.2.2.1 t ht1 ht2).1 (hwin_aux.2.2.1 t ht1 ht2).2)
      (nSteps + 3) (b.winTileLo + tLo) localDrop (ewinTiles.drop tLo) le_rfl hlocalDrop_lt hTile_drop hcov_aux
    let esMod := extractStrideTilesAux (Nat.sub (Nat.shiftLeft 1 288) 1) stepS (nSteps + 3) localDrop (ewinTiles.drop tLo)
    have hes_len : esMod.length = nSteps + 3 := hes_sp.1
    have hes_get : ∀ i < nSteps + 3, esMod.getD i 0 =
        fastEdge b.unit (atIndex (atIndex b.unit 256)) (m.jMin - 3 * m.stride3 + i * (3 * m.stride3)) := fun i hi => by
      have hia := hwin_aux.2.2.2.2 i hi
      refine (hes_sp.2 i hi).trans ?_
      rw [Nat.add_assoc]
      exact congrArg _ hia.2
    have hj_tile : ∀ j, m.jMin ≤ j → j ≤ m.jMax → b.b0 ≤ j / 256 ∧ j / 256 < b.b0 + b.nMax := fun j hj1 hj2 =>
      hj_tile_aux hj_b0 hj_nMax hj1 hj2
    have hnSteps_fuel : nSteps + 1 ≤ 2 ^ 20 :=
      hnSteps_fuel_aux hmS_pos hjMin hjMax hjMax_ub hwinLen
    simp only [dropN_eq] at hst_ok hloop
    generalize hst_def : buildRefTreeStride m.stride3 b.M (b.bb - b.M) m.D phiQ (420 * b.M * F * m.wd)
      (F * m.wd) (420 * phiWheel) (420 * F * phiWheel * B0) m.W m.resv m.winBase m.jMin m.jMax m.hiBound
      b.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) 20 0 (nSteps + 1) esMod (0 + 36) (dLogList.drop (0 + 36 + 1)) rCur = st at hst_ok hloop
    exact between_of_s3_sound hM_pos hM_lt hbM hu hm hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_le hbb_gt hbb_eq
      hwb_ge hwb_lt hmBlk_pos hwinLen hmBlk_kB hnCol hlenB_col hwd hW hWeq hw1 hq1 hdiv hphiQ rfl rfl rfl rfl hdMax9409
      hden hep hE0 (by positivity) hD (hbM.trans ((Nat.le_succ b.bb).trans hwb_ge)) hmS_pos hmS_jMin hjMin hjMax hjMax_ub hjLt hj_tile
      m.dims hv_dims m.h m.genVals hh_pos hchkU (mkModS3BCtx b.off b.nCol81 m len7s st)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 rfl rfl rfl rfl rfl (Nat.add_sub_of_le hsh7_le) (Nat.sub_add_cancel hlen7_ge)
      hp2_col ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by decide)) _).trans hp2_col)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hphi_ub
      esMod dLogList hes_len hes_get hdLen hdGet 20 (0 + 36) hnSteps_fuel rCur hinv_36 hcor_36 (Nat.le_of_succ_le hdMax37)
      st hst_def.symm hst_ok (mkModS3BCtx_refLo2 b.off b.nCol81 m len7s st) (mkModS3BCtx_refHi2 b.off b.nCol81 m len7s st)
      T1 T2 T3 T4 T5 T6 T7 hT1_len hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq
      hT1_lt20 hT2_lt20 hT3_lt20 hT4_lt20 hT5_lt20 hT6_lt20 hT7_lt20 hloop


-- ============================================================
-- 21-bit Packed Stage 3B Engine (S3BCtx21 / checkOneRes21 / Zones)
-- ============================================================

theorem sliceWin21_tail_eq (len sh winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 21) (hlen : sh + winLen = len) (t : ℕ) (ht : t = word (2 ^ 21) len f) :
    t >>> (21 * sh) = word (2 ^ 21) winLen (fun i => f (sh + i)) := by
  have hm := sliceWord_eq 21 len sh winLen f hf (by omega)
  rw [← ht] at hm
  have hlt : word (2 ^ 21) winLen (fun i => f (sh + i)) < (2 ^ 21) ^ winLen :=
    word_bound (2 ^ 21) winLen _ (by positivity) (fun i hi => hf (sh + i) (by omega))
  have hdiv : word (2 ^ 21) len f = word (2 ^ 21) sh f + (2 ^ 21) ^ sh * word (2 ^ 21) winLen (fun i => f (sh + i)) := by
    have := word_split (2 ^ 21) sh winLen f; rwa [hlen] at this
  have hlo : word (2 ^ 21) sh f < (2 ^ 21) ^ sh :=
    word_bound (2 ^ 21) sh f (by positivity) (fun i hi => hf i (by omega))
  rw [ht, Nat.shiftRight_eq_div_pow, pow_mul, hdiv, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]


theorem sliceWin21_mid_eq (len sh winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 21) (hlen : sh + winLen ≤ len) (t : ℕ) (ht : t = word (2 ^ 21) len f) :
    Nat.land (t >>> (21 * sh)) ((1 <<< (21 * winLen)) - 1) = word (2 ^ 21) winLen (fun i => f (sh + i)) := by
  rw [ht]; exact sliceWord_eq 21 len sh winLen f hf hlen


theorem sliceWin21_pad0_eq (sh len winLen : ℕ) (f : ℕ → ℕ)
    (hlen : sh + len = winLen) (t : ℕ) (ht : t = word (2 ^ 21) len f) :
    t <<< (21 * sh) = word (2 ^ 21) winLen (fun i => if sh ≤ i then f (i - sh) else 0) := by
  rw [ht, Nat.shiftLeft_eq, mul_comm _ (2 ^ (21 * sh)), ← hlen, word_split (2 ^ 21) sh len, ← pow_mul]
  have hz : word (2 ^ 21) sh (fun i => if sh ≤ i then f (i - sh) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only
    rw [ite_eq_right (by intro h; omega), zero_mul]
  rw [hz, zero_add]
  congr 1; apply word_congr; intro j _
  have hs : sh ≤ sh + j := Nat.le_add_right sh j
  simp [hs]


theorem sliceWin21_pad0_trunc_eq (sh len len' winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 21) (hle : len' ≤ len) (hlen : sh + len' = winLen)
    (t : ℕ) (ht : t = word (2 ^ 21) len f) :
    (Nat.land t ((1 <<< (21 * len')) - 1)) <<< (21 * sh) =
      word (2 ^ 21) winLen (fun i => if sh ≤ i then f (i - sh) else 0) := by
  have htr : Nat.land t ((1 <<< (21 * len')) - 1) = word (2 ^ 21) len' f := by
    rw [ht]
    simpa [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using sliceWord_eq 21 len 0 len' f hf (by omega)
  exact sliceWin21_pad0_eq sh len' winLen f hlen _ htr


structure S3BCtx21 where
  off : ℕ
  winBase : ℕ
  mBlk : ℕ
  pref2 : ℕ
  pref3 : ℕ
  pref4 : ℕ
  pref5 : ℕ
  pref6 : ℕ
  sh7 : ℕ
  oW1 : ℕ
  oWhi1 : ℕ
  mW81 : ℕ
  mW_w1_63 : ℕ
  b29_63 : ℕ
  b32_63 : ℕ
  mWin : ℕ
  mT7s : ℕ
  mPref2 : ℕ
  mPref3 : ℕ
  mPref4 : ℕ
  mPref5 : ℕ
  mPref6 : ℕ
  mCol63 : ℕ
  B63m1 : ℕ
  B63m1Sq : ℕ
  bmsK1_63 : List (ℕ × ℕ)
  wMasks63_81 : List (ℕ × ℕ × ℕ)
  refLo2Sh : ℕ
  refHi2Sh : ℕ


def forceS3BCtx21 (ctx : S3BCtx21) (f : S3BCtx21 → Bool) : Bool :=
  match ctx with
  | ⟨off, winBase, mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
      oW1, oWhi1, mW81, mW_w1_63, b29_63, b32_63, mWin, mT7s,
      mPref2, mPref3, mPref4, mPref5, mPref6, mCol63, B63m1, B63m1Sq,
      bmsK1_63, wMasks63_81, refLo2Sh, refHi2Sh⟩ =>
    @fBeq Bool off fun off =>
    @fBeq Bool winBase fun winBase =>
    @fBeq Bool mBlk fun mBlk =>
    @fBeq Bool pref2 fun pref2 =>
    @fBeq Bool pref3 fun pref3 =>
    @fBeq Bool pref4 fun pref4 =>
    @fBeq Bool pref5 fun pref5 =>
    @fBeq Bool pref6 fun pref6 =>
    @fBeq Bool sh7 fun sh7 =>
    @fBeq Bool oW1 fun oW1 =>
    @fBeq Bool oWhi1 fun oWhi1 =>
    @fBeq Bool mW81 fun mW81 =>
    @fBeq Bool mW_w1_63 fun mW_w1_63 =>
    @fBeq Bool b29_63 fun b29_63 =>
    @fBeq Bool b32_63 fun b32_63 =>
    @fBeq Bool mWin fun mWin =>
    @fBeq Bool mT7s fun mT7s =>
    @fBeq Bool mPref2 fun mPref2 =>
    @fBeq Bool mPref3 fun mPref3 =>
    @fBeq Bool mPref4 fun mPref4 =>
    @fBeq Bool mPref5 fun mPref5 =>
    @fBeq Bool mPref6 fun mPref6 =>
    @fBeq Bool mCol63 fun mCol63 =>
    @fBeq Bool B63m1 fun B63m1 =>
    @fBeq Bool B63m1Sq fun B63m1Sq =>
    @forcePairsStrict Bool bmsK1_63 fun bmsK1_63 =>
    forceTriples wMasks63_81 fun wMasks63_81 =>
    @fBeq Bool refLo2Sh fun refLo2Sh =>
    @fBeq Bool refHi2Sh fun refHi2Sh =>
    f ⟨off, winBase, mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
      oW1, oWhi1, mW81, mW_w1_63, b29_63, b32_63, mWin, mT7s,
      mPref2, mPref3, mPref4, mPref5, mPref6, mCol63, B63m1, B63m1Sq,
      bmsK1_63, wMasks63_81, refLo2Sh, refHi2Sh⟩


theorem forceS3BCtx21_eq (ctx : S3BCtx21) (f : S3BCtx21 → Bool) : forceS3BCtx21 ctx f = f ctx := by
  unfold forceS3BCtx21
  simp only [fBeq_eq, forcePairsStrict_eq, forceTriples_eq]


def mkBlk63Slice (mW b29 sh w2 w3 w4 w5 w6 w7 : ℕ) : ℕ × ℕ :=
  let x2 := Nat.land (if Nat.beq sh 0 then w2 else Nat.shiftRight w2 sh) mW
  let x3 := Nat.land (if Nat.beq sh 0 then w3 else Nat.shiftRight w3 sh) mW
  let x4 := Nat.land (if Nat.beq sh 0 then w4 else Nat.shiftRight w4 sh) mW
  let x5 := Nat.land (if Nat.beq sh 0 then w5 else Nat.shiftRight w5 sh) mW
  let x6 := Nat.land (if Nat.beq sh 0 then w6 else Nat.shiftRight w6 sh) mW
  let x7 := Nat.land (if Nat.beq sh 0 then w7 else Nat.shiftRight w7 sh) mW
  let ev := Nat.add (Nat.add (Nat.mul 6 x2) (Nat.mul 3 x4)) (Nat.mul 2 x6)
  let od := Nat.add (Nat.add (Nat.mul 35 x3) (Nat.mul 21 x5)) (Nat.mul 15 x7)
  let s := Nat.add (Nat.add (Nat.add x2 x3) (Nat.add x4 x5)) (Nat.add x6 x7)
  let a := Nat.sub (Nat.add b29 (Nat.mul 4 od)) (Nat.mul 35 ev)
  (a, s)


def evalOneRes21Branch (isLo : Bool) (ctx : S3BCtx21) (salt pref w2 w3 w4 w5 w6 w7 : ℕ) : ℕ :=
  let (a0, s0) := mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 0 w2 w3 w4 w5 w6 w7
  let (a1, s1) := mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 21 w2 w3 w4 w5 w6 w7
  let (a2, s2) := mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 42 w2 w3 w4 w5 w6 w7
  @fBeq ℕ (Nat.add (Nat.add a0 a1) a2) fun aSum =>
  @fBeq ℕ (Nat.mul 420 (Nat.add (Nat.add s0 s1) s2)) fun s420 =>
  let cSum := if isLo then Nat.sub (Nat.mul 3 ctx.b32_63) s420 else s420
  @fBeq ℕ (Nat.add (Nat.add (Nat.add (Nat.mul ctx.winBase aSum) (Nat.add a1 (Nat.mul 2 a2)))
    cSum) (Nat.mul 3 (bitMulNF salt aSum ctx.bmsK1_63))) fun blk63 =>
  @fBeq ℕ (applyFastWiden ctx.wMasks63_81 blk63) fun blk81 =>
  Nat.add (Nat.mul ctx.oW1 pref) (Nat.land (Nat.mul blk81 ctx.oW1) ctx.mW81)


def checkOneRes21Core (ctx : S3BCtx21) (salt prefLo prefHi
    w2u w3s w4u w5s w6u w7s w2s w3u w4s w5u w6s w7u : ℕ) : Bool :=
  @fBeq Bool (evalOneRes21Branch true ctx salt prefLo w2u w3s w4u w5s w6u w7s) fun vLo2 =>
  @fBeq Bool (evalOneRes21Branch false ctx salt prefHi w2s w3u w4s w5u w6s w7u) fun vHi2 =>
  let aSalt := Nat.mul 3 (Nat.sub B_A (Nat.mul 101 salt))
  let kLo := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt)
    (Nat.mul 3 (Nat.sub B_C (Nat.mul 2520 salt)))) (Nat.mul 3 salt)
  let kHi := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt)
    (Nat.mul 3 (Nat.mul 2520 salt))) (Nat.mul 3 salt)
  allLeW ctx.oWhi1 (Nat.add ctx.refLo2Sh (Nat.mul ctx.oW1 kLo)) vLo2 &&
  allLeW ctx.oWhi1 vHi2 (Nat.add ctx.refHi2Sh (Nat.mul ctx.oW1 kHi))


def checkOneRes21Win (ctx : S3BCtx21) (salt prefLo prefHi t2 t3 t4 t5 t6 t7 : ℕ) : Bool :=
  let s3 := Nat.add (Nat.add salt (Nat.shiftLeft salt 21)) (Nat.shiftLeft salt 42)
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t2 (Nat.mul 21 ctx.pref2)) 63)) fun w2u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t2 (Nat.mul 21 (Nat.sub ctx.pref2 2))) ctx.mWin) 63)) fun w2s =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t3 (Nat.mul 21 ctx.pref3)) 63)) fun w3u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t3 (Nat.mul 21 (Nat.sub ctx.pref3 3))) ctx.mWin) 63)) fun w3s =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t4 (Nat.mul 21 ctx.pref4)) 63)) fun w4u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t4 (Nat.mul 21 (Nat.sub ctx.pref4 4))) ctx.mWin) 63)) fun w4s =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t5 (Nat.mul 21 ctx.pref5)) 63)) fun w5u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t5 (Nat.mul 21 (Nat.sub ctx.pref5 5))) ctx.mWin) 63)) fun w5s =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t6 (Nat.mul 21 ctx.pref6)) 63)) fun w6u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t6 (Nat.mul 21 (Nat.sub ctx.pref6 6))) ctx.mWin) 63)) fun w6s =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft t7 (Nat.add 63 (Nat.mul 21 ctx.sh7)))) fun w7u =>
  @fBeq Bool (Nat.add s3 (Nat.shiftLeft (Nat.land t7 ctx.mT7s) (Nat.add 63 (Nat.mul 21 (Nat.add ctx.sh7 7))))) fun w7s =>
  checkOneRes21Core ctx salt prefLo prefHi w2u w3s w4u w5s w6u w7s w2s w3u w4s w5u w6s w7u


def checkOneRes21 (ctx : S3BCtx21) (salt t1 t2 t3 t4 t5 t6 t7 : ℕ) : Bool :=
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq t1) fun p1 q1 =>
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t2 ctx.mPref2)) fun p2 q2 =>
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t3 ctx.mPref3)) fun p3 q3 =>
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t4 ctx.mPref4)) fun p4 q4 =>
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t5 ctx.mPref5)) fun p5 q5 =>
  forcePair (foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t6 ctx.mPref6)) fun p6 q6 =>
  let Q1 := Nat.add (Nat.mul ctx.off p1) q1
  let Q2 := Nat.add (Nat.mul (Nat.mul 2 ctx.off) p2) q2
  let Q3 := Nat.add (Nat.mul (Nat.mul 3 ctx.off) p3) q3
  let Q4 := Nat.add (Nat.mul (Nat.mul 4 ctx.off) p4) q4
  let Q5 := Nat.add (Nat.mul (Nat.mul 5 ctx.off) p5) q5
  let Q6 := Nat.add (Nat.mul (Nat.mul 6 ctx.off) p6) q6
  let U1_p := Nat.add Q1 p1
  let U2_p := Nat.add Q2 (Nat.mul 2 p2)
  let U3_p := Nat.add Q3 (Nat.mul 3 p3)
  let U4_p := Nat.add Q4 (Nat.mul 4 p4)
  let U5_p := Nat.add Q5 (Nat.mul 5 p5)
  let U6_p := Nat.add Q6 (Nat.mul 6 p6)
  let L2_p := Nat.sub Q2 (tailQ21 (Nat.sub ctx.winBase 2) 2 (Nat.shiftRight t2 (Nat.mul 21 (Nat.sub ctx.pref2 2))))
  let L3_p := Nat.sub Q3 (tailQ21 (Nat.sub ctx.winBase 3) 3 (Nat.shiftRight t3 (Nat.mul 21 (Nat.sub ctx.pref3 3))))
  let L4_p := Nat.sub Q4 (tailQ21 (Nat.sub ctx.winBase 4) 4 (Nat.shiftRight t4 (Nat.mul 21 (Nat.sub ctx.pref4 4))))
  let L5_p := Nat.sub Q5 (tailQ21 (Nat.sub ctx.winBase 5) 5 (Nat.shiftRight t5 (Nat.mul 21 (Nat.sub ctx.pref5 5))))
  let L6_p := Nat.sub Q6 (tailQ21 (Nat.sub ctx.winBase 6) 6 (Nat.shiftRight t6 (Nat.mul 21 (Nat.sub ctx.pref6 6))))
  let posPrefLo := Nat.add (Nat.add B_ref (Nat.mul 420 Q1)) (Nat.add (Nat.mul 140 L3_p) (Nat.mul 84 L5_p))
  let negPrefLo := Nat.add (Nat.mul 210 U2_p) (Nat.add (Nat.mul 105 U4_p) (Nat.mul 70 U6_p))
  let posPrefHi := Nat.add (Nat.add B_ref (Nat.mul 420 U1_p)) (Nat.add (Nat.mul 140 U3_p) (Nat.mul 84 U5_p))
  let negPrefHi := Nat.add (Nat.mul 210 L2_p) (Nat.add (Nat.mul 105 L4_p) (Nat.mul 70 L6_p))
  if !(Nat.ble negPrefLo posPrefLo && Nat.ble negPrefHi posPrefHi) then false
  else
  @fBeq Bool (Nat.sub posPrefLo negPrefLo) fun prefLo =>
  @fBeq Bool (Nat.sub posPrefHi negPrefHi) fun prefHi =>
  if !(Nat.blt prefLo (Nat.shiftLeft 1 72) && Nat.blt prefHi (Nat.shiftLeft 1 72)) then false
  else
  checkOneRes21Win ctx salt prefLo prefHi t2 t3 t4 t5 t6 t7


theorem checkOneRes21_sumLo_Z (winBase u : ℕ) (hw12 : 12 ≤ winBase)
    (w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn : ℕ → ℕ)
    (bw2u : ∀ t ≤ u, w2uFn t < 2 ^ 20) (bw3s : ∀ t ≤ u, w3sFn t < 2 ^ 21)
    (bw4u : ∀ t ≤ u, w4uFn t < 2 ^ 21) (bw5s : ∀ t ≤ u, w5sFn t < 2 ^ 20)
    (bw6u : ∀ t ≤ u, w6uFn t < 2 ^ 20) (bw7s : ∀ t ≤ u, w7sFn t < 2 ^ 20) :
    ((∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℕ) : ℤ) =
      (B_winLo winBase u : ℤ) +
      (140 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 3 : ℕ) : ℤ) * (w3sFn t : ℤ))) +
       84 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 5 : ℕ) : ℤ) * (w5sFn t : ℤ))) +
       60 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ))) -
       210 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 2 : ℕ) : ℤ) * (w2uFn t : ℤ))) -
       105 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 4 : ℕ) : ℤ) * (w4uFn t : ℤ))) -
       70 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 6 : ℕ) : ℤ) * (w6uFn t : ℤ)))) := by
  have hpt : ∀ t ∈ Finset.range (u + 1),
      (win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
      (((winBase + t : ℕ) : ℤ) * (B_A : ℤ) + (B_C : ℤ)) +
      (140 * (((winBase + t - 3 : ℕ) : ℤ) * (w3sFn t : ℤ)) +
       84 * (((winBase + t - 5 : ℕ) : ℤ) * (w5sFn t : ℤ)) +
       60 * (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ)) -
       210 * (((winBase + t + 2 : ℕ) : ℤ) * (w2uFn t : ℤ)) -
       105 * (((winBase + t + 4 : ℕ) : ℤ) * (w4uFn t : ℤ)) -
       70 * (((winBase + t + 6 : ℕ) : ℤ) * (w6uFn t : ℤ))) := fun t ht => by
    have ht_le : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := bw2u t ht_le; have h2 := bw3s t ht_le; have h3 := bw4u t ht_le
    have h4 := bw5s t ht_le; have h5 := bw6u t ht_le; have h6 := bw7s t ht_le
    have hBA : B_A = 2 ^ 29 := by decide
    have hBC : B_C = 2 ^ 32 := by decide
    have ha_eq : (win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        (B_A : ℤ) + 4 * (35 * (w3sFn t : ℤ) + 21 * (w5sFn t : ℤ) + 15 * (w7sFn t : ℤ)) -
        35 * (6 * (w2uFn t : ℤ) + 3 * (w4uFn t : ℤ) + 2 * (w6uFn t : ℤ)) := by
      dsimp [win_aFn, win_odFn, win_evFn]; rw [hBA]; omega
    have hc_eq : (win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        (B_C : ℤ) - 420 * ((w2uFn t : ℤ) + (w3sFn t : ℤ) + (w4uFn t : ℤ) + (w5sFn t : ℤ) + (w6uFn t : ℤ) + (w7sFn t : ℤ)) := by
      dsimp [win_cLoFn, win_sFn]; rw [hBC]; omega
    have hs := lo_step_Z ((winBase + t : ℕ) : ℤ) (w2uFn t) (w3sFn t) (w4uFn t) (w5sFn t) (w6uFn t) (w7sFn t) _ _ ha_eq hc_eq
    have hterm : (win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        ((winBase + t : ℕ) : ℤ) * (win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) +
        (win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) := by
      dsimp [win_sLoTerm]
    rw [hterm, hs]
    have hsub3 : ((winBase + t - 3 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 3 := by omega
    have hsub5 : ((winBase + t - 5 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 5 := by omega
    have hsub7 : ((winBase + t - 7 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 7 := by omega
    have hadd2 : ((winBase + t + 2 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 2 := by omega
    have hadd4 : ((winBase + t + 4 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 4 := by omega
    have hadd6 : ((winBase + t + 6 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 6 := by omega
    rw [hsub3, hsub5, hsub7, hadd2, hadd4, hadd6]
  rw [Nat.cast_sum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← winSum_B_lo winBase u,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]


theorem checkOneRes21_sumHi_Z (winBase u : ℕ) (hw12 : 12 ≤ winBase)
    (w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn : ℕ → ℕ)
    (bw2s : ∀ t ≤ u, w2sFn t < 2 ^ 20) (bw3u : ∀ t ≤ u, w3uFn t < 2 ^ 21)
    (bw4s : ∀ t ≤ u, w4sFn t < 2 ^ 21) (bw5u : ∀ t ≤ u, w5uFn t < 2 ^ 20)
    (bw6s : ∀ t ≤ u, w6sFn t < 2 ^ 20) (bw7u : ∀ t ≤ u, w7uFn t < 2 ^ 20) :
    ((∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℕ) : ℤ) =
      (B_winHi winBase u : ℤ) +
      (140 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 3 : ℕ) : ℤ) * (w3uFn t : ℤ))) +
       84 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 5 : ℕ) : ℤ) * (w5uFn t : ℤ))) +
       60 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ))) -
       210 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 2 : ℕ) : ℤ) * (w2sFn t : ℤ))) -
       105 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 4 : ℕ) : ℤ) * (w4sFn t : ℤ))) -
       70 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 6 : ℕ) : ℤ) * (w6sFn t : ℤ)))) := by
  have hpt : ∀ t ∈ Finset.range (u + 1),
      (win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
      (((winBase + t : ℕ) : ℤ) * (B_A : ℤ)) +
      (140 * (((winBase + t + 3 : ℕ) : ℤ) * (w3uFn t : ℤ)) +
       84 * (((winBase + t + 5 : ℕ) : ℤ) * (w5uFn t : ℤ)) +
       60 * (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ)) -
       210 * (((winBase + t - 2 : ℕ) : ℤ) * (w2sFn t : ℤ)) -
       105 * (((winBase + t - 4 : ℕ) : ℤ) * (w4sFn t : ℤ)) -
       70 * (((winBase + t - 6 : ℕ) : ℤ) * (w6sFn t : ℤ))) := fun t ht => by
    have ht_le : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := bw2s t ht_le; have h2 := bw3u t ht_le; have h3 := bw4s t ht_le
    have h4 := bw5u t ht_le; have h5 := bw6s t ht_le; have h6 := bw7u t ht_le
    have hBA : B_A = 2 ^ 29 := by decide
    have ha_eq : (win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        (B_A : ℤ) + 4 * (35 * (w3uFn t : ℤ) + 21 * (w5uFn t : ℤ) + 15 * (w7uFn t : ℤ)) -
        35 * (6 * (w2sFn t : ℤ) + 3 * (w4sFn t : ℤ) + 2 * (w6sFn t : ℤ)) := by
      dsimp [win_aFn, win_odFn, win_evFn]; rw [hBA]; omega
    have hc_eq : (win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        420 * ((w2sFn t : ℤ) + (w3uFn t : ℤ) + (w4sFn t : ℤ) + (w5uFn t : ℤ) + (w6sFn t : ℤ) + (w7uFn t : ℤ)) := by
      dsimp [win_cHiFn, win_sFn]
    have hs := hi_step_Z ((winBase + t : ℕ) : ℤ) (w2sFn t) (w3uFn t) (w4sFn t) (w5uFn t) (w6sFn t) (w7uFn t) _ _ ha_eq hc_eq
    have hterm : (win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        ((winBase + t : ℕ) : ℤ) * (win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) +
        (win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) := by
      dsimp [win_sHiTerm]
    rw [hterm, hs]
    have hsub2 : ((winBase + t - 2 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 2 := by omega
    have hsub4 : ((winBase + t - 4 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 4 := by omega
    have hsub6 : ((winBase + t - 6 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 6 := by omega
    have hadd3 : ((winBase + t + 3 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 3 := by omega
    have hadd5 : ((winBase + t + 5 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 5 := by omega
    have hadd7 : ((winBase + t + 7 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 7 := by omega
    rw [hsub2, hsub4, hsub6, hadd3, hadd5, hadd7]
  rw [Nat.cast_sum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← winSum_B_hi winBase u,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end Bmor10797aEngine
end
