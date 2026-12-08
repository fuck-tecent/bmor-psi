import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineB

namespace MidZoneStreamCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedCertCoreProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds MidZoneNatLib
open scoped Classical
private theorem exp_rat_le_of_mul_expUB {step16 mult eNum eDen : ℕ}
    (hEd : 0 < eDen) (hchk : eNum * expUB64 (mult * step16) ≤ eDen * S12) :
    (eNum : ℝ) / (eDen : ℝ) ≤ Real.exp (((mult * step16 : ℕ) : ℝ) / 64) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hEdR : (0 : ℝ) < (eDen : ℝ) := by exact_mod_cast hEd
  have h1 : ((eNum : ℝ) / (eDen : ℝ)) * ((expUB64 (mult * step16) : ℝ) / (S12 : ℝ)) ≤ 1 := by
    rw [div_mul_div_comm, div_le_one (mul_pos hEdR hS12)]
    exact_mod_cast hchk
  have he := expUB64_sound (mult * step16)
  have h2 : ((eNum : ℝ) / (eDen : ℝ)) * Real.exp (-((mult * step16 : ℕ) : ℝ) / 64) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans h1
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h2
  exact h2
private theorem go_gap_spec {cfg : RegimeStreamCert} {segs : List BinSeg}
    {ms : List (SwarGapSpec × List GapQuery)}
    (hgo : buildGapSteps.go cfg segs = some ms) :
    ∃ hlen : ms.length = segs.length,
    ∀ i (hi : i < segs.length),
      segToGapSpec cfg.rCap (segs[i]'hi) = some (ms[i]'(hlen ▸ hi)).1 ∧
      (ms[i]'(hlen ▸ hi)).2 =
        if (segs[i]'hi).kB == (segs[i]'hi).j * cfg.step16 then findGapQs cfg.snaps (segs[i]'hi).j else [] := by
  induction segs generalizing ms with
  | nil =>
    unfold buildGapSteps.go at hgo
    have := (Option.some.inj hgo).symm; subst this
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons s rest ih =>
    unfold buildGapSteps.go at hgo
    cases h1 : segToGapSpec cfg.rCap s with
    | none => simp [h1] at hgo
    | some sp =>
      cases h2 : buildGapSteps.go cfg rest with
      | none => simp [h1, h2] at hgo
      | some tl =>
        simp only [h1, h2] at hgo
        have hms := (Option.some.inj hgo).symm; subst hms
        obtain ⟨hlen, hall⟩ := ih h2
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨by simpa using h1, rfl⟩
        | succ i' => simpa using hall i' (by simp at hi; omega)
private theorem go_md_spec_m0 {cfg : RegimeStreamCert} {segs : List BinSeg}
    {ms : List (SwarMDSpec × List MDQuery)}
    (hgo : buildM0Steps.go cfg segs = some ms) :
    ∃ hlen : ms.length = segs.length,
    ∀ i (hi : i < segs.length),
      segToM0Spec cfg.step16 cfg.rCap (segs[i]'hi) = some (ms[i]'(hlen ▸ hi)).1 ∧
      (ms[i]'(hlen ▸ hi)).2 =
        if (segs[i]'hi).kB == (segs[i]'hi).j * cfg.step16 then findM0Qs cfg.snaps (segs[i]'hi).j else [] := by
  induction segs generalizing ms with
  | nil =>
    unfold buildM0Steps.go at hgo
    have := (Option.some.inj hgo).symm; subst this
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons s rest ih =>
    unfold buildM0Steps.go at hgo
    cases h1 : segToM0Spec cfg.step16 cfg.rCap s with
    | none => simp [h1] at hgo
    | some sp =>
      cases h2 : buildM0Steps.go cfg rest with
      | none => simp [h1, h2] at hgo
      | some tl =>
        simp only [h1, h2] at hgo
        have hms := (Option.some.inj hgo).symm; subst hms
        obtain ⟨hlen, hall⟩ := ih h2
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨by simpa using h1, rfl⟩
        | succ i' => simpa using hall i' (by simp at hi; omega)
private theorem go_md_spec_m1 {cfg : RegimeStreamCert} {segs : List BinSeg}
    {ms : List (SwarMDSpec × List MDQuery)}
    (hgo : buildM1Steps.go cfg segs = some ms) :
    ∃ hlen : ms.length = segs.length,
    ∀ i (hi : i < segs.length),
      segToM1Spec cfg.step16 cfg.rCap (segs[i]'hi) = some (ms[i]'(hlen ▸ hi)).1 ∧
      (ms[i]'(hlen ▸ hi)).2 =
        if (segs[i]'hi).kB == (segs[i]'hi).j * cfg.step16 then findM1Qs cfg.snaps (segs[i]'hi).j else [] := by
  induction segs generalizing ms with
  | nil =>
    unfold buildM1Steps.go at hgo
    have := (Option.some.inj hgo).symm; subst this
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons s rest ih =>
    unfold buildM1Steps.go at hgo
    cases h1 : segToM1Spec cfg.step16 cfg.rCap s with
    | none => simp [h1] at hgo
    | some sp =>
      cases h2 : buildM1Steps.go cfg rest with
      | none => simp [h1, h2] at hgo
      | some tl =>
        simp only [h1, h2] at hgo
        have hms := (Option.some.inj hgo).symm; subst hms
        obtain ⟨hlen, hall⟩ := ih h2
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨by simpa using h1, rfl⟩
        | succ i' => simpa using hall i' (by simp at hi; omega)
private theorem segToGapSpec_j {rCap : ℕ} {s : BinSeg} {sp : SwarGapSpec}
    (h : segToGapSpec rCap s = some sp) : sp.j = s.j := by
  unfold segToGapSpec at h
  cases hdu : segDensityUB12 s with
  | none => simp [hdu] at h
  | some b =>
    simp only [hdu] at h
    split_ifs at h <;> (rw [← Option.some.inj h]; rfl)
private theorem segToM0Spec_j {step16 rCap : ℕ} {s : BinSeg} {sp : SwarMDSpec}
    (h : segToM0Spec step16 rCap s = some sp) : sp.j = s.j := by
  unfold segToM0Spec at h; dsimp only at h
  cases hbm : s.isBitmap <;> simp only [hbm, Bool.false_eq_true, ↓reduceIte, snMO_eq] at h
  · split_ifs at h
    rw [← Option.some.inj h]; rfl
  · cases hc : bitmapCard s.kA s.kB with
    | none => simp [hc] at h
    | some C =>
      simp only [hc, snMO_eq] at h
      split_ifs at h
      rw [← Option.some.inj h]; rfl
private theorem segToM1Spec_j {step16 rCap : ℕ} {s : BinSeg} {sp : SwarMDSpec}
    (h : segToM1Spec step16 rCap s = some sp) : sp.j = s.j := by
  unfold segToM1Spec at h; dsimp only at h
  cases hbm : s.isBitmap <;> simp only [hbm, Bool.false_eq_true, ↓reduceIte, snMO_eq] at h
  · split_ifs at h
    rw [← Option.some.inj h]; rfl
  · cases hdu : bitmapDensityUB12 s.kA s.kB with
    | none => simp [hdu] at h
    | some b =>
      cases hc : bitmapCard s.kA s.kB with
      | none => simp [hdu, hc] at h
      | some C =>
        simp only [hdu, hc, snMO_eq] at h
        split_ifs at h
        rw [← Option.some.inj h]; rfl
private theorem list_pairwise_lt_reverse_of_gt {xs : List ℕ} (h : xs.Pairwise (· > ·)) :
    xs.reverse.Pairwise (· < ·) := by
  rwa [List.pairwise_reverse]
private theorem single_mono_le {step16 : ℕ} {ps : List ℕ}
    (hlt : ps.Pairwise (· < ·)) (hpos : ∀ p ∈ ps, 0 < p)
    (hdeg : ∀ p ∈ ps, exactDeg step16 p = findSingleDeg step16 p)
    {i : ℕ} (hi : i < ps.length) :
    (if i = 0 then 0 else findSingleDeg step16 (ps[i - 1]'(by omega))) ≤ findSingleDeg step16 (ps[i]'hi) := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · rw [ite_eq_right hi0]
    have hlt_elem : ps[i - 1]'(by omega) < ps[i]'hi :=
      List.pairwise_iff_getElem.mp hlt (i - 1) i (by omega) hi (by omega)
    rw [← hdeg _ (List.getElem_mem (by omega)), ← hdeg _ (List.getElem_mem hi)]
    exact exactDeg_mono (hpos _ (List.getElem_mem (by omega))) hlt_elem.le
private theorem regime_gap_part (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hstep : 0 < cfg.step16) (hk72 : 72 ≤ cfg.jSeed * cfg.step16) (hk272 : cfg.jSeed * cfg.step16 ≤ 272)
    (hz1368 : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) ≤ 1368)
    (hjm : cfg.jSeed < cfg.jMax) (hrc2 : 2 ≤ cfg.rCap)
    (hcap_all : cfg.jMax * cfg.step16 ≤ 2 ^ 25 * 72)
    (hlimG1 : 32 ≤ cfg.limG) (hlimG2 : cfg.limG ≤ 64) (hKg : cfg.K_gap < 4096)
    (hsingleDeg : ∀ p ∈ (fastSievePrimes (SmallArithmetic.gridCut (cfg.jSeed * cfg.step16))).reverse,
      exactDeg cfg.step16 p = findSingleDeg cfg.step16 p)
    (hnd : (cfg.snaps.map (·.jz)).Nodup)
    (hsn_ok : ∀ sn ∈ cfg.snaps, cfg.jSeed < sn.jz ∧ sn.jz ≤ cfg.jMax ∧
      ∀ q ∈ sn.gapQs, q.k ≤ cfg.K_gap ∧ (q.u = true ∨ sn.jz ≤ q.k))
    (hgap : checkGapStreamCert cfg = true) :
    ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.gapQs,
      gapColumn (exactDeg cfg.step16) primeDensity q.k (sievePrimes (CellSpec.cut (sn.jz * cfg.step16))) (some (q.u, 0)) ≤
        ((q.limG : ℝ) / (S : ℝ)) * CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) := by
  unfold checkGapStreamCert buildGapSteps at hgap; dsimp only at hgap
  generalize hzSeed_def : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) = zSeed at hz1368 hsingleDeg hgap
  have hcutSeed : CellSpec.cut (cfg.jSeed * cfg.step16) = zSeed :=
    (SmallArithmetic.gridCut_eq (by change 72 ≤ cfg.jSeed * cfg.step16; omega) (by change cfg.jSeed * cfg.step16 ≤ 272; omega)).trans hzSeed_def
  have hz90 : 90 ≤ zSeed := by
    rw [← hcutSeed]
    have hm : CellSpec.cut 72 ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
    rw [cut_72_eq] at hm; omega
  set singlePs := (fastSievePrimes zSeed).reverse
  obtain ⟨hseg_v0, hseg_c0⟩ := buildBinSegs_valid hstep hk72 hk272 hjm.le
  have hseg_end0 : ∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
      ∃ (m : ℕ) (hm : m < (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax).length),
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).j = j ∧
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).kB = j * cfg.step16 :=
    fun _ h1 h2 => buildBinSegs_exists_end hstep h1 h2
  suffices hbody : ∀ (segs : List BinSeg),
      (match
        match buildGapSteps.go cfg segs with
        | some multiSteps => some (singlePs.map (fun p => (mkSingleGapSpec cfg.step16 p, ([] : List GapQuery))) ++ multiSteps)
        | none => none with
      | some steps => runGapStream (mkSwarGapMasks cfg.K_gap cfg.limG) steps 0 0
      | none => false) = true →
      (∀ s ∈ segs, 0 < s.j ∧ s.j ≤ cfg.jMax ∧ (s.j - 1) * cfg.step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * cfg.step16 ∧
        (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) →
      (∀ i (hi : i < segs.length),
        (if i = 0 then cfg.jSeed * cfg.step16 else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
        (if i = 0 then cfg.jSeed else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j) →
      (∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
        ∃ (m : ℕ) (hm : m < segs.length), (segs[m]'hm).j = j ∧ (segs[m]'hm).kB = j * cfg.step16) →
      ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.gapQs,
        gapColumn (exactDeg cfg.step16) primeDensity q.k (sievePrimes (CellSpec.cut (sn.jz * cfg.step16))) (some (q.u, 0)) ≤
          ((q.limG : ℝ) / (S : ℝ)) * CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) from
    hbody (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax) hgap hseg_v0 hseg_c0 hseg_end0
  clear hgap hseg_v0 hseg_c0 hseg_end0
  intro segs hgap hseg_v hseg_c hseg_end
  cases hgo : buildGapSteps.go cfg segs with
  | none => simp [hgo] at hgap
  | some multiSteps =>
    simp only [hgo] at hgap
    obtain ⟨hmlen, hmall⟩ := go_gap_spec hgo
    set singleSteps := singlePs.map fun p => (mkSingleGapSpec cfg.step16 p, ([] : List GapQuery))
    set singleBins := singlePs.map fun p => [p]
    set multiBins := segs.map fun s => primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)
    have hlen_ss : singleSteps.length = singlePs.length := List.length_map _
    have hlen_sb : singleBins.length = singlePs.length := List.length_map _
    have hlen_mb : multiBins.length = segs.length := List.length_map _
    have hfast := sievePrimes_eq_fast hz1368
    have hps_lt : singlePs.Pairwise (· < ·) := by
      dsimp only [singlePs]; rw [← hfast]; exact list_pairwise_lt_reverse_of_gt (sievePrimes_pairwise_gt zSeed)
    have hps_mem : ∀ p ∈ singlePs, 3 ≤ p ∧ p ≤ zSeed := fun p hp => by
      dsimp only [singlePs] at hp; rw [List.mem_reverse, ← hfast] at hp
      have := (mem_sievePrimes.mp hp).1; omega
    have hM := mkSwarGapMasks_valid hlimG1 hlimG2 (by omega : cfg.K_gap < 2 ^ 12)
    have hlen_all : (singleSteps ++ multiSteps).length = (singleBins ++ multiBins).length := by
      simp [hlen_ss, hlen_sb, hlen_mb, hmlen]
    have hbins_ok : ∀ i (hi : i < (singleSteps ++ multiSteps).length),
        (if i = 0 then 0 else ((singleSteps ++ multiSteps)[i - 1]'(by omega)).1.j) ≤
          ((singleSteps ++ multiSteps)[i]'hi).1.j ∧
        GapBinSound (exactDeg cfg.step16) primeDensityPos cfg.K_gap
          ((singleSteps ++ multiSteps)[i]'hi).1 ((singleBins ++ multiBins)[i]'(by omega)) := by
      intro i hi
      by_cases hlt : i < singleSteps.length
      · have hlt_p : i < singlePs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = (mkSingleGapSpec cfg.step16 (singlePs[i]'hlt_p), []) := by
          rw [List.getElem_append_left hlt]; simp [singleSteps]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) = [singlePs[i]'hlt_p] := by
          rw [List.getElem_append_left (by omega : i < singleBins.length)]; simp [singleBins]
        rw [hi_eq, hb_eq]
        constructor
        · by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
            simpa [singleSteps, mkSingleGapSpec, hi0] using
              single_mono_le hps_lt (fun p hp => by have := (hps_mem p hp).1; omega) hsingleDeg hlt_p
        · have hp3 := (hps_mem _ (List.getElem_mem hlt_p)).1
          refine gapBinSound_congr_g (fun q hq => ?_)
            (mkSingleGapSpec_sound hp3 (hsingleDeg _ (List.getElem_mem hlt_p)))
          rw [List.mem_singleton.mp hq]; unfold primeDensityPos; rw [ite_eq_left (by omega)]
      · set m := i - singleSteps.length
        have hlen_cat : (singleSteps ++ multiSteps).length = singleSteps.length + multiSteps.length := List.length_append
        have hm_lt : m < segs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = multiSteps[m]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) =
            primeBinList (CellSpec.cut (segs[m]'hm_lt).kA) (CellSpec.cut (segs[m]'hm_lt).kB) := by
          rw [List.getElem_append_right (by omega : singleBins.length ≤ i)]
          have hidx : i - singleBins.length = m := by omega
          simp only [hidx, multiBins, List.getElem_map]
        have hm_spec := (hmall m hm_lt).1
        have hsp_j : (multiSteps[m]'(by omega)).1.j = (segs[m]'hm_lt).j := segToGapSpec_j hm_spec
        rw [hi_eq, hb_eq]
        constructor
        · rw [hsp_j]
          by_cases hm0 : m = 0
          · have hseg0 := (hseg_c 0 (by omega)).2
            simp only [↓reduceIte] at hseg0
            by_cases hi0 : i = 0
            · subst hi0; simp
            · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
              have hp_lt : i - 1 < singlePs.length := by omega
              simp only [singleSteps, List.getElem_map, mkSingleGapSpec]
              rw [← hsingleDeg _ (List.getElem_mem hp_lt)]
              have hple : singlePs[i - 1]'hp_lt ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
                rw [hcutSeed]; exact (hps_mem _ (List.getElem_mem hp_lt)).2
              exact (exactDeg_le_of_le_cut hstep (by have := (hps_mem _ (List.getElem_mem hp_lt)).1; omega) hple).trans
                (by simpa [hm0] using hseg0)
          · rw [ite_eq_right (by omega : i ≠ 0), List.getElem_append_right (by omega : singleSteps.length ≤ i - 1)]
            have hm1_eq : i - 1 - singleSteps.length = m - 1 := by omega
            have hprev_j : (multiSteps[m - 1]'(by omega)).1.j = (segs[m - 1]'(by omega)).j :=
              segToGapSpec_j (hmall (m - 1) (by omega)).1
            simp only [hm1_eq, hprev_j]
            have hc := (hseg_c m hm_lt).2
            rw [ite_eq_right hm0] at hc; exact hc
        · have hv := hseg_v _ (List.getElem_mem hm_lt)
          have hka72 : 72 ≤ (segs[m]'hm_lt).kA := by
            cases hbm : (segs[m]'hm_lt).isBitmap <;> simp [hbm] at hv <;> omega
          have hkb_le : (segs[m]'hm_lt).kB ≤ cfg.jMax * cfg.step16 :=
            hv.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hv.2.1)
          exact segToGapSpec_sound H hstep hrc2 ⟨hv.1, hv.2.2⟩ (by nlinarith) hm_spec
    have hrun := runGapStream_sound hM primeDensityPos_nonneg (singleSteps ++ multiSteps) (singleBins ++ multiBins)
      [] 0 0 0 hlen_all hbins_ok (initGapState_valid _ _) hgap
    intro sn hsn q hq
    obtain ⟨hj1, hj2, hqs_ok⟩ := hsn_ok sn hsn
    obtain ⟨hqk, hqu⟩ := hqs_ok q hq
    obtain ⟨m, hm_lt, hmj, hmkB⟩ := hseg_end sn.jz hj1 hj2
    have hi_lt : singleSteps.length + m < (singleSteps ++ multiSteps).length := by
      simp [hmlen]; omega
    have hq_mem : q ∈ ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [(hmall m hm_lt).2, hmj, hmkB, beq_self_eq_true, ite_eq_left rfl]
      unfold findGapQs
      rw [find_snap_of_nodup hnd hsn]
      exact hq
    have hsp_j : ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).1.j = sn.jz := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact (segToGapSpec_j (hmall m hm_lt).1).trans hmj
    have hres := hrun (singleSteps.length + m) hi_lt q hq_mem hqk (fun hqf => by
      rw [hsp_j]
      rcases hqu with hc | hle
      · exact absurd (hqf.symm.trans hc) (by decide)
      · exact hle)
    dsimp only at hres
    have hps_eq : prefixBins [] (singleBins ++ multiBins) (singleSteps.length + m) =
        sievePrimes (CellSpec.cut (sn.jz * cfg.step16)) := by
      have hlen_s : singleSteps.length = singleBins.length := by omega
      rw [hlen_s, prefixBins_append, List.append_nil, reverse_flatten_map_singleton]
      have hrev : singlePs.reverse = sievePrimes zSeed := by
        dsimp only [singlePs]; rw [List.reverse_reverse, hfast]
      rw [hrev]
      have h1 := (prefixBins_segs_19 zSeed (by omega) segs (cfg.jSeed * cfg.step16) hcutSeed
        (fun s hs => (hseg_v s hs).2.2.2.1) (fun k hk => (hseg_c k hk).1) m hm_lt).1
      simpa only [multiBins, hmkB] using h1
    have hcongr_fin : ∀ p ∈ sievePrimes (CellSpec.cut (sn.jz * cfg.step16)), primeDensityPos p = primeDensity p := fun p hp => by
      have := (mem_sievePrimes.mp hp).1.1; unfold primeDensityPos; rw [ite_eq_left (by omega)]
    rw [hps_eq, gapColumn_congr_g _ _ _ _ hcongr_fin, sieveProduct_congr_g _ hcongr_fin,
      sieveProduct_sievePrimes_eq_volume] at hres
    exact hres
private theorem all4_from_checkMDListsAux (n limM limD : ℕ)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF eNum eDen : ℕ) (isQ1 : Bool)
    (h : let pT := mkHeadMDListAux tblT maxTT eNum eDen isQ1 n 0 (invPowVal eNum eDen 0)
         let pF := mkHeadMDListAux tblF maxTF eNum eDen isQ1 n 0 (invPowVal eNum eDen 0)
         let uM := 1 <<< limM
         let uD := 1 <<< limD
         (pT.1.all (· < uM) && pF.1.all (· < uM) && pT.2.all (· < uD) && pF.2.all (· < uD)) = true) :
    let pT := mkHeadMDListAux tblT maxTT eNum eDen isQ1 n 0 (invPowVal eNum eDen 0)
    let pF := mkHeadMDListAux tblF maxTF eNum eDen isQ1 n 0 (invPowVal eNum eDen 0)
    (∀ v ∈ pT.1, v < 2 ^ limM) ∧ (∀ v ∈ pF.1, v < 2 ^ limM) ∧
    (∀ v ∈ pT.2, v < 2 ^ limD) ∧ (∀ v ∈ pF.2, v < 2 ^ limD) := by
  dsimp only at h ⊢
  generalize mkHeadMDListAux tblT maxTT eNum eDen isQ1 n 0 (invPowVal eNum eDen 0) = qT at h ⊢
  generalize mkHeadMDListAux tblF maxTF eNum eDen isQ1 n 0 (invPowVal eNum eDen 0) = qF at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
private theorem mdStateValid_congr_head {M : SwarMDMasks} {deg1 deg2 : ℕ → ℕ} {g : ℕ → ℝ}
    {Φ1 Ψ1 Φ2 Ψ2 : Bool → ℕ → ℝ} {E : ℝ} {s1 s2 s3 s4 : ℕ}
    (hΦ : ∀ u k, Φ1 u k = Φ2 u k) (hΨ : ∀ u k, Ψ1 u k = Ψ2 u k)
    (hbase : MDStateValid M deg1 g Φ1 Ψ1 E [] 0 s1 s2 s3 s4) :
    MDStateValid M deg2 g Φ2 Ψ2 E [] 0 s1 s2 s3 s4 := by
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1, ?_⟩
  intro K_cell hKc u s _
  set k := K_cell - (s.map deg2).sum
  have hkM : k ≤ M.K := (Nat.sub_le _ _).trans hKc
  have hsem := hbase.2.2.2.2.2.2.2.2 k hkM u [] (by simp)
  have hret1 : retainedWords (binGate deg1 k) u [] [] = [[]] := rfl
  have hret2 : retainedWords (binGate deg2 K_cell) u [] s = [[]] := rfl
  rw [hret1] at hsem
  rw [hret2]
  simp only [tailMassSum, tailLogSum, wordWeight, parityNext, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_nil, List.nil_append, List.length_nil, ↓reduceIte,
    one_mul, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero] at hsem ⊢
  rw [← hΦ u k, ← hΨ u k]
  exact hsem
private theorem regime_m0_part (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hstep : 0 < cfg.step16) (hk72 : 72 ≤ cfg.jSeed * cfg.step16) (hk272 : cfg.jSeed * cfg.step16 ≤ 272)
    (hz1368 : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) ≤ 1368)
    (hjm : cfg.jSeed < cfg.jMax)
    (hlimM : cfg.limM0 ≤ 64) (hlimD : cfg.limD0 ≤ 64) (hKm : cfg.K_m0 < 4096)
    (he0n : 0 < cfg.e0Num) (he0d : 0 < cfg.e0Den) (he0b : cfg.e0Num * expUB64 (4 * cfg.step16) ≤ cfg.e0Den * S12)
    (h19 : checkSmallDeg19 cfg.step16 = true)
    (hsingleDeg : ∀ p ∈ (fastSievePrimes (SmallArithmetic.gridCut (cfg.jSeed * cfg.step16))).reverse,
      exactDeg cfg.step16 p = findSingleDeg cfg.step16 p)
    (hnd : (cfg.snaps.map (·.jz)).Nodup)
    (hsn_ok : ∀ sn ∈ cfg.snaps, cfg.jSeed < sn.jz ∧ sn.jz ≤ cfg.jMax ∧
      ∀ q ∈ sn.m0Qs, q.k ≤ cfg.K_m0 ∧ (q.u = true ∨ sn.jz ≤ q.k))
    (hinit : checkInitMDLists cfg.K_m0 cfg.limM0 cfg.limD0 cfg.step16 cfg.e0Num cfg.e0Den false = true)
    (hm0 : checkM0StreamCert cfg = true) :
    ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.m0Qs,
      tailMassSum (exactDeg cfg.step16) q.k (fun _ => (1 : ℝ)) (headMass19 (exactDeg cfg.step16) wSmall0) q.u []
        (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
          ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
          ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16)) ∧
      tailLogSum (exactDeg cfg.step16) q.k (fun _ => (1 : ℝ)) (headMass19 (exactDeg cfg.step16) wSmall0)
        (headDeg19 (exactDeg cfg.step16) wSmall0) q.u []
        (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
          ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
          ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16)) := by
  unfold checkM0StreamCert buildM0Steps at hm0; dsimp only at hm0
  generalize hzSeed_def : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) = zSeed at hz1368 hsingleDeg hm0
  have hcutSeed : CellSpec.cut (cfg.jSeed * cfg.step16) = zSeed :=
    (SmallArithmetic.gridCut_eq (by change 72 ≤ cfg.jSeed * cfg.step16; omega) (by change cfg.jSeed * cfg.step16 ≤ 272; omega)).trans hzSeed_def
  have hz90 : 90 ≤ zSeed := by
    rw [← hcutSeed]
    have hm : CellSpec.cut 72 ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
    rw [cut_72_eq] at hm; omega
  set singlePs := ((fastSievePrimes zSeed).filter (fun p => decide (19 < p))).reverse
  obtain ⟨hseg_v0, hseg_c0⟩ := buildBinSegs_valid hstep hk72 hk272 hjm.le
  have hseg_end0 : ∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
      ∃ (m : ℕ) (hm : m < (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax).length),
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).j = j ∧
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).kB = j * cfg.step16 :=
    fun _ h1 h2 => buildBinSegs_exists_end hstep h1 h2
  have hM := mkSwarMDMasks_valid hlimM hlimD (by omega : cfg.K_m0 < 2 ^ 12)
  have hE_le : (cfg.e0Num : ℝ) / (cfg.e0Den : ℝ) ≤ Real.exp ((cfg.step16 : ℝ) / 16) := by
    have h1 := exp_rat_le_of_mul_expUB he0d he0b
    exact h1.trans_eq (congrArg Real.exp (by push_cast; ring))
  unfold checkInitMDLists checkInitMDListsDeg at hinit
  have hlt := all4_from_checkMDListsAux (cfg.K_m0 + 1) cfg.limM0 cfg.limD0
    (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) true)
    (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) false)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) true)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) false)
    cfg.e0Num cfg.e0Den false hinit
  have hbase := initMDStates_valid hM (smallDeg19 cfg.step16) (fun _ => (1 : ℝ)) cfg.e0Num cfg.e0Den false
    he0n he0d (Real.exp_pos _) hE_le hlt
  have hst0_0 := mdStateValid_congr_head
    (deg2 := exactDeg cfg.step16)
    (Φ2 := headMass19 (exactDeg cfg.step16) wSmall0)
    (Ψ2 := headDeg19 (exactDeg cfg.step16) wSmall0)
    (fun u k => by rw [ite_eq_right (by decide : ¬ (false = true))]; exact (head19_congr_deg (checkSmallDeg19_sound h19) wSmall0 u k).1.symm)
    (fun u k => by rw [ite_eq_right (by decide : ¬ (false = true))]; exact (head19_congr_deg (checkSmallDeg19_sound h19) wSmall0 u k).2.symm)
    hbase
  suffices hbody : ∀ (segs : List BinSeg) (st0 : ℕ × ℕ × ℕ × ℕ),
      (match
        match buildM0Steps.go cfg segs with
        | some multiSteps => some (singlePs.map (fun p => (mkSingleM0Spec cfg.step16 p, ([] : List MDQuery))) ++ multiSteps)
        | none => none with
      | some steps => runMDStreamTuple (mkSwarMDMasks cfg.K_m0 cfg.limM0 cfg.limD0) steps st0
      | none => false) = true →
      MDStateValid (mkSwarMDMasks cfg.K_m0 cfg.limM0 cfg.limD0) (exactDeg cfg.step16) (fun _ => (1 : ℝ))
        (headMass19 (exactDeg cfg.step16) wSmall0) (headDeg19 (exactDeg cfg.step16) wSmall0)
        (Real.exp ((cfg.step16 : ℝ) / 16)) [] 0 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 →
      (∀ s ∈ segs, 0 < s.j ∧ s.j ≤ cfg.jMax ∧ (s.j - 1) * cfg.step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * cfg.step16 ∧
        (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) →
      (∀ i (hi : i < segs.length),
        (if i = 0 then cfg.jSeed * cfg.step16 else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
        (if i = 0 then cfg.jSeed else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j) →
      (∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
        ∃ (m : ℕ) (hm : m < segs.length), (segs[m]'hm).j = j ∧ (segs[m]'hm).kB = j * cfg.step16) →
      ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.m0Qs,
        tailMassSum (exactDeg cfg.step16) q.k (fun _ => (1 : ℝ)) (headMass19 (exactDeg cfg.step16) wSmall0) q.u []
          (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
            ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
            ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16)) ∧
        tailLogSum (exactDeg cfg.step16) q.k (fun _ => (1 : ℝ)) (headMass19 (exactDeg cfg.step16) wSmall0)
          (headDeg19 (exactDeg cfg.step16) wSmall0) q.u []
          (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
            ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
            ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 16)) from
    hbody (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)
      (initMDStates cfg.K_m0 (smallDeg19 cfg.step16) cfg.e0Num cfg.e0Den false)
      hm0 hst0_0 hseg_v0 hseg_c0 hseg_end0
  clear hm0 hst0_0 hbase hlt hseg_v0 hseg_c0 hseg_end0 hinit
  intro segs st0 hm0 hst0 hseg_v hseg_c hseg_end
  unfold runMDStreamTuple at hm0
  cases hgo : buildM0Steps.go cfg segs with
  | none => simp [hgo] at hm0
  | some multiSteps =>
    simp only [hgo] at hm0
    obtain ⟨hmlen, hmall⟩ := go_md_spec_m0 hgo
    set singleSteps := singlePs.map fun p => (mkSingleM0Spec cfg.step16 p, ([] : List MDQuery))
    set singleBins := singlePs.map fun p => [p]
    set multiBins := segs.map fun s => primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)
    have hlen_ss : singleSteps.length = singlePs.length := List.length_map _
    have hlen_sb : singleBins.length = singlePs.length := List.length_map _
    have hlen_mb : multiBins.length = segs.length := List.length_map _
    have hfast := sievePrimes_eq_fast hz1368
    have hps_lt : singlePs.Pairwise (· < ·) := by
      dsimp only [singlePs]; rw [← hfast]
      exact list_pairwise_lt_reverse_of_gt ((sievePrimes_pairwise_gt zSeed).filter _)
    have hps_mem : ∀ p ∈ singlePs, 19 < p ∧ p ≤ zSeed ∧ p ∈ (fastSievePrimes zSeed).reverse := fun p hp => by
      dsimp only [singlePs] at hp
      rw [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hp
      have hm1 := hp.1; rw [← hfast] at hm1
      exact ⟨hp.2, (mem_sievePrimes.mp hm1).1.2, List.mem_reverse.mpr hp.1⟩
    have hlen_all : (singleSteps ++ multiSteps).length = (singleBins ++ multiBins).length := by
      simp [hlen_ss, hlen_sb, hlen_mb, hmlen]
    have hbins_ok : ∀ i (hi : i < (singleSteps ++ multiSteps).length),
        (if i = 0 then 0 else ((singleSteps ++ multiSteps)[i - 1]'(by omega)).1.j) ≤
          ((singleSteps ++ multiSteps)[i]'hi).1.j ∧
        MDBinSound (exactDeg cfg.step16) (fun _ => (1 : ℝ)) (Real.exp ((cfg.step16 : ℝ) / 16)) cfg.K_m0
          ((singleSteps ++ multiSteps)[i]'hi).1 ((singleBins ++ multiBins)[i]'(by omega)) := by
      intro i hi
      by_cases hlt : i < singleSteps.length
      · have hlt_p : i < singlePs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = (mkSingleM0Spec cfg.step16 (singlePs[i]'hlt_p), []) := by
          rw [List.getElem_append_left hlt]; simp [singleSteps]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) = [singlePs[i]'hlt_p] := by
          rw [List.getElem_append_left (by omega : i < singleBins.length)]; simp [singleBins]
        rw [hi_eq, hb_eq]
        constructor
        · by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
            simpa [singleSteps, mkSingleM0Spec, hi0] using
              single_mono_le hps_lt (fun p hp => by have := (hps_mem p hp).1; omega)
                (fun p hp => hsingleDeg p (hps_mem p hp).2.2) hlt_p
        · exact mkSingleM0Spec_sound (hsingleDeg _ (hps_mem _ (List.getElem_mem hlt_p)).2.2)
      · set m := i - singleSteps.length
        have hlen_cat : (singleSteps ++ multiSteps).length = singleSteps.length + multiSteps.length := List.length_append
        have hm_lt : m < segs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = multiSteps[m]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) =
            primeBinList (CellSpec.cut (segs[m]'hm_lt).kA) (CellSpec.cut (segs[m]'hm_lt).kB) := by
          rw [List.getElem_append_right (by omega : singleBins.length ≤ i)]
          have hidx : i - singleBins.length = m := by omega
          simp only [hidx, multiBins, List.getElem_map]
        have hm_spec := (hmall m hm_lt).1
        have hsp_j : (multiSteps[m]'(by omega)).1.j = (segs[m]'hm_lt).j := segToM0Spec_j hm_spec
        rw [hi_eq, hb_eq]
        constructor
        · rw [hsp_j]
          by_cases hm0 : m = 0
          · have hseg0 := (hseg_c 0 (by omega)).2; simp only [↓reduceIte] at hseg0
            by_cases hi0 : i = 0
            · subst hi0; simp
            · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
              have hp_lt : i - 1 < singlePs.length := by omega
              simp only [singleSteps, List.getElem_map, mkSingleM0Spec]
              rw [← hsingleDeg _ (hps_mem _ (List.getElem_mem hp_lt)).2.2]
              have hple : singlePs[i - 1]'hp_lt ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
                rw [hcutSeed]; exact (hps_mem _ (List.getElem_mem hp_lt)).2.1
              exact (exactDeg_le_of_le_cut hstep (by have := (hps_mem _ (List.getElem_mem hp_lt)).1; omega) hple).trans
                (by simpa [hm0] using hseg0)
          · rw [ite_eq_right (by omega : i ≠ 0), List.getElem_append_right (by omega : singleSteps.length ≤ i - 1)]
            have hm1_eq : i - 1 - singleSteps.length = m - 1 := by omega
            have hprev_j : (multiSteps[m - 1]'(by omega)).1.j = (segs[m - 1]'(by omega)).j :=
              segToM0Spec_j (hmall (m - 1) (by omega)).1
            simp only [hm1_eq, hprev_j]
            have hc := (hseg_c m hm_lt).2; rw [ite_eq_right hm0] at hc; exact hc
        · have hv := hseg_v _ (List.getElem_mem hm_lt)
          exact segToM0Spec_sound H hstep ⟨hv.1, hv.2.2⟩ hm_spec
    have hrun := runMDStream_sound hM (fun _ => zero_le_one) (Real.exp_pos _)
      (singleSteps ++ multiSteps) (singleBins ++ multiBins) [] 0 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 hlen_all hbins_ok hst0 hm0
    intro sn hsn q hq
    obtain ⟨hj1, hj2, hqs_ok⟩ := hsn_ok sn hsn
    obtain ⟨hqk, hqu⟩ := hqs_ok q hq
    obtain ⟨m, hm_lt, hmj, hmkB⟩ := hseg_end sn.jz hj1 hj2
    have hi_lt : singleSteps.length + m < (singleSteps ++ multiSteps).length := by simp [hmlen]; omega
    have hq_mem : q ∈ ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [(hmall m hm_lt).2, hmj, hmkB, beq_self_eq_true, ite_eq_left rfl]
      unfold findM0Qs; rw [find_snap_of_nodup hnd hsn]; exact hq
    have hsp_j : ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).1.j = sn.jz := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact (segToM0Spec_j (hmall m hm_lt).1).trans hmj
    have hres := hrun (singleSteps.length + m) hi_lt q hq_mem hqk (fun hqf => by
      rw [hsp_j]
      rcases hqu with hc | hle
      · exact absurd (hqf.symm.trans hc) (by decide)
      · exact hle)
    dsimp only at hres
    have hps_eq : prefixBins [] (singleBins ++ multiBins) (singleSteps.length + m) =
        (sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p)) := by
      have hlen_s : singleSteps.length = singleBins.length := by omega
      rw [hlen_s, prefixBins_append, List.append_nil, reverse_flatten_map_singleton]
      have hrev : singlePs.reverse = primeBinList 19 zSeed := by
        dsimp only [singlePs]; rw [List.reverse_reverse, ← hfast, sievePrimes_filter_gt19_eq_primeBinList]
      rw [hrev]
      have h1 := (prefixBins_segs_19 zSeed (by omega) segs (cfg.jSeed * cfg.step16) hcutSeed
        (fun s hs => (hseg_v s hs).2.2.2.1) (fun k hk => (hseg_c k hk).1) m hm_lt).2
      simpa only [multiBins, hmkB, sievePrimes_filter_gt19_eq_primeBinList] using h1
    rw [hps_eq, ← Real.exp_nat_mul] at hres
    exact hres
private theorem regime_m1_part (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hstep : 0 < cfg.step16) (hk72 : 72 ≤ cfg.jSeed * cfg.step16) (hk272 : cfg.jSeed * cfg.step16 ≤ 272)
    (hz1368 : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) ≤ 1368)
    (hjm : cfg.jSeed < cfg.jMax) (hcap_all : cfg.jMax * cfg.step16 ≤ 2 ^ 25 * 72)
    (hlimM : cfg.limM1 ≤ 64) (hlimD : cfg.limD1 ≤ 64) (hKm : cfg.K_m1 < 4096)
    (he1n : 0 < cfg.e1Num) (he1d : 0 < cfg.e1Den) (he1b : cfg.e1Num * expUB64 (2 * cfg.step16) ≤ cfg.e1Den * S12)
    (h19 : checkSmallDeg19 cfg.step16 = true)
    (hsingleDeg : ∀ p ∈ (fastSievePrimes (SmallArithmetic.gridCut (cfg.jSeed * cfg.step16))).reverse,
      exactDeg cfg.step16 p = findSingleDeg cfg.step16 p)
    (hnd : (cfg.snaps.map (·.jz)).Nodup)
    (hsn_ok : ∀ sn ∈ cfg.snaps, cfg.jSeed < sn.jz ∧ sn.jz ≤ cfg.jMax ∧
      ∀ q ∈ sn.m1Qs, q.k ≤ cfg.K_m1 ∧ (q.u = true ∨ sn.jz ≤ q.k))
    (hinit : checkInitMDLists cfg.K_m1 cfg.limM1 cfg.limD1 cfg.step16 cfg.e1Num cfg.e1Den true = true)
    (hm1 : checkM1StreamCert cfg = true) :
    ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.m1Qs,
      tailMassSum (exactDeg cfg.step16) q.k g_q1 (headMass19 (exactDeg cfg.step16) wSmall1) q.u []
        (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
          ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
          ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)) ∧
      tailLogSum (exactDeg cfg.step16) q.k g_q1 (headMass19 (exactDeg cfg.step16) wSmall1)
        (headDeg19 (exactDeg cfg.step16) wSmall1) q.u []
        (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
          ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
          ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)) := by
  unfold checkM1StreamCert buildM1Steps at hm1; dsimp only at hm1
  generalize hzSeed_def : SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) = zSeed at hz1368 hsingleDeg hm1
  have hcutSeed : CellSpec.cut (cfg.jSeed * cfg.step16) = zSeed :=
    (SmallArithmetic.gridCut_eq (by change 72 ≤ cfg.jSeed * cfg.step16; omega) (by change cfg.jSeed * cfg.step16 ≤ 272; omega)).trans hzSeed_def
  have hz90 : 90 ≤ zSeed := by
    rw [← hcutSeed]
    have hm : CellSpec.cut 72 ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
    rw [cut_72_eq] at hm; omega
  set singlePs := ((fastSievePrimes zSeed).filter (fun p => decide (19 < p))).reverse
  obtain ⟨hseg_v0, hseg_c0⟩ := buildBinSegs_valid hstep hk72 hk272 hjm.le
  have hseg_end0 : ∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
      ∃ (m : ℕ) (hm : m < (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax).length),
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).j = j ∧
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).kB = j * cfg.step16 :=
    fun _ h1 h2 => buildBinSegs_exists_end hstep h1 h2
  have hM := mkSwarMDMasks_valid hlimM hlimD (by omega : cfg.K_m1 < 2 ^ 12)
  have hE_le : (cfg.e1Num : ℝ) / (cfg.e1Den : ℝ) ≤ Real.exp ((cfg.step16 : ℝ) / 32) := by
    have h1 := exp_rat_le_of_mul_expUB he1d he1b
    exact h1.trans_eq (congrArg Real.exp (by push_cast; ring))
  unfold checkInitMDLists checkInitMDListsDeg at hinit
  have hlt := all4_from_checkMDListsAux (cfg.K_m1 + 1) cfg.limM1 cfg.limD1
    (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) true)
    (SwitchedHead19TableProto.buildHeadTable19 (smallDeg19 cfg.step16) false)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) true)
    (SwitchedHead19TableProto.maxThr19 (smallDeg19 cfg.step16) false)
    cfg.e1Num cfg.e1Den true hinit
  have hbase := initMDStates_valid hM (smallDeg19 cfg.step16) g_q1Pos cfg.e1Num cfg.e1Den true
    he1n he1d (Real.exp_pos _) hE_le hlt
  have hst0_0 := mdStateValid_congr_head
    (deg2 := exactDeg cfg.step16)
    (Φ2 := headMass19 (exactDeg cfg.step16) wSmall1)
    (Ψ2 := headDeg19 (exactDeg cfg.step16) wSmall1)
    (fun u k => by rw [ite_eq_left rfl]; exact (head19_congr_deg (checkSmallDeg19_sound h19) wSmall1 u k).1.symm)
    (fun u k => by rw [ite_eq_left rfl]; exact (head19_congr_deg (checkSmallDeg19_sound h19) wSmall1 u k).2.symm)
    hbase
  suffices hbody : ∀ (segs : List BinSeg) (st0 : ℕ × ℕ × ℕ × ℕ),
      (match
        match buildM1Steps.go cfg segs with
        | some multiSteps => some (singlePs.map (fun p => (mkSingleM1Spec cfg.step16 p, ([] : List MDQuery))) ++ multiSteps)
        | none => none with
      | some steps => runMDStreamTuple (mkSwarMDMasks cfg.K_m1 cfg.limM1 cfg.limD1) steps st0
      | none => false) = true →
      MDStateValid (mkSwarMDMasks cfg.K_m1 cfg.limM1 cfg.limD1) (exactDeg cfg.step16) g_q1Pos
        (headMass19 (exactDeg cfg.step16) wSmall1) (headDeg19 (exactDeg cfg.step16) wSmall1)
        (Real.exp ((cfg.step16 : ℝ) / 32)) [] 0 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 →
      (∀ s ∈ segs, 0 < s.j ∧ s.j ≤ cfg.jMax ∧ (s.j - 1) * cfg.step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * cfg.step16 ∧
        (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) →
      (∀ i (hi : i < segs.length),
        (if i = 0 then cfg.jSeed * cfg.step16 else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
        (if i = 0 then cfg.jSeed else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j) →
      (∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
        ∃ (m : ℕ) (hm : m < segs.length), (segs[m]'hm).j = j ∧ (segs[m]'hm).kB = j * cfg.step16) →
      ∀ sn ∈ cfg.snaps, ∀ q ∈ sn.m1Qs,
        tailMassSum (exactDeg cfg.step16) q.k g_q1 (headMass19 (exactDeg cfg.step16) wSmall1) q.u []
          (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
            ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
            ((q.limM : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)) ∧
        tailLogSum (exactDeg cfg.step16) q.k g_q1 (headMass19 (exactDeg cfg.step16) wSmall1)
          (headDeg19 (exactDeg cfg.step16) wSmall1) q.u []
          (retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
            ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) []) ≤
            ((q.limD : ℝ) / (S : ℝ)) * Real.exp ((q.k : ℝ) * ((cfg.step16 : ℝ) / 32)) from
    hbody (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)
      (initMDStates cfg.K_m1 (smallDeg19 cfg.step16) cfg.e1Num cfg.e1Den true)
      hm1 hst0_0 hseg_v0 hseg_c0 hseg_end0
  clear hm1 hst0_0 hbase hlt hseg_v0 hseg_c0 hseg_end0 hinit
  intro segs st0 hm1 hst0 hseg_v hseg_c hseg_end
  unfold runMDStreamTuple at hm1
  cases hgo : buildM1Steps.go cfg segs with
  | none => simp [hgo] at hm1
  | some multiSteps =>
    simp only [hgo] at hm1
    obtain ⟨hmlen, hmall⟩ := go_md_spec_m1 hgo
    set singleSteps := singlePs.map fun p => (mkSingleM1Spec cfg.step16 p, ([] : List MDQuery))
    set singleBins := singlePs.map fun p => [p]
    set multiBins := segs.map fun s => primeBinList (CellSpec.cut s.kA) (CellSpec.cut s.kB)
    have hlen_ss : singleSteps.length = singlePs.length := List.length_map _
    have hlen_sb : singleBins.length = singlePs.length := List.length_map _
    have hlen_mb : multiBins.length = segs.length := List.length_map _
    have hfast := sievePrimes_eq_fast hz1368
    have hps_lt : singlePs.Pairwise (· < ·) := by
      dsimp only [singlePs]; rw [← hfast]
      exact list_pairwise_lt_reverse_of_gt ((sievePrimes_pairwise_gt zSeed).filter _)
    have hps_mem : ∀ p ∈ singlePs, 19 < p ∧ p ≤ zSeed ∧ p ∈ (fastSievePrimes zSeed).reverse := fun p hp => by
      dsimp only [singlePs] at hp
      rw [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hp
      have hm1' := hp.1; rw [← hfast] at hm1'
      exact ⟨hp.2, (mem_sievePrimes.mp hm1').1.2, List.mem_reverse.mpr hp.1⟩
    have hlen_all : (singleSteps ++ multiSteps).length = (singleBins ++ multiBins).length := by
      simp [hlen_ss, hlen_sb, hlen_mb, hmlen]
    have hbins_ok : ∀ i (hi : i < (singleSteps ++ multiSteps).length),
        (if i = 0 then 0 else ((singleSteps ++ multiSteps)[i - 1]'(by omega)).1.j) ≤
          ((singleSteps ++ multiSteps)[i]'hi).1.j ∧
        MDBinSound (exactDeg cfg.step16) g_q1Pos (Real.exp ((cfg.step16 : ℝ) / 32)) cfg.K_m1
          ((singleSteps ++ multiSteps)[i]'hi).1 ((singleBins ++ multiBins)[i]'(by omega)) := by
      intro i hi
      by_cases hlt : i < singleSteps.length
      · have hlt_p : i < singlePs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = (mkSingleM1Spec cfg.step16 (singlePs[i]'hlt_p), []) := by
          rw [List.getElem_append_left hlt]; simp [singleSteps]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) = [singlePs[i]'hlt_p] := by
          rw [List.getElem_append_left (by omega : i < singleBins.length)]; simp [singleBins]
        rw [hi_eq, hb_eq]
        constructor
        · by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
            simpa [singleSteps, mkSingleM1Spec, hi0] using
              single_mono_le hps_lt (fun p hp => by have := (hps_mem p hp).1; omega)
                (fun p hp => hsingleDeg p (hps_mem p hp).2.2) hlt_p
        · have hp19 := (hps_mem _ (List.getElem_mem hlt_p)).1
          refine mdBinSound_congr_g (fun q hq => ?_)
            (mkSingleM1Spec_sound (by omega) (hsingleDeg _ (hps_mem _ (List.getElem_mem hlt_p)).2.2))
          rw [List.mem_singleton.mp hq]; unfold g_q1Pos; rw [ite_eq_left (by omega)]
      · set m := i - singleSteps.length
        have hlen_cat : (singleSteps ++ multiSteps).length = singleSteps.length + multiSteps.length := List.length_append
        have hm_lt : m < segs.length := by omega
        have hi_eq : (singleSteps ++ multiSteps)[i]'hi = multiSteps[m]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
        have hb_eq : (singleBins ++ multiBins)[i]'(by omega) =
            primeBinList (CellSpec.cut (segs[m]'hm_lt).kA) (CellSpec.cut (segs[m]'hm_lt).kB) := by
          rw [List.getElem_append_right (by omega : singleBins.length ≤ i)]
          have hidx : i - singleBins.length = m := by omega
          simp only [hidx, multiBins, List.getElem_map]
        have hm_spec := (hmall m hm_lt).1
        have hsp_j : (multiSteps[m]'(by omega)).1.j = (segs[m]'hm_lt).j := segToM1Spec_j hm_spec
        rw [hi_eq, hb_eq]
        constructor
        · rw [hsp_j]
          by_cases hm0 : m = 0
          · have hseg0 := (hseg_c 0 (by omega)).2; simp only [↓reduceIte] at hseg0
            by_cases hi0 : i = 0
            · subst hi0; simp
            · rw [ite_eq_right hi0, List.getElem_append_left (by omega : i - 1 < singleSteps.length)]
              have hp_lt : i - 1 < singlePs.length := by omega
              simp only [singleSteps, List.getElem_map, mkSingleM1Spec]
              rw [← hsingleDeg _ (hps_mem _ (List.getElem_mem hp_lt)).2.2]
              have hple : singlePs[i - 1]'hp_lt ≤ CellSpec.cut (cfg.jSeed * cfg.step16) := by
                rw [hcutSeed]; exact (hps_mem _ (List.getElem_mem hp_lt)).2.1
              exact (exactDeg_le_of_le_cut hstep (by have := (hps_mem _ (List.getElem_mem hp_lt)).1; omega) hple).trans
                (by simpa [hm0] using hseg0)
          · rw [ite_eq_right (by omega : i ≠ 0), List.getElem_append_right (by omega : singleSteps.length ≤ i - 1)]
            have hm1_eq : i - 1 - singleSteps.length = m - 1 := by omega
            have hprev_j : (multiSteps[m - 1]'(by omega)).1.j = (segs[m - 1]'(by omega)).j :=
              segToM1Spec_j (hmall (m - 1) (by omega)).1
            simp only [hm1_eq, hprev_j]
            have hc := (hseg_c m hm_lt).2; rw [ite_eq_right hm0] at hc; exact hc
        · have hv := hseg_v _ (List.getElem_mem hm_lt)
          have hka72 : 72 ≤ (segs[m]'hm_lt).kA := by
            cases hbm : (segs[m]'hm_lt).isBitmap <;> simp [hbm] at hv <;> omega
          have hkb_le : (segs[m]'hm_lt).kB ≤ cfg.jMax * cfg.step16 :=
            hv.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hv.2.1)
          exact segToM1Spec_sound H hstep ⟨hv.1, hv.2.2⟩ (by nlinarith) hm_spec
    have hrun := runMDStream_sound hM g_q1Pos_nonneg (Real.exp_pos _)
      (singleSteps ++ multiSteps) (singleBins ++ multiBins) [] 0 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 hlen_all hbins_ok hst0 hm1
    intro sn hsn q hq
    obtain ⟨hj1, hj2, hqs_ok⟩ := hsn_ok sn hsn
    obtain ⟨hqk, hqu⟩ := hqs_ok q hq
    obtain ⟨m, hm_lt, hmj, hmkB⟩ := hseg_end sn.jz hj1 hj2
    have hi_lt : singleSteps.length + m < (singleSteps ++ multiSteps).length := by simp [hmlen]; omega
    have hq_mem : q ∈ ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [(hmall m hm_lt).2, hmj, hmkB, beq_self_eq_true, ite_eq_left rfl]
      unfold findM1Qs; rw [find_snap_of_nodup hnd hsn]; exact hq
    have hsp_j : ((singleSteps ++ multiSteps)[singleSteps.length + m]'hi_lt).1.j = sn.jz := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact (segToM1Spec_j (hmall m hm_lt).1).trans hmj
    have hres := hrun (singleSteps.length + m) hi_lt q hq_mem hqk (fun hqf => by
      rw [hsp_j]
      rcases hqu with hc | hle
      · exact absurd (hqf.symm.trans hc) (by decide)
      · exact hle)
    dsimp only at hres
    have hps_eq : prefixBins [] (singleBins ++ multiBins) (singleSteps.length + m) =
        (sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p)) := by
      have hlen_s : singleSteps.length = singleBins.length := by omega
      rw [hlen_s, prefixBins_append, List.append_nil, reverse_flatten_map_singleton]
      have hrev : singlePs.reverse = primeBinList 19 zSeed := by
        dsimp only [singlePs]; rw [List.reverse_reverse, ← hfast, sievePrimes_filter_gt19_eq_primeBinList]
      rw [hrev]
      have h1 := (prefixBins_segs_19 zSeed (by omega) segs (cfg.jSeed * cfg.step16) hcutSeed
        (fun s hs => (hseg_v s hs).2.2.2.1) (fun k hk => (hseg_c k hk).1) m hm_lt).2
      simpa only [multiBins, hmkB, sievePrimes_filter_gt19_eq_primeBinList] using h1
    rw [hps_eq, ← Real.exp_nat_mul] at hres
    have hcongr_w : ∀ w ∈ retainedWords (binGate (exactDeg cfg.step16) q.k) q.u
        ((sievePrimes (CellSpec.cut (sn.jz * cfg.step16))).filter (fun p => decide (19 < p))) [],
        ∀ p ∈ w, g_q1Pos p = g_q1 p := fun w hw p hp => by
      have hsub := retained_sublist _ _ _ _ w hw
      have hmem := hsub.subset hp
      have hp19 : 19 < p := of_decide_eq_true (List.mem_filter.mp hmem).2
      unfold g_q1Pos; rw [ite_eq_left (by omega)]
    have hcong := tailMD_congr_g (exactDeg cfg.step16) q.k (headMass19 (exactDeg cfg.step16) wSmall1)
      (headDeg19 (exactDeg cfg.step16) wSmall1) q.u [] _ hcongr_w
    rw [hcong.1, hcong.2] at hres
    exact hres
private theorem seedVolBounds_sound_eq {z z' : ℕ} (hz : z ≤ 1368) (heq : z' = z) :
    let res := seedVolBoundsLoop (fastSievePrimes z) S12 S12
    (res.1 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume z' ∧ CellSpec.volume z' ≤ (res.2 : ℝ) / (S12 : ℝ) := by
  subst heq
  exact seedVolBounds_sound hz
private theorem checkVolWithRH_split {step16 kSeed : ℕ} {snaps : List VolSnap} {segs : List BinSeg} {vSeed : ℕ × ℕ}
    (h : checkVolWithRH step16 snaps segs kSeed vSeed = true) :
    (scanBmVol step16 snaps segs kSeed vSeed.1 vSeed.2).1 = true ∧
    ∀ sn ∈ snaps, ¬ (sn.jz * step16 ≤ 272) →
      ∃ v272LB v272UB lb ub,
        (scanBmVol step16 snaps segs kSeed vSeed.1 vSeed.2).2 = some (v272LB, v272UB) ∧
        volJumpRH v272LB v272UB 272 (sn.jz * step16) 32 = some (lb, ub) ∧
        sn.volLB12 ≤ lb ∧ ub ≤ sn.volUB12 := by
  unfold checkVolWithRH at h
  dsimp only at h
  generalize scanBmVol step16 snaps segs kSeed vSeed.1 vSeed.2 = r at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun sn hsn hgt => ?_⟩
  have h1 := h.2 sn hsn
  rw [ite_eq_right hgt] at h1
  cases hr2 : r.2 with
  | none => simp [hr2] at h1
  | some p272 =>
    rcases p272 with ⟨v272LB, v272UB⟩
    simp only [hr2] at h1
    generalize hj : volJumpRH v272LB v272UB 272 (sn.jz * step16) 32 = optJ at h1
    cases optJ with
    | none => simp at h1
    | some res =>
      rcases res with ⟨lb, ub⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨v272LB, v272UB, lb, ub, rfl, hj, h1.1, h1.2⟩
private theorem regime_vol_part (H : ChenMidRange.GRH) {cfg : RegimeStreamCert} {vSeed : ℕ × ℕ}
    (hstep : 0 < cfg.step16) (hk72 : 72 ≤ cfg.jSeed * cfg.step16) (hk272 : cfg.jSeed * cfg.step16 ≤ 272)
    (hjm : cfg.jSeed < cfg.jMax) (hcap_all : cfg.jMax * cfg.step16 ≤ 2 ^ 25 * 72)
    (hsn_ok : ∀ sn ∈ cfg.snaps, cfg.jSeed < sn.jz ∧ sn.jz ≤ cfg.jMax)
    (hseedV : (vSeed.1 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut (cfg.jSeed * cfg.step16)) ∧
      CellSpec.volume (CellSpec.cut (cfg.jSeed * cfg.step16)) ≤ (vSeed.2 : ℝ) / (S12 : ℝ))
    (hvol : checkVolLoopTuple cfg.step16
      (cfg.snaps.map fun s => { jz := s.jz, volLB12 := s.volLB12, volUB12 := s.volUB12 : VolSnap })
      (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax) (cfg.jSeed * cfg.step16) vSeed = true) :
    ∀ sn ∈ cfg.snaps,
      (sn.volLB12 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) ∧
      CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) ≤ (sn.volUB12 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  obtain ⟨hseg_v0, hseg_c0⟩ := buildBinSegs_valid hstep hk72 hk272 hjm.le
  have hseg_end0 : ∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
      ∃ (m : ℕ) (hm : m < (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax).length),
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).j = j ∧
        ((buildBinSegs cfg.step16 cfg.jSeed cfg.jMax)[m]'hm).kB = j * cfg.step16 :=
    fun _ h1 h2 => buildBinSegs_exists_end hstep h1 h2
  suffices hbody : ∀ (segs : List BinSeg),
      checkVolLoopTuple cfg.step16
        (cfg.snaps.map fun s => { jz := s.jz, volLB12 := s.volLB12, volUB12 := s.volUB12 : VolSnap })
        segs (cfg.jSeed * cfg.step16) vSeed = true →
      (∀ s ∈ segs, 0 < s.j ∧ s.j ≤ cfg.jMax ∧ (s.j - 1) * cfg.step16 ≤ s.kA ∧ s.kA < s.kB ∧ s.kB ≤ s.j * cfg.step16 ∧
        (if s.isBitmap then 72 ≤ s.kA ∧ s.kB ≤ 272 else 272 ≤ s.kA)) →
      (∀ i (hi : i < segs.length),
        (if i = 0 then cfg.jSeed * cfg.step16 else (segs[i - 1]'(by omega)).kB) = (segs[i]'hi).kA ∧
        (if i = 0 then cfg.jSeed else (segs[i - 1]'(by omega)).j) ≤ (segs[i]'hi).j) →
      (∀ j, cfg.jSeed < j → j ≤ cfg.jMax →
        ∃ (m : ℕ) (hm : m < segs.length), (segs[m]'hm).j = j ∧ (segs[m]'hm).kB = j * cfg.step16) →
      ∀ sn ∈ cfg.snaps,
        (sn.volLB12 : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) ∧
        CellSpec.volume (CellSpec.cut (sn.jz * cfg.step16)) ≤ (sn.volUB12 : ℝ) / (S12 : ℝ) from
    hbody (buildBinSegs cfg.step16 cfg.jSeed cfg.jMax) hvol hseg_v0 hseg_c0 hseg_end0
  clear hvol hseg_v0 hseg_c0 hseg_end0
  intro segs hvol hseg_v hseg_c hseg_end
  unfold checkVolLoopTuple at hvol
  obtain ⟨hbm_ok, hrh_all⟩ := checkVolWithRH_split hvol
  have hvc := scanBmVol_sound H (step16 := cfg.step16)
    (cfg.snaps.map fun s => { jz := s.jz, volLB12 := s.volLB12, volUB12 := s.volUB12 : VolSnap })
    segs (cfg.jSeed * cfg.step16) vSeed.1 vSeed.2
    (fun s hs => by
      have hv := hseg_v s hs
      have hka72 : 72 ≤ s.kA := by cases hbm : s.isBitmap <;> simp [hbm] at hv <;> omega
      have hkb_le : s.kB ≤ cfg.jMax * cfg.step16 := hv.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hv.2.1)
      exact ⟨hv.2.2.2.1, hkb_le.trans (hcap_all.trans (Nat.mul_le_mul_left _ hka72)), hv.2.2.2.2.2⟩)
    (fun i hi => (hseg_c i hi).1) hseedV.1 hseedV.2 hbm_ok
  intro sn hsn
  obtain ⟨hj1, hj2⟩ := hsn_ok sn hsn
  have hmem_v : ({ jz := sn.jz, volLB12 := sn.volLB12, volUB12 := sn.volUB12 : VolSnap }) ∈
      cfg.snaps.map fun s => { jz := s.jz, volLB12 := s.volLB12, volUB12 := s.volUB12 : VolSnap } :=
    List.mem_map.mpr ⟨sn, hsn, rfl⟩
  by_cases h272 : sn.jz * cfg.step16 ≤ 272
  · obtain ⟨m, hm_lt, hmj, hmkB⟩ := hseg_end sn.jz hj1 hj2
    have hsm := List.getElem_mem hm_lt
    have hsbm : (segs[m]'hm_lt).isBitmap = true := by
      have hv := hseg_v _ hsm
      cases hbm : (segs[m]'hm_lt).isBitmap
      · simp only [hbm, Bool.false_eq_true, ↓reduceIte] at hv; omega
      · rfl
    exact hvc.1 (segs[m]'hm_lt) hsm hsbm (by rw [hmj, hmkB])
      { jz := sn.jz, volLB12 := sn.volLB12, volUB12 := sn.volUB12 : VolSnap } hmem_v hmj.symm
  · obtain ⟨v272LB, v272UB, lb, ub, hr2, hjmp, hlb, hub⟩ := hrh_all _ hmem_v h272
    have h272V := hvc.2 v272LB v272UB hr2
    have hres := volJumpRH_sound H 32 v272LB v272UB 272 (sn.jz * cfg.step16) lb ub le_rfl (by omega) h272V.1 h272V.2 hjmp
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlb) hS12.le).trans hres.1,
      hres.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hub) hS12.le)⟩
theorem regime_streams_sound (H : ChenMidRange.GRH) (cfg : RegimeStreamCert)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ)
    (hhead : checkHeadTblCert cfg tblT tblF maxTT maxTF = true)
    (hhdr : checkRegimeHeader cfg tblT tblF maxTT maxTF = true)
    (hgapF : checkGapStreamCertFast cfg = true)
    (hm0F : checkM0StreamCertFast cfg tblT tblF maxTT maxTF = true)
    (hm1F : checkM1StreamCertFast cfg tblT tblF maxTT maxTF = true) :
    RegimeSnapValid cfg := by
  obtain ⟨hmT, hmF, htT, htF⟩ := checkHeadTblCert_sound hhead
  unfold checkRegimeHeader at hhdr
  dsimp only at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstep, hk72⟩, hk272⟩, hz1368⟩, hjm⟩, hrc2⟩, hcap_all⟩,
    hlimG1⟩, hlimG2⟩, hKg⟩, hlimM0⟩, hlimD0⟩, hKm0⟩, hlimM1⟩, hlimD1⟩, hKm1⟩,
    he0n⟩, he0d⟩, he0b⟩, he1n⟩, he1d⟩, he1b⟩, h19⟩, hsing_all⟩, hnd⟩, hsn_all⟩,
    hinitBoth⟩, hvol⟩ := hhdr
  obtain ⟨hinit0, hinit1⟩ := checkInitMDBothFast_sound hmT hmF htT htF he0d he1d hinitBoth
  have hgap : checkGapStreamCert cfg = true := by
    unfold checkGapStreamCertFast at hgapF; unfold checkGapStreamCert
    cases hs : buildGapSteps cfg with
    | none => rw [hs] at hgapF; dsimp only at hgapF; exact absurd hgapF (by decide)
    | some steps => rw [hs] at hgapF; dsimp only at hgapF ⊢; rwa [← runGapStreamFast_eq (mkSwarGapMasks_valid hlimG1 hlimG2 hKg) steps 0 0]
  have hm0 : checkM0StreamCert cfg = true := by
    unfold checkM0StreamCertFast at hm0F; unfold checkM0StreamCert
    cases hs : buildM0Steps cfg with
    | none => rw [hs] at hm0F; dsimp only at hm0F; exact absurd hm0F (by decide)
    | some steps => rw [hs] at hm0F; dsimp only at hm0F ⊢; rwa [← runMDInitFast_eq hmT hmF htT htF hlimM0 hlimD0 hKm0 he0d steps]
  have hm1 : checkM1StreamCert cfg = true := by
    unfold checkM1StreamCertFast at hm1F; unfold checkM1StreamCert
    cases hs : buildM1Steps cfg with
    | none => rw [hs] at hm1F; dsimp only at hm1F; exact absurd hm1F (by decide)
    | some steps => rw [hs] at hm1F; dsimp only at hm1F ⊢; rwa [← runMDInitFast_eq hmT hmF htT htF hlimM1 hlimD1 hKm1 he1d steps]
  have hsingleDeg : ∀ p ∈ (fastSievePrimes (SmallArithmetic.gridCut (cfg.jSeed * cfg.step16))).reverse,
      exactDeg cfg.step16 p = findSingleDeg cfg.step16 p := fun p hp =>
    checkSingleDeg_sound (List.all_eq_true.mp hsing_all p hp)
  have hsn_ok : ∀ sn ∈ cfg.snaps, cfg.jSeed < sn.jz ∧ sn.jz ≤ cfg.jMax ∧
      (∀ q ∈ sn.gapQs, q.k ≤ cfg.K_gap ∧ (q.u = true ∨ sn.jz ≤ q.k)) ∧
      (∀ q ∈ sn.m0Qs, q.k ≤ cfg.K_m0 ∧ (q.u = true ∨ sn.jz ≤ q.k)) ∧
      (∀ q ∈ sn.m1Qs, q.k ≤ cfg.K_m1 ∧ (q.u = true ∨ sn.jz ≤ q.k)) := fun sn hsn => by
    have h := List.all_eq_true.mp hsn_all sn hsn
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hgap_res := regime_gap_part H hstep hk72 hk272 hz1368 hjm hrc2 hcap_all hlimG1 hlimG2 hKg
    hsingleDeg hnd (fun sn hsn => let t := hsn_ok sn hsn; ⟨t.1, t.2.1, t.2.2.1⟩) hgap
  have hm0_res := regime_m0_part H hstep hk72 hk272 hz1368 hjm hlimM0 hlimD0 hKm0
    he0n he0d he0b h19 hsingleDeg hnd (fun sn hsn => let t := hsn_ok sn hsn; ⟨t.1, t.2.1, t.2.2.2.1⟩) hinit0 hm0
  have hm1_res := regime_m1_part H hstep hk72 hk272 hz1368 hjm hcap_all hlimM1 hlimD1 hKm1
    he1n he1d he1b h19 hsingleDeg hnd (fun sn hsn => let t := hsn_ok sn hsn; ⟨t.1, t.2.1, t.2.2.2.2⟩) hinit1 hm1
  have hcutSeed : CellSpec.cut (cfg.jSeed * cfg.step16) = SmallArithmetic.gridCut (cfg.jSeed * cfg.step16) :=
    SmallArithmetic.gridCut_eq (by change 72 ≤ cfg.jSeed * cfg.step16; omega) (by change cfg.jSeed * cfg.step16 ≤ 272; omega)
  have hseedV := seedVolBounds_sound_eq hz1368 hcutSeed
  have hvol_res := regime_vol_part H hstep hk72 hk272 hjm hcap_all
    (fun sn hsn => let t := hsn_ok sn hsn; ⟨t.1, t.2.1⟩) hseedV hvol
  refine ⟨hstep, fun sn hsn => ?_⟩
  exact ⟨(hvol_res sn hsn).1, (hvol_res sn hsn).2, hgap_res sn hsn, hm0_res sn hsn, hm1_res sn hsn⟩
end MidZoneStreamCheck
namespace MidZoneOrdCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedFold19Proto Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneNatLib MidZoneStreamCheck
open scoped Classical
theorem lookupSnap_mem {cfg : RegimeStreamCert} {jz : ℕ} {sn : SnapCert}
    (h : lookupSnap? cfg jz = some sn) : sn ∈ cfg.snaps ∧ sn.jz = jz := by
  unfold lookupSnap? at h
  have hs := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq hs⟩
theorem lookupGap_mem {sn : SnapCert} {u : Bool} {k limG : ℕ}
    (h : lookupGap? sn u k = some limG) :
    ∃ q ∈ sn.gapQs, q.u = u ∧ q.k = k ∧ q.limG = limG := by
  unfold lookupGap? at h
  cases hf : sn.gapQs.find? (fun q => (q.u == u) && (q.k == k)) with
  | none => simp [hf] at h
  | some q =>
    simp only [hf] at h
    have hcond := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨q, List.mem_of_find?_eq_some hf, hcond.1, hcond.2, Option.some.inj h⟩
theorem lookupM0_mem {sn : SnapCert} {u : Bool} {k limM limD : ℕ}
    (h : lookupM0? sn u k = some (limM, limD)) :
    ∃ q ∈ sn.m0Qs, q.u = u ∧ q.k = k ∧ q.limM = limM ∧ q.limD = limD := by
  unfold lookupM0? at h
  cases hf : sn.m0Qs.find? (fun q => (q.u == u) && (q.k == k)) with
  | none => simp [hf] at h
  | some q =>
    simp only [hf] at h
    have hcond := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hp := Prod.mk.inj (Option.some.inj h)
    exact ⟨q, List.mem_of_find?_eq_some hf, hcond.1, hcond.2, hp.1, hp.2⟩
theorem lookupM1_mem {sn : SnapCert} {u : Bool} {k limM limD : ℕ}
    (h : lookupM1? sn u k = some (limM, limD)) :
    ∃ q ∈ sn.m1Qs, q.u = u ∧ q.k = k ∧ q.limM = limM ∧ q.limD = limD := by
  unfold lookupM1? at h
  cases hf : sn.m1Qs.find? (fun q => (q.u == u) && (q.k == k)) with
  | none => simp [hf] at h
  | some q =>
    simp only [hf] at h
    have hcond := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hp := Prod.mk.inj (Option.some.inj h)
    exact ⟨q, List.mem_of_find?_eq_some hf, hcond.1, hcond.2, hp.1, hp.2⟩
theorem mul12_ceil_le {a b : ℝ} {na nb : ℕ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hna : a ≤ (na : ℝ) / (S12 : ℝ)) (hnb : b ≤ (nb : ℝ) / (S12 : ℝ)) :
    a * b ≤ (divCeil (na * nb) S12 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have h1 := mul_le_mul hna hnb hb (by positivity)
  have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := na * nb) (b := S12) (by unfold S12; omega)) hS12.le
  exact h1.trans ((le_of_eq (by push_cast; ring)).trans h2)
theorem div12_ceil_le {a b : ℝ} {na nb : ℕ}
    (_ha : 0 ≤ a) (hb : 0 < nb)
    (hna : a ≤ (na : ℝ) / (S12 : ℝ)) (hnb : (nb : ℝ) / (S12 : ℝ) ≤ b) :
    a / b ≤ (divCeil (na * S12) nb : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hnbR : (0 : ℝ) < (nb : ℝ) := by exact_mod_cast hb
  have h1 := (div_le_div_of_nonneg_right hna (lt_of_lt_of_le (div_pos hnbR hS12) hnb).le).trans
    (div_le_div_of_nonneg_left (by positivity) (div_pos hnbR hS12) hnb)
  have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := na * S12) (b := nb) hb) hS12.le
  exact h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hnbR.ne'])).trans h2)
theorem cut_ge_90_of_ge_72 {k : ℕ} (hk : 72 ≤ k) : 90 ≤ CellSpec.cut k := by
  have hm : CellSpec.cut 72 ≤ CellSpec.cut k := by
    unfold CellSpec.cut
    exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num)))
  have h72 : CellSpec.cut 72 = 90 := by
    rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
  omega
theorem cut_mono_16 {a b : ℕ} (h : a ≤ b) : CellSpec.cut a ≤ CellSpec.cut b := by
  unfold CellSpec.cut
  exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)))
theorem cut_ge_gridCut_or_24M {k : ℕ} (hk : 72 ≤ k) :
    (if k ≤ 272 then SmallArithmetic.gridCut k else 24154952) ≤ CellSpec.cut k := by
  by_cases h272 : k ≤ 272
  · rw [ite_eq_left h272, SmallArithmetic.gridCut_eq (by change 72 ≤ k; omega) (by change k ≤ 272; omega)]
  · rw [ite_eq_right h272]
    exact SwitchedPrincipalBridgeProto.cut_ge_24M (by omega)
theorem ordBandDensityAndCard_sound (H : ChenMidRange.GRH) {kA16 kB16 bUB c12 cExp64 : ℕ}
    (h : ordBandDensityAndCard kA16 kB16 = some (bUB, c12, cExp64)) :
    72 ≤ kA16 ∧ kA16 < kB16 ∧
    ((primeBinList (CellSpec.cut kA16) (CellSpec.cut kB16)).map primeDensity).sum ≤ (bUB : ℝ) / (S12 : ℝ) ∧
    ((primeBinList (CellSpec.cut kA16) (CellSpec.cut kB16)).length : ℝ) ≤
      ((c12 : ℝ) / (S12 : ℝ)) * Real.exp ((cExp64 : ℝ) / 64) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold ordBandDensityAndCard at h
  by_cases h1 : 72 ≤ kA16 ∧ kA16 < kB16 ∧ kB16 ≤ 2 ^ 25 * 72
  · rw [show (!(decide (72 ≤ kA16 ∧ kA16 < kB16 ∧ kB16 ≤ 2 ^ 25 * 72))) = false by
        rw [decide_eq_true h1]; rfl, ite_eq_right (by decide)] at h
    by_cases h272 : kB16 ≤ 272
    · rw [ite_eq_left h272] at h
      cases hd : bitmapDensitySumUB12 kA16 kB16 with
      | none => simp [hd] at h
      | some d =>
        cases hc : bitmapCard kA16 kB16 with
        | none => simp [hd, hc] at h
        | some C =>
          simp only [hd, hc] at h
          have heq := Option.some.inj h
          have hd_eq : d = bUB := congrArg Prod.fst heq
          have hc_eq : C * expUB64 (4 * kB16) = c12 := congrArg (fun p => p.2.1) heq
          have he_eq : 4 * kB16 = cExp64 := congrArg (fun p => p.2.2) heq
          subst hd_eq; subst hc_eq; subst he_eq
          refine ⟨h1.1, h1.2.1, (bitmapDensitySumUB12_sound hd).2.2.2, ?_⟩
          rw [(bitmapCard_sound hc).2.2.2]
          have he := expUB64_sound (4 * kB16)
          have h1e : (1 : ℝ) ≤ ((expUB64 (4 * kB16) : ℝ) / (S12 : ℝ)) * Real.exp (((4 * kB16 : ℕ) : ℝ) / 64) := by
            have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (((4 * kB16 : ℕ) : ℝ) / 64)).le
            rw [← Real.exp_add] at hmul
            have h0 : -((4 * kB16 : ℕ) : ℝ) / 64 + ((4 * kB16 : ℕ) : ℝ) / 64 = 0 := by ring
            rwa [h0, Real.exp_zero] at hmul
          have hC := mul_le_mul_of_nonneg_left h1e (Nat.cast_nonneg C)
          exact (by linarith : (C : ℝ) ≤ (C : ℝ) * (((expUB64 (4 * kB16) : ℝ) / (S12 : ℝ)) * Real.exp (((4 * kB16 : ℕ) : ℝ) / 64))).trans_eq
            (by push_cast; ring)
    · rw [ite_eq_right h272] at h
      by_cases hA272 : 272 ≤ kA16
      · rw [ite_eq_left hA272] at h
        have heq := Option.some.inj h
        have hd_eq : densityRH_UB12 (16 * kA16) (16 * kB16) = bUB := congrArg Prod.fst heq
        have hc_eq : cardDivExpRH12 kA16 kB16 = c12 := congrArg (fun p => p.2.1) heq
        have he_eq : 4 * kB16 = cExp64 := congrArg (fun p => p.2.2) heq
        rw [← hd_eq, ← hc_eq, ← he_eq]
        have hrh := densityRH12_sound H (a256 := 16 * kA16) (b256 := 16 * kB16) (by omega) (by omega) (by nlinarith)
        rw [cut256_mul16, cut256_mul16] at hrh
        have hcd := cardDivExpRH12_sound H hA272 h1.2.1
        refine ⟨h1.1, h1.2.1, hrh.2, ?_⟩
        have harg : ((4 * kB16 : ℕ) : ℝ) / 64 = (kB16 : ℝ) / 16 := by push_cast; ring
        rw [harg]
        exact (div_le_iff₀ (Real.exp_pos _)).mp hcd
      · rw [ite_eq_right hA272] at h; simp at h
  · rw [show (!(decide (72 ≤ kA16 ∧ kA16 < kB16 ∧ kB16 ≤ 2 ^ 25 * 72))) = true by
        rw [decide_eq_false h1]; rfl, ite_eq_left rfl] at h; simp at h
private theorem ordBand_fee_ratio_le {x : ℕ} {h hi V_lb Cq c12R eCR M0 L0 m0R d0R eKR gU A_lb mLog : ℝ}
    {lo16 hi16 kh16 step16 cExp64 c12 m0 d0 gUN denomA _aLb V_lbN mLog16 : ℕ}
    (hS12 : (0 : ℝ) < (S12 : ℝ)) (hS : (0 : ℝ) < (S : ℝ))
    (hVpos : 0 < V_lbN) (hApos : 0 < denomA) (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ))
    (hxpos : 0 < x) (hVeq : V_lb = (V_lbN : ℝ) / (S12 : ℝ))
    (hh : h = (step16 : ℝ) / 16) (hhi : hi = (hi16 : ℝ) / 16)
    (hmLog : mLog = (mLog16 : ℝ) / 16)
    (hgU_eq : gU = (gUN : ℝ) / (S : ℝ))
    (hCq_nn : 0 ≤ Cq) (hCq : Cq ≤ c12R * eCR) (hc12 : c12R = (c12 : ℝ) / (S12 : ℝ))
    (heCR : eCR = Real.exp ((cExp64 : ℝ) / 64))
    (hM0_nn : 0 ≤ M0) (hL0_nn : 0 ≤ L0)
    (hM0 : M0 ≤ m0R * eKR) (hL0 : L0 ≤ d0R * eKR)
    (hm0R : m0R = (m0 : ℝ) / (S : ℝ)) (hd0R : d0R = (d0 : ℝ) / (S : ℝ))
    (heKR : eKR = Real.exp ((kh16 : ℝ) / 16))
    (hdenA : (denomA : ℝ) ≤ A_lb)
    (hcap_sq : cExp64 + 4 * kh16 - 2 * lo16 < 65536)
    (hcap_del : cExp64 + 4 * kh16 - 4 * lo16 < 65536)
    (hcap_pole : cExp64 - 2 * lo16 < 65536) :
    let cm12 := divCeil (50 * mLog16 * S12) (193 * 16)
    let m0_12 := divCeil (m0 * S12) S
    let hL0_12 := divCeil (50 * step16 * d0 * S12) (193 * 16 * S)
    let onePlusG12 := S12 + divCeil (gUN * S12) S
    let sqCore12 := divCeil (cm12 * m0_12) S12 + hL0_12
    let expSq12 := expSigned64UB (cExp64 + 4 * kh16) (2 * lo16)
    let feeSq12 := divCeil (divCeil (divCeil (6 * c12 * sqCore12) S12 * expSq12) S12 * S12) V_lbN
    let delCore12 := divCeil (6 * c12 * (kh16 + 16) * hi16) 1024
    let expDel12 := expSigned64UB (cExp64 + 4 * kh16) (4 * lo16)
    let feeDel12 := divCeil (divCeil (delCore12 * expDel12) S12 * S12) V_lbN
    let poleFac12 := divCeil (6 * 600001 * onePlusG12) denomA
    let expPole12 := expSigned64UB cExp64 (2 * lo16)
    let feePole12 := divCeil (divCeil (c12 * poleFac12) S12 * expPole12) S12
    (Cq * (((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
        (50 / 193 : ℝ) * h * L0) * Real.sqrt (x : ℝ)) +
      eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4))) / (((x : ℝ) / 6) * V_lb) +
    (Cq * (((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) * Real.sqrt (x : ℝ))) / ((x : ℝ) / 6) ≤
    ((feeSq12 + feeDel12 + feePole12 : ℕ) : ℝ) / (S12 : ℝ) := by
  intro cm12 m0_12 hL0_12 onePlusG12 sqCore12 expSq12 feeSq12 delCore12 expDel12 feeDel12 poleFac12 expPole12 feePole12
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hexp_x : Real.exp ((lo16 : ℝ) / 16) ≤ (x : ℝ) := (Real.le_log_iff_exp_le hxR).mp hlo
  have hsq_div : Real.sqrt (x : ℝ) / ((x : ℝ) / 6) ≤ 6 * Real.exp (-(lo16 : ℝ) / 32) := by
    have hsq_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxR
    have hsq_ge : Real.exp ((lo16 : ℝ) / 32) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Real.exp_pos _).le hxR.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * ((lo16 : ℝ) / 32) = (lo16 : ℝ) / 16 := by push_cast; ring
      rw [this]; exact hexp_x
    have h1 : Real.sqrt (x : ℝ) / ((x : ℝ) / 6) = 6 / Real.sqrt (x : ℝ) := by
      rw [div_div_eq_mul_div, div_eq_div_iff hxR.ne' hsq_pos.ne']
      calc Real.sqrt (x : ℝ) * 6 * Real.sqrt (x : ℝ)
          = 6 * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by ring
        _ = 6 * (x : ℝ) := by rw [Real.mul_self_sqrt hxR.le]
    rw [h1, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsq_ge
  have hinv_x : (1 : ℝ) / ((x : ℝ) / 6) ≤ 6 * Real.exp (-(lo16 : ℝ) / 16) := by
    rw [one_div_div, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hexp_x
  have hV_pos : 0 < V_lb := by rw [hVeq]; exact div_pos (by exact_mod_cast hVpos) hS12
  have hdenA_pos : (0 : ℝ) < (denomA : ℝ) := by exact_mod_cast hApos
  have hAlb_pos : 0 < A_lb := hdenA_pos.trans_le hdenA
  have hm0_le : m0R ≤ (m0_12 : ℝ) / (S12 : ℝ) := by
    rw [hm0R]; dsimp only [m0_12]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := m0 * S12) (b := S) S_pos) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; field_simp [hS.ne', hS12.ne']
  have hcm_le : max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) ≤ (cm12 : ℝ) / (S12 : ℝ) := by
    refine max_le (by positivity) ?_
    have h1 : -1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog ≤ (50 / 193 : ℝ) * ((mLog16 : ℝ) / 16) := by
      rw [hmLog]; linarith
    refine h1.trans ?_
    dsimp only [cm12]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 50 * mLog16 * S12) (b := 193 * 16) (by decide)) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; field_simp [hS12.ne']; ring
  have ht1_le : max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * m0R ≤
      (divCeil (cm12 * m0_12) S12 : ℝ) / (S12 : ℝ) :=
    mul12_ceil_le (le_max_left _ _) (by rw [hm0R]; positivity) hcm_le hm0_le
  have ht2_le : (50 / 193 : ℝ) * h * d0R ≤ (hL0_12 : ℝ) / (S12 : ℝ) := by
    rw [hh, hd0R]; dsimp only [hL0_12]
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 50 * step16 * d0 * S12) (b := 193 * 16 * S) (Nat.mul_pos (by omega) S_pos)) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; field_simp [hS.ne', hS12.ne']; ring
  have hcore_le : max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
      (50 / 193 : ℝ) * h * L0 ≤ ((sqCore12 : ℝ) / (S12 : ℝ)) * eKR := by
    have heKR_nn : 0 ≤ eKR := by rw [heKR]; exact (Real.exp_pos _).le
    have h1 : max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 ≤
        ((divCeil (cm12 * m0_12) S12 : ℝ) / (S12 : ℝ)) * eKR :=
      (mul_le_mul_of_nonneg_left hM0 (le_max_left _ _)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht1_le heKR_nn))
    have h2 : (50 / 193 : ℝ) * h * L0 ≤ ((hL0_12 : ℝ) / (S12 : ℝ)) * eKR :=
      (mul_le_mul_of_nonneg_left hL0 (by rw [hh]; positivity)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht2_le heKR_nn))
    dsimp only [sqCore12]; simp only [Nat.cast_add, add_div]; linarith
  have hsq_exp : eCR * eKR * Real.exp (-(lo16 : ℝ) / 32) ≤ (expSq12 : ℝ) / (S12 : ℝ) := by
    rw [heCR, heKR, ← Real.exp_add, ← Real.exp_add]
    have harg : (cExp64 : ℝ) / 64 + (kh16 : ℝ) / 16 + -(lo16 : ℝ) / 32 =
        (((cExp64 + 4 * kh16 : ℕ) : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
    rw [harg]; exact expSigned64UB_sound hcap_sq
  have hdel_exp : eCR * eKR * Real.exp (-(lo16 : ℝ) / 16) ≤ (expDel12 : ℝ) / (S12 : ℝ) := by
    rw [heCR, heKR, ← Real.exp_add, ← Real.exp_add]
    have harg : (cExp64 : ℝ) / 64 + (kh16 : ℝ) / 16 + -(lo16 : ℝ) / 16 =
        (((cExp64 + 4 * kh16 : ℕ) : ℝ) - ((4 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
    rw [harg]; exact expSigned64UB_sound hcap_del
  have hpole_exp : eCR * Real.exp (-(lo16 : ℝ) / 32) ≤ (expPole12 : ℝ) / (S12 : ℝ) := by
    rw [heCR, ← Real.exp_add]
    have harg : (cExp64 : ℝ) / 64 + -(lo16 : ℝ) / 32 =
        ((cExp64 : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
    rw [harg]; exact expSigned64UB_sound hcap_pole
  have hpart1 : (Cq * ((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
        (50 / 193 : ℝ) * h * L0) * Real.sqrt (x : ℝ))) / (((x : ℝ) / 6) * V_lb) ≤
      (feeSq12 : ℝ) / (S12 : ℝ) := by
    have hcore_nn : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
        (50 / 193 : ℝ) * h * L0 := by
      have : 0 ≤ max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 := mul_nonneg (le_max_left _ _) hM0_nn
      have : 0 ≤ (50 / 193 : ℝ) * h * L0 := by rw [hh]; positivity
      linarith
    have hnum_le : Cq * ((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
          (50 / 193 : ℝ) * h * L0) * (Real.sqrt (x : ℝ) / ((x : ℝ) / 6))) ≤
        (divCeil (divCeil (6 * c12 * sqCore12) S12 * expSq12) S12 : ℝ) / (S12 : ℝ) := by
      have hm1 := mul_le_mul hCq (mul_le_mul hcore_le hsq_div (by positivity) (by rw [heKR]; positivity))
        (mul_nonneg hcore_nn (by positivity)) (by rw [hc12, heCR]; positivity)
      have hrew : (c12R * eCR) * (((sqCore12 : ℝ) / (S12 : ℝ) * eKR) * (6 * Real.exp (-(lo16 : ℝ) / 32))) =
          (6 * c12R * ((sqCore12 : ℝ) / (S12 : ℝ))) * (eCR * eKR * Real.exp (-(lo16 : ℝ) / 32)) := by ring
      rw [hrew] at hm1
      have h6c : 6 * c12R * ((sqCore12 : ℝ) / (S12 : ℝ)) ≤ (divCeil (6 * c12 * sqCore12) S12 : ℝ) / (S12 : ℝ) := by
        rw [hc12]
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * c12 * sqCore12) (b := S12) (by unfold S12; omega)) hS12.le
        exact (le_of_eq (by push_cast; ring)).trans hc
      exact hm1.trans (mul12_ceil_le (by rw [hc12]; positivity) (by rw [heCR, heKR]; positivity) h6c hsq_exp)
    have hdiv_rew : (Cq * ((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
          (50 / 193 : ℝ) * h * L0) * Real.sqrt (x : ℝ))) / (((x : ℝ) / 6) * V_lb) =
        (Cq * ((max 0 (-1 / 16 + 1 / 10 ^ 6 + (50 / 193 : ℝ) * mLog) * M0 +
          (50 / 193 : ℝ) * h * L0) * (Real.sqrt (x : ℝ) / ((x : ℝ) / 6)))) / V_lb := by
      field_simp [hxR.ne', hV_pos.ne']
    rw [hdiv_rew]
    exact div12_ceil_le (mul_nonneg hCq_nn (mul_nonneg hcore_nn (by positivity))) hVpos hnum_le (le_of_eq hVeq.symm)
  have hpart2 : (Cq * (eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4))) / (((x : ℝ) / 6) * V_lb) ≤
      (feeDel12 : ℝ) / (S12 : ℝ) := by
    have hnum_le : Cq * (eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) * (1 / ((x : ℝ) / 6))) ≤
        (divCeil (delCore12 * expDel12) S12 : ℝ) / (S12 : ℝ) := by
      have hhi_nn : 0 ≤ hi := by rw [hhi]; positivity
      have hfac_nn : 0 ≤ eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) := by rw [heKR]; positivity
      have hmid : eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) * (1 / ((x : ℝ) / 6)) ≤
          eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) * (6 * Real.exp (-(lo16 : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left hinv_x hfac_nn
      have hm1 := mul_le_mul hCq hmid (mul_nonneg hfac_nn (by positivity)) (by rw [hc12, heCR]; positivity)
      have hrew : (c12R * eCR) * (eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) * (6 * Real.exp (-(lo16 : ℝ) / 16))) =
          (6 * c12R * (((kh16 : ℝ) / 16 + 1) * (hi / 4))) * (eCR * eKR * Real.exp (-(lo16 : ℝ) / 16)) := by ring
      rw [hrew] at hm1
      have hdc : 6 * c12R * (((kh16 : ℝ) / 16 + 1) * (hi / 4)) ≤ (delCore12 : ℝ) / (S12 : ℝ) := by
        rw [hc12, hhi]; dsimp only [delCore12]
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * c12 * (kh16 + 16) * hi16) (b := 1024) (by decide)) hS12.le
        exact (le_of_eq (by push_cast; field_simp [hS12.ne']; ring)).trans hc
      exact hm1.trans (mul12_ceil_le (by rw [hc12, hhi]; positivity) (by rw [heCR, heKR]; positivity) hdc hdel_exp)
    have hdiv_rew : (Cq * (eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4))) / (((x : ℝ) / 6) * V_lb) =
        (Cq * (eKR * ((kh16 : ℝ) / 16 + 1) * (hi / 4) * (1 / ((x : ℝ) / 6)))) / V_lb := by
      field_simp [hxR.ne', hV_pos.ne']
    rw [hdiv_rew]
    exact div12_ceil_le (by rw [heKR, hhi]; positivity) hVpos hnum_le (le_of_eq hVeq.symm)
  have hpart3 : (Cq * (((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) * Real.sqrt (x : ℝ))) / ((x : ℝ) / 6) ≤
      (feePole12 : ℝ) / (S12 : ℝ) := by
    have h1g : 1 + gU ≤ (onePlusG12 : ℝ) / (S12 : ℝ) := by
      rw [hgU_eq]; dsimp only [onePlusG12]; rw [Nat.cast_add, add_div, div_self hS12.ne']
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gUN * S12) (b := S) S_pos) hS12.le
      exact add_le_add le_rfl ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc)
    have hpf : 6 * ((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) ≤ (poleFac12 : ℝ) / (S12 : ℝ) := by
      have h1 : 6 * ((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) ≤
          6 * (600001 * ((onePlusG12 : ℝ) / (S12 : ℝ))) / (denomA : ℝ) := by
        have hm : (600000 + 1 / 16 : ℝ) * (1 + gU) ≤ 600001 * ((onePlusG12 : ℝ) / (S12 : ℝ)) :=
          mul_le_mul (by norm_num) h1g (by rw [hgU_eq]; positivity) (by norm_num)
        have hd := (div_le_div_of_nonneg_right hm hAlb_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hdenA_pos hdenA)
        have hm6 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 6)
        exact hm6.trans_eq (by ring)
      refine h1.trans ?_
      dsimp only [poleFac12]
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * 600001 * onePlusG12) (b := denomA) hApos) hS12.le
      exact (le_of_eq (by push_cast; field_simp [hS12.ne', hdenA_pos.ne']; ring)).trans hc
    have hrew0 : (Cq * (((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) * Real.sqrt (x : ℝ))) / ((x : ℝ) / 6) =
        Cq * (((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) * (Real.sqrt (x : ℝ) / ((x : ℝ) / 6))) := by ring
    rw [hrew0]
    have hfac_nn : 0 ≤ (600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb := by rw [hgU_eq]; positivity
    have hm1 := mul_le_mul hCq (mul_le_mul_of_nonneg_left hsq_div hfac_nn)
      (mul_nonneg hfac_nn (by positivity)) (by rw [hc12, heCR]; positivity)
    have hrew1 : (c12R * eCR) * (((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb) * (6 * Real.exp (-(lo16 : ℝ) / 32))) =
        (c12R * (6 * ((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb))) * (eCR * Real.exp (-(lo16 : ℝ) / 32)) := by ring
    rw [hrew1] at hm1
    have hcp : c12R * (6 * ((600000 + 1 / 16 : ℝ) * (1 + gU) / A_lb)) ≤ (divCeil (c12 * poleFac12) S12 : ℝ) / (S12 : ℝ) :=
      mul12_ceil_le (by rw [hc12]; positivity) (by positivity) (le_of_eq hc12) hpf
    exact hm1.trans (mul12_ceil_le (by rw [hc12]; positivity) (by rw [heCR]; positivity) hcp hpole_exp)
  rw [mul_add, add_div]
  simp only [Nat.cast_add, add_div]
  linarith
theorem evalOrdBandNat_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hreg : RegimeSnapValid cfg) {sn : SnapCert} (hsn : sn ∈ cfg.snaps)
    {x lo16 hi16 : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ))
    (hVpos : 0 < sn.volLB12) (isSq : Bool) (b : OrdBandCert) {m12 f12 : ℕ}
    (hzA : sn.jz * cfg.step16 ≤ b.kA16)
    (heval : evalOrdBandNat cfg.step16 lo16 hi16 sn.volLB12 isSq sn b = some (m12, f12)) :
    ∃ ob : OrdBand,
      ob.A = CellSpec.cut b.kA16 ∧ ob.B = CellSpec.cut b.kB16 ∧
      OrdBandValid (exactDeg cfg.step16) (CellSpec.cut (sn.jz * cfg.step16)) ((cfg.step16 : ℝ) / 16) isSq ob ∧
      (if isSq then ordSqBandMain ob else ordQBandMain ob) ≤ (m12 : ℝ) / (S12 : ℝ) ∧
      (if isSq then ordSqBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((hi16 : ℝ) / 16) (x : ℝ) ob
       else ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((hi16 : ℝ) / 16) (x : ℝ) ob) /
        (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
      (if isSq then ordSqBandFeePole (x : ℝ) ob else ordQBandFeePole (x : ℝ) ob) / ((x : ℝ) / 6) ≤
        (f12 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  unfold evalOrdBandNat at heval
  cases hdc : ordBandDensityAndCard b.kA16 b.kB16 with
  | none => simp [hdc] at heval
  | some dc =>
    rcases dc with ⟨bUB, c12, cExp64⟩
    cases hgp : lookupGap? sn true b.K with
    | none => simp [hdc, hgp] at heval
    | some gU =>
      cases hm0 : lookupM0? sn true b.K with
      | none => simp [hdc, hgp, hm0] at heval
      | some md =>
        rcases md with ⟨m0, d0⟩
        simp only [hdc, hgp, hm0] at heval
        set kh16 := b.K * cfg.step16
        set mLog16 := if isSq then 2 * b.kB16 else b.kB16
        by_cases h46 : mLog16 + kh16 ≤ 73600
        · rw [show (!(decide (mLog16 + kh16 ≤ 73600))) = false by simp [h46], ite_eq_right (by decide)] at heval
          by_cases hcap : cExp64 + 4 * kh16 < 2 * lo16 + 65536
          · rw [show (!(decide (cExp64 + 4 * kh16 < 2 * lo16 + 65536))) = false by simp [hcap], ite_eq_right (by decide)] at heval
            have heq := Prod.mk.inj (Option.some.inj heval)
            obtain ⟨hk72, hkAB, hdens, hcard⟩ := ordBandDensityAndCard_sound H hdc
            obtain ⟨qg, hqg_m, hqg_u, hqg_k, hqg_l⟩ := lookupGap_mem hgp
            obtain ⟨qm, hqm_m, hqm_u, hqm_k, hqm_M, hqm_D⟩ := lookupM0_mem hm0
            have hsn_v := hreg.2 sn hsn
            have hgap_b := hsn_v.2.2.1 qg hqg_m
            rw [hqg_u, hqg_k, hqg_l] at hgap_b
            have hm0_b := hsn_v.2.2.2.1 qm hqm_m
            rw [hqm_u, hqm_k, hqm_M, hqm_D] at hm0_b
            let ob : OrdBand :=
              { A := CellSpec.cut b.kA16
                B := CellSpec.cut b.kB16
                K := b.K
                Bq := (bUB : ℝ) / (S12 : ℝ)
                Cq := ((c12 : ℝ) / (S12 : ℝ)) * Real.exp ((cExp64 : ℝ) / 64)
                qHiLog := (b.kB16 : ℝ) / 16
                gU := (gU : ℝ) / (S : ℝ)
                M0 := ((m0 : ℝ) / (S : ℝ)) * Real.exp ((b.K : ℝ) * ((cfg.step16 : ℝ) / 16))
                L0 := ((d0 : ℝ) / (S : ℝ)) * Real.exp ((b.K : ℝ) * ((cfg.step16 : ℝ) / 16)) }
            have hA_ge : 90 ≤ CellSpec.cut b.kA16 := cut_ge_90_of_ge_72 hk72
            have haLb_le : (if b.kA16 ≤ 272 then SmallArithmetic.gridCut b.kA16 else 24154952) ≤ CellSpec.cut b.kA16 :=
              cut_ge_gridCut_or_24M hk72
            have haLb_90 : 90 ≤ (if b.kA16 ≤ 272 then SmallArithmetic.gridCut b.kA16 else 24154952) := by
              by_cases h272 : b.kA16 ≤ 272
              · rw [ite_eq_left h272, ← SmallArithmetic.gridCut_eq (by change 72 ≤ b.kA16; omega) (by change b.kA16 ≤ 272; omega)]; exact hA_ge
              · rw [ite_eq_right h272]; omega
            generalize haLb_def : (if b.kA16 ≤ 272 then SmallArithmetic.gridCut b.kA16 else 24154952) = aLb at heq haLb_le haLb_90
            have hlogB : Real.log (CellSpec.cut b.kB16 : ℝ) ≤ (b.kB16 : ℝ) / 16 := by
              have hfl : (CellSpec.cut b.kB16 : ℝ) ≤ Real.exp ((b.kB16 : ℝ) / 16) := by
                unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
              exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < CellSpec.cut b.kB16 by have := cut_mono_16 hkAB.le; omega))).mpr hfl
            have hKh_4600 : (if isSq = true then 2 * ((b.kB16 : ℝ) / 16) else (b.kB16 : ℝ) / 16) +
                (b.K : ℝ) * ((cfg.step16 : ℝ) / 16) ≤ 4600 := by
              have h46R : ((mLog16 + kh16 : ℕ) : ℝ) ≤ 73600 := by exact_mod_cast h46
              cases isSq <;> simp only [mLog16, kh16, Bool.false_eq_true, ↓reduceIte] at h46R ⊢ <;>
                push_cast at h46R <;> linarith
            have hob_val : OrdBandValid (exactDeg cfg.step16) (CellSpec.cut (sn.jz * cfg.step16)) ((cfg.step16 : ℝ) / 16) isSq ob :=
              ⟨cut_mono_16 hzA, by positivity, hdens, hcard, hlogB, hKh_4600, hgap_b, hm0_b.1, hm0_b.2⟩
            refine ⟨ob, rfl, rfl, hob_val, ?_, ?_⟩
            ·
              have h1g : 1 + (gU : ℝ) / (S : ℝ) ≤ ((S12 + divCeil (gU * S12) S : ℕ) : ℝ) / (S12 : ℝ) := by
                rw [Nat.cast_add, add_div, div_self hS12.ne']
                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gU * S12) (b := S) S_pos) hS12.le
                have hrew : (gU : ℝ) / (S : ℝ) = ((gU * S12 : ℕ) : ℝ) / (S : ℝ) / (S12 : ℝ) := by
                  push_cast; field_simp [hS.ne', hS12.ne']
                rw [hrew]; linarith
              have hraw : ((bUB : ℝ) / (S12 : ℝ)) * (1 + (gU : ℝ) / (S : ℝ)) ≤
                  (divCeil (bUB * (S12 + divCeil (gU * S12) S)) S12 : ℝ) / (S12 : ℝ) :=
                mul12_ceil_le (by positivity) (by positivity) le_rfl h1g
              rw [← heq.1]
              cases isSq
              · simpa only [Bool.false_eq_true, ↓reduceIte, ordQBandMain, ob] using hraw
              · simp only [↓reduceIte, ordSqBandMain, ob]
                have hdiv : ((bUB : ℝ) / (S12 : ℝ) / (CellSpec.cut b.kA16 : ℝ)) * (1 + (gU : ℝ) / (S : ℝ)) ≤
                    (divCeil (bUB * (S12 + divCeil (gU * S12) S)) S12 : ℝ) / (S12 : ℝ) / (aLb : ℝ) := by
                  rw [div_mul_eq_mul_div]
                  exact (div_le_div_of_nonneg_right hraw (by positivity)).trans
                    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < aLb by omega)) (by exact_mod_cast haLb_le))
                refine hdiv.trans ?_
                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := divCeil (bUB * (S12 + divCeil (gU * S12) S)) S12) (b := aLb) (by omega)) hS12.le
                exact (le_of_eq (by rw [div_right_comm])).trans hc
            ·
              have hkh_eq : (b.K : ℝ) * ((cfg.step16 : ℝ) / 16) = (kh16 : ℝ) / 16 := by dsimp [kh16]; push_cast; ring
              rw [← heq.2]
              cases isSq
              · simp only [Bool.false_eq_true, ↓reduceIte, ordQBandFeeNoPole, ordQBandFeePole, ob]
                have hfr := ordBand_fee_ratio_le (x := x) (h := (cfg.step16 : ℝ) / 16) (hi := (hi16 : ℝ) / 16)
                  (V_lb := (sn.volLB12 : ℝ) / (S12 : ℝ))
                  (Cq := ((c12 : ℝ) / (S12 : ℝ)) * Real.exp ((cExp64 : ℝ) / 64)) (c12R := (c12 : ℝ) / (S12 : ℝ))
                  (eCR := Real.exp ((cExp64 : ℝ) / 64))
                  (M0 := ((m0 : ℝ) / (S : ℝ)) * Real.exp ((kh16 : ℝ) / 16))
                  (L0 := ((d0 : ℝ) / (S : ℝ)) * Real.exp ((kh16 : ℝ) / 16))
                  (m0R := (m0 : ℝ) / (S : ℝ)) (d0R := (d0 : ℝ) / (S : ℝ))
                  (eKR := Real.exp ((kh16 : ℝ) / 16))
                  (gU := (gU : ℝ) / (S : ℝ))
                  (A_lb := (CellSpec.cut b.kA16 : ℝ)) (mLog := (b.kB16 : ℝ) / 16)
                  (lo16 := lo16) (hi16 := hi16) (kh16 := kh16) (step16 := cfg.step16)
                  (cExp64 := cExp64) (c12 := c12) (m0 := m0) (d0 := d0) (gUN := gU)
                  (denomA := aLb) (_aLb := aLb) (V_lbN := sn.volLB12) (mLog16 := b.kB16)
                  hS12 hS hVpos (by omega) hlo (by omega) rfl rfl rfl rfl rfl
                  (by positivity) le_rfl rfl rfl (by positivity) (by positivity) le_rfl le_rfl rfl rfl rfl
                  (by exact_mod_cast haLb_le) (by omega) (by omega) (by omega)
                simpa only [mLog16, Bool.false_eq_true, ↓reduceIte, hkh_eq] using hfr
              · simp only [↓reduceIte, ordSqBandFeeNoPole, ordSqBandFeePole, ob]
                have hden_sq : ((aLb * (aLb - 1) : ℕ) : ℝ) ≤ (CellSpec.cut b.kA16 : ℝ) * ((CellSpec.cut b.kA16 : ℝ) - 1) := by
                  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ aLb), Nat.cast_one]
                  have hleR : (aLb : ℝ) ≤ (CellSpec.cut b.kA16 : ℝ) := by exact_mod_cast haLb_le
                  have haR : (90 : ℝ) ≤ (aLb : ℝ) := by exact_mod_cast haLb_90
                  exact mul_le_mul hleR (by linarith) (by linarith) (by linarith)
                have hfr := ordBand_fee_ratio_le (x := x) (h := (cfg.step16 : ℝ) / 16) (hi := (hi16 : ℝ) / 16)
                  (V_lb := (sn.volLB12 : ℝ) / (S12 : ℝ))
                  (Cq := ((c12 : ℝ) / (S12 : ℝ)) * Real.exp ((cExp64 : ℝ) / 64)) (c12R := (c12 : ℝ) / (S12 : ℝ))
                  (eCR := Real.exp ((cExp64 : ℝ) / 64))
                  (M0 := ((m0 : ℝ) / (S : ℝ)) * Real.exp ((kh16 : ℝ) / 16))
                  (L0 := ((d0 : ℝ) / (S : ℝ)) * Real.exp ((kh16 : ℝ) / 16))
                  (m0R := (m0 : ℝ) / (S : ℝ)) (d0R := (d0 : ℝ) / (S : ℝ))
                  (eKR := Real.exp ((kh16 : ℝ) / 16))
                  (gU := (gU : ℝ) / (S : ℝ))
                  (A_lb := (CellSpec.cut b.kA16 : ℝ) * ((CellSpec.cut b.kA16 : ℝ) - 1))
                  (mLog := 2 * ((b.kB16 : ℝ) / 16))
                  (lo16 := lo16) (hi16 := hi16) (kh16 := kh16) (step16 := cfg.step16)
                  (cExp64 := cExp64) (c12 := c12) (m0 := m0) (d0 := d0) (gUN := gU)
                  (denomA := aLb * (aLb - 1)) (_aLb := aLb) (V_lbN := sn.volLB12) (mLog16 := 2 * b.kB16)
                  hS12 hS hVpos (Nat.mul_pos (by omega) (by omega)) hlo (by omega) rfl rfl rfl
                  (by push_cast; ring) rfl
                  (by positivity) le_rfl rfl rfl (by positivity) (by positivity) le_rfl le_rfl rfl rfl rfl
                  hden_sq (by omega) (by omega) (by omega)
                simpa only [mLog16, ↓reduceIte, hkh_eq] using hfr
          · rw [show (!(decide (cExp64 + 4 * kh16 < 2 * lo16 + 65536))) = true by simp [hcap], ite_eq_left rfl] at heval; simp at heval
        · rw [show (!(decide (mLog16 + kh16 ≤ 73600))) = true by simp [h46], ite_eq_left rfl] at heval; simp at heval
theorem evalOrdBandListNat_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hreg : RegimeSnapValid cfg) {sn : SnapCert} (hsn : sn ∈ cfg.snaps)
    {x lo16 hi16 : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hVpos : 0 < sn.volLB12) (isSq : Bool) :
    ∀ (bs : List OrdBandCert) (curK endK mTot fTot : ℕ),
      evalOrdBandListNat cfg.step16 lo16 hi16 sn.volLB12 (sn.jz * cfg.step16) isSq sn curK endK bs = some (mTot, fTot) →
      ∃ obs : List OrdBand,
        BandsCover (CellSpec.cut curK) (CellSpec.cut endK) obs ∧
        (∀ ob ∈ obs, OrdBandValid (exactDeg cfg.step16) (CellSpec.cut (sn.jz * cfg.step16)) ((cfg.step16 : ℝ) / 16) isSq ob) ∧
        (obs.map (if isSq then ordSqBandMain else ordQBandMain)).sum ≤ (mTot : ℝ) / (S12 : ℝ) ∧
        (obs.map (if isSq then ordSqBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((hi16 : ℝ) / 16) (x : ℝ)
                  else ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((hi16 : ℝ) / 16) (x : ℝ))).sum /
          (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
        (obs.map (if isSq then ordSqBandFeePole (x : ℝ) else ordQBandFeePole (x : ℝ))).sum /
          ((x : ℝ) / 6) ≤ (fTot : ℝ) / (S12 : ℝ) := by
  intro bs
  induction bs with
  | nil =>
    intro curK endK mTot fTot h
    unfold evalOrdBandListNat at h
    split_ifs at h with heq
    · subst heq
      have hp := Prod.mk.inj (Option.some.inj h)
      rw [← hp.1, ← hp.2]
      refine ⟨[], rfl, (fun _ hm => nomatch hm), ?_, ?_⟩
      · cases isSq <;> simp
      · cases isSq <;> simp
  | cons b rest ih =>
    intro curK endK mTot fTot h
    unfold evalOrdBandListNat at h
    by_cases hcond : b.kA16 = curK ∧ sn.jz * cfg.step16 ≤ b.kA16 ∧ b.kA16 < b.kB16
    · rw [show (!(decide (b.kA16 = curK ∧ sn.jz * cfg.step16 ≤ b.kA16 ∧ b.kA16 < b.kB16))) = false by
          rw [decide_eq_true hcond]; rfl,
        ite_eq_right (by decide)] at h
      cases h1 : evalOrdBandNat cfg.step16 lo16 hi16 sn.volLB12 isSq sn b with
      | none => simp [h1] at h
      | some p1 =>
        rcases p1 with ⟨m1, f1⟩
        cases h2 : evalOrdBandListNat cfg.step16 lo16 hi16 sn.volLB12 (sn.jz * cfg.step16) isSq sn b.kB16 endK rest with
        | none => simp [h1, h2] at h
        | some p2 =>
          rcases p2 with ⟨ms, fs⟩
          simp only [h1, h2] at h
          have hp := Prod.mk.inj (Option.some.inj h)
          obtain ⟨ob, hA, hB, hval, hm1, hf1⟩ := evalOrdBandNat_sound H hreg hsn hx hlo hVpos isSq b hcond.2.1 h1
          obtain ⟨obs, hcov, hvals, hms, hfs⟩ := ih b.kB16 endK ms fs h2
          refine ⟨ob :: obs, ⟨hA.trans (congrArg CellSpec.cut hcond.1), hA ▸ hB ▸ cut_mono_16 hcond.2.2.le, hB ▸ hcov⟩,
            fun o ho => by rcases List.mem_cons.mp ho with rfl | ho'; exact hval; exact hvals o ho', ?_, ?_⟩
          · rw [← hp.1, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
            cases isSq <;> simpa using add_le_add hm1 hms
          · rw [← hp.2, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_div, add_div, Nat.cast_add, add_div]
            cases isSq <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf1 hfs ⊢ <;> linarith
    · rw [show (!(decide (b.kA16 = curK ∧ sn.jz * cfg.step16 ≤ b.kA16 ∧ b.kA16 < b.kB16))) = true by
          rw [decide_eq_false hcond]; rfl,
        ite_eq_left rfl] at h; simp at h
theorem list_getLast!_cons {α : Type*} [Inhabited α] {a : α} {l : List α} (h : l ≠ []) :
    (a :: l).getLast! = l.getLast! := by
  cases l with
  | nil => exact absurd rfl h
  | cons b t => rfl
private theorem sqTrivBandsAux_sound {kR : ℕ} :
    ∀ (anchors : List ℕ) (curK val : ℕ),
      72 ≤ curK → curK ≤ 272 →
      (∀ a ∈ anchors, a ≤ 272) →
      (anchors = [] → curK = 272) →
      (anchors ≠ [] → anchors.getLast! = 272) →
      sqTrivBandsAux anchors curK = some val →
      (∑ q ∈ (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut kR)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤
        (val : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  intro anchors
  induction anchors with
  | nil =>
    intro curK val _ _ _ heq _ h
    have hc272 := heq rfl; subst hc272
    dsimp only [sqTrivBandsAux] at h
    have hv := (Option.some.inj h).symm; subst hv
    have h24 : 24154952 ≤ CellSpec.cut 272 := SwitchedPrincipalBridgeProto.cut_ge_24M le_rfl
    have ht := sum_inv_prime_sq_totient_telescope (A := CellSpec.cut 272) (B := CellSpec.cut kR) (le_trans (by omega) h24)
    refine ht.trans ?_
    have hinv : (1 : ℝ) / (CellSpec.cut 272 : ℝ) ≤ 1 / (24154952 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h24)
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := S12) (b := 24154952) (by omega)) hS12.le
    exact hinv.trans ((le_of_eq (by push_cast; field_simp [hS12.ne'])).trans hc)
  | cons nxt rest ih =>
    intro curK val h72 h272 hall _ hlast h
    have hrest_all : ∀ a ∈ rest, a ≤ 272 := fun a ha => hall a (List.mem_cons_of_mem _ ha)
    have hnxt_le : nxt ≤ 272 := hall nxt List.mem_cons_self
    have hlast_r : rest ≠ [] → rest.getLast! = 272 := fun hne => by
      have hl := hlast (List.cons_ne_nil _ _)
      rw [list_getLast!_cons hne] at hl
      exact hl
    have hnil_r : rest = [] → nxt = 272 := fun hne => by
      have hl := hlast (List.cons_ne_nil _ _)
      simpa [hne] using hl
    dsimp only [sqTrivBandsAux] at h
    by_cases hle : nxt ≤ curK
    · rw [ite_eq_left hle] at h
      exact ih curK val h72 h272 hrest_all (fun hr => by have := hnil_r hr; omega) hlast_r h
    · rw [ite_eq_right hle] at h
      cases hd : bitmapDensitySumUB12 curK nxt with
      | none => simp [hd] at h
      | some bUB =>
        cases hr : sqTrivBandsAux rest nxt with
        | none => simp [hd, hr] at h
        | some tl =>
          simp only [hd, hr] at h
          have hv := (Option.some.inj h).symm; subst hv
          have hdens := (bitmapDensitySumUB12_sound hd).2.2.2
          have hA90 : 90 ≤ CellSpec.cut curK := cut_ge_90_of_ge_72 h72
          have hcutA : CellSpec.cut curK = SmallArithmetic.gridCut curK :=
            SmallArithmetic.gridCut_eq (by change 72 ≤ curK; omega) (by change curK ≤ 272; omega)
          have hband := sum_inv_prime_sq_totient_band_le (by omega : 2 ≤ CellSpec.cut curK) hdens
          have hband_le : (bUB : ℝ) / (S12 : ℝ) / (CellSpec.cut curK : ℝ) ≤
              (divCeil bUB (SmallArithmetic.gridCut curK) : ℝ) / (S12 : ℝ) := by
            rw [hcutA]
            have hgPos : 0 < SmallArithmetic.gridCut curK := by omega
            have hc := div_le_div_of_nonneg_right (divCeil_sound (a := bUB) (b := SmallArithmetic.gridCut curK) hgPos) hS12.le
            exact (le_of_eq (by rw [div_right_comm])).trans hc
          have htail := ih nxt tl (by omega) hnxt_le hrest_all hnil_r hlast_r hr
          by_cases hkr : nxt ≤ kR
          · have hsp : (∑ q ∈ (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut kR)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) =
                (∑ q ∈ (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut nxt)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) +
                (∑ q ∈ (Finset.Ioc (CellSpec.cut nxt) (CellSpec.cut kR)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) := by
              have hu : (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut kR)).filter Nat.Prime =
                  (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut nxt)).filter Nat.Prime ∪
                  (Finset.Ioc (CellSpec.cut nxt) (CellSpec.cut kR)).filter Nat.Prime := by
                have h1 := cut_mono_16 (by omega : curK ≤ nxt)
                have h2 := cut_mono_16 hkr
                ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
                constructor
                · rintro ⟨⟨ha, hb⟩, hp⟩
                  by_cases hm : q ≤ CellSpec.cut nxt
                  · exact Or.inl ⟨⟨ha, hm⟩, hp⟩
                  · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
                · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
                  · exact ⟨⟨ha, hb.trans h2⟩, hp⟩
                  · exact ⟨⟨h1.trans_lt ha, hb⟩, hp⟩
              have hdisj : Disjoint ((Finset.Ioc (CellSpec.cut curK) (CellSpec.cut nxt)).filter Nat.Prime)
                  ((Finset.Ioc (CellSpec.cut nxt) (CellSpec.cut kR)).filter Nat.Prime) := by
                refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
              rw [hu, Finset.sum_union hdisj]
            rw [hsp, Nat.cast_add, add_div]
            exact add_le_add (hband.trans hband_le) htail
          · have hsub : (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut kR)).filter Nat.Prime ⊆
                (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut nxt)).filter Nat.Prime := fun q hq => by
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
              exact ⟨⟨hq.1.1, hq.1.2.trans (cut_mono_16 (by omega))⟩, hq.2⟩
            have hle_sum : (∑ q ∈ (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut kR)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤
                ∑ q ∈ (Finset.Ioc (CellSpec.cut curK) (CellSpec.cut nxt)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            rw [Nat.cast_add, add_div]
            exact (hle_sum.trans (hband.trans hband_le)).trans (le_add_of_nonneg_right (by positivity))
theorem sqTrivMainNat12_sound {kAtriv16 kR16 val : ℕ}
    (h : sqTrivMainNat12 kAtriv16 = some val) :
    (∑ q ∈ (Finset.Ioc (CellSpec.cut kAtriv16) (CellSpec.cut kR16)).filter Nat.Prime, (1 : ℝ) / ((q ^ 2).totient : ℝ)) ≤
      (val : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold sqTrivMainNat12 at h
  by_cases h272 : 272 ≤ kAtriv16
  · rw [ite_eq_left h272] at h
    have hv := (Option.some.inj h).symm; subst hv
    have h24 : 24154952 ≤ CellSpec.cut kAtriv16 := SwitchedPrincipalBridgeProto.cut_ge_24M h272
    have ht := sum_inv_prime_sq_totient_telescope (A := CellSpec.cut kAtriv16) (B := CellSpec.cut kR16) (by omega)
    have hA_lb : Real.exp ((kAtriv16 : ℝ) / 16) / 2 ≤ (CellSpec.cut kAtriv16 : ℝ) := by
      have hgt : Real.exp ((kAtriv16 : ℝ) / 16) - 1 < (CellSpec.cut kAtriv16 : ℝ) := by
        unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kAtriv16 : ℝ) / 16))]
      have h24R : (24154952 : ℝ) ≤ (CellSpec.cut kAtriv16 : ℝ) := by exact_mod_cast h24
      linarith
    have hinv : 1 / (CellSpec.cut kAtriv16 : ℝ) ≤ 2 * Real.exp (-(kAtriv16 : ℝ) / 16) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by exact_mod_cast (show 0 < CellSpec.cut kAtriv16 by omega)) (Real.exp_pos _)]
      linarith
    have he := expUB64_sound (4 * kAtriv16)
    have harg : -((4 * kAtriv16 : ℕ) : ℝ) / 64 = -(kAtriv16 : ℝ) / 16 := by push_cast; ring
    rw [harg] at he
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ht.trans (hinv.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  · rw [ite_eq_right h272] at h
    by_cases h72 : 72 ≤ kAtriv16
    · rw [ite_eq_left h72] at h
      exact sqTrivBandsAux_sound [155, 184, 221, 272] kAtriv16 val h72 (by omega)
        (by decide) (by intro hc; simp at hc) (by intro _; decide) h
    · rw [ite_eq_right h72] at h; simp at h
end MidZoneOrdCheck
