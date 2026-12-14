import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
private theorem oddComps105_eq_mods26 : Task4791Analytic.oddComps105 = mods26 := rfl
private theorem oddComps105_dvd_wheel43 {q : ℕ} (hq : q ∈ Task4791Analytic.oddComps105) : q ∣ wheel43 := by
  simp only [Task4791Analytic.oddComps105, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem rho_eq_rho43 {q : ℕ} (hq : q ∈ mods26) : Task4791Rank.rho q = rho43 q := by
  have hphi := phi26_eq_totient hq
  have hq_pos : 0 < q := by
    simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hphi_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  unfold Task4791Rank.rho Task4791Rank.denominator rho43
  rw [hphi]; push_cast
  field_simp [hphi_ne]
  norm_num [Task4791Rank.numerator, Task4791Rank.primorial43, rho43Num, rho43Den]
def principalModRawOK (tk nCells q : ℕ) (slackBands : List ℕ)
    (tw : TierWords tk) (wbs : List ℕ) (pr : PrimResult) : Bool :=
  let phiQ := phi26 q; let pen := Task4791Analytic.resPenNum q; let Dlong := longD q
  let R := (tierR tk : ℕ); let cc := tierCC tk; let cap := orbitCap tk
  let uCap := 420 * R * 11200500000000; let netCap := netBudgetCapOf tk
  let sqCap := sqrtUnitCapOf tk; let cenCap := centerCapOf tk
  let nzCap := 420 * (tierJ0 tk + tierStride tk * cc + 1) * 1547
  let l14Cap := 5880 * (tierJ0 tk + tierStride tk * cc + 1)
  let maxSl := listMax slackBands
  let loPosCap := uCap + (phiQ * (1386295 + pen)) * sqCap + (phiQ * Dlong) * nzCap
  let loNegCap := phiQ * netCap + cenCap
  let hiPosCap := uCap + phiQ * netCap
  let hiNegCap := (phiQ * 1386295) * sqCap + cenCap + (phiQ * Dlong) * nzCap + phiQ * l14Cap
  if decide (nCells ≤ cc ∧ slackBands.length = (tierLens tk).length ∧
      uCap < 1 <<< 128 ∧ netCap < 1 <<< 128 ∧ sqCap < 1 <<< 128 ∧ cenCap < 1 <<< 128 ∧
      nzCap < 1 <<< 128 ∧ l14Cap < 1 <<< 128 ∧ maxSl * 3350000 < 1 <<< 128 ∧
      loPosCap + 2 * cap + maxSl * 3350000 < 1 <<< 127 ∧ 2 * cap + loNegCap < 1 <<< 127 ∧
      2 * cap + hiNegCap + maxSl * 3350000 < 1 <<< 127 ∧ hiPosCap + 2 * cap < 1 <<< 127) then
    load (repeatBits 128 nCells 1) fun o =>
    load ((1 <<< (128 * nCells)) - 1) fun m =>
    load (stitchBandsF 128 (tierLens tk) wbs slackBands) fun slW =>
    load ((tw.u420RW &&& m) + (phiQ * (1386295 + pen)) * (tw.sqrtUnitHiW &&& m) + (phiQ * Dlong) * (tw.nzLogLoW &&& m)) fun loPos =>
    load (phiQ * (tw.netBudgetLoW &&& m) + (tw.centerLoW &&& m)) fun loNeg =>
    load ((tw.l420RW &&& m) + phiQ * (tw.netBudgetLoW &&& m)) fun hiPos =>
    load ((phiQ * 1386295) * (tw.sqrtUnitHiW &&& m) + (tw.centerHiW &&& m) + (phiQ * Dlong) * (tw.nzLogHiW &&& m) + phiQ * (tw.log14HiW &&& m)) fun hiNeg =>
    load (pr.pL &&& m) fun pL0 => load (pr.nL &&& m) fun nL0 =>
    load ((pr.pH >>> 128) &&& m) fun pH0 => load ((pr.nH >>> 128) &&& m) fun nH0 =>
      allLeWithO 128 o (loPos + nL0 + (slW &&& m)) (pL0 + loNeg) &&
      allLeWithO 128 o (pH0 + hiNeg + ((slW >>> 128) &&& m)) (hiPos + nH0)
  else false
private theorem principalModRawOK_sound {tk nCells q : ℕ} (htk : tk < 4) (hq : q ∈ mods26)
    (slackBands : List ℕ)
    (hok : principalModRawOK tk nCells q slackBands (twValOf tk) (wbsValOf tk) (primResValOf tk) = true) :
    principalModOK (bwOf tk) (primOf tk) 1 nCells q (longD q) slackBands = true := by
  have hphi := phi26_eq_totient hq
  have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
  have hcc : (tierOf tk).cellCount = tierCC tk := by interval_cases tk <;> rfl
  have hlen : (bwOf tk).lens = tierLens tk := by interval_cases tk <;> rfl
  have hwbs : (bwOf tk).wbs = wbsValOf tk := by interval_cases tk <;> rfl
  have hmaxW : (bwOf tk).maxW = 3350000 := by interval_cases tk <;> rfl
  have hcap : (primOf tk).cap = orbitCap tk := by interval_cases tk <;> rfl
  have htw : (tierOf tk).u420RW = (twValOf tk).u420RW ∧ (tierOf tk).l420RW = (twValOf tk).l420RW ∧
      (tierOf tk).netBudgetLoW = (twValOf tk).netBudgetLoW ∧ (tierOf tk).sqrtUnitHiW = (twValOf tk).sqrtUnitHiW ∧
      (tierOf tk).centerLoW = (twValOf tk).centerLoW ∧ (tierOf tk).centerHiW = (twValOf tk).centerHiW ∧
      (tierOf tk).nzLogLoW = (twValOf tk).nzLogLoW ∧ (tierOf tk).nzLogHiW = (twValOf tk).nzLogHiW ∧
      (tierOf tk).log14HiW = (twValOf tk).log14HiW := by interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcaps : (tierOf tk).u420RCap = 420 * (tierR tk : ℕ) * 11200500000000 ∧
      (tierOf tk).l420RCap = 420 * (tierR tk : ℕ) * 11200500000000 ∧
      (tierOf tk).netBudgetCap = netBudgetCapOf tk ∧ (tierOf tk).sqrtUnitCap = sqrtUnitCapOf tk ∧
      (tierOf tk).centerCap = centerCapOf tk ∧ (tierOf tk).nzLogCap = 420 * (tierJ0 tk + tierStride tk * tierCC tk + 1) * 1547 ∧
      (tierOf tk).log14Cap = 5880 * (tierJ0 tk + tierStride tk * tierCC tk + 1) := by
    interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpr : (primOf tk).pL = (primResValOf tk).pL ∧ (primOf tk).nL = (primResValOf tk).nL ∧
      (primOf tk).pH = (primResValOf tk).pH ∧ (primOf tk).nH = (primResValOf tk).nH ∧
      (primOf tk).bpL = 0 ∧ (primOf tk).bnL = 0 ∧ (primOf tk).bpH = 0 ∧ (primOf tk).bnH = 0 := by
    interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold principalModRawOK at hok; dsimp only at hok
  split_ifs at hok with hcond
  have hn20 : nCells < 2 ^ 20 := by
    have hle : nCells ≤ tierCC tk := (of_decide_eq_true hcond).1
    have h20 : tierCC tk < 2 ^ 20 := by interval_cases tk <;> decide
    omega
  simp only [load_eq, stitchBandsF_eq, allLeWithO_rep_eq (w := 128) (by decide)] at hok
  unfold principalModOK RefTier.phiLoPosW RefTier.phiLoNegW RefTier.phiHiPosW RefTier.phiHiNegW
    RefTier.phiLoPosCap RefTier.phiLoNegCap RefTier.phiHiPosCap RefTier.phiHiNegCap
  dsimp only
  rw [← hphi, hnw, hcc, hlen, hwbs, hmaxW, hcap, htw.1, htw.2.1, htw.2.2.1, htw.2.2.2.1, htw.2.2.2.2.1,
    htw.2.2.2.2.2.1, htw.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.2,
    hcaps.1, hcaps.2.1, hcaps.2.2.1, hcaps.2.2.2.1, hcaps.2.2.2.2.1, hcaps.2.2.2.2.2.1, hcaps.2.2.2.2.2.2,
    hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1, hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2]
  simp only [Nat.one_mul, Nat.zero_and, Nat.zero_shiftRight, Nat.add_zero, Nat.one_shiftLeft] at hcond hok ⊢
  rw [ite_eq_left (by
    simp only [decide_eq_true_eq] at hcond ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hcond
    exact ⟨a1, a2, a3, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩)]
  exact hok
def envItemsOK {tk : ℕ} (q : ℕ) (items : List (EnvOrbit tk × (ℕ → ℕ × Bool))) (slackBands : List ℕ) : Bool :=
  let cop := (List.range q).filter (fun a => decide (a.Coprime q))
  let phiQ := (phi26 q : ℤ)
  items.all (fun it => decide (it.1.f ∣ q)) &&
  cop.all (fun a => items.all (fun it => decide ((it.2 a).1 < it.1.rows.length))) &&
  cop.all (fun a => cop.all (fun c =>
    let tot : ℤ := 1 + (items.map fun it =>
      let p := it.2 a; let w := traceWeightList it.1.S it.1.f it.1.ind (it.1.rows.getD p.1 []) c
      if p.2 then -w else w).sum
    decide (tot = if a = c then phiQ else 0))) &&
  cop.all (fun a => (List.range 8).all (fun b =>
    decide ((items.map fun it => (it.1.thetaRows.getD (it.2 a).1 []).getD b 0).sum ≤ slackBands.getD b 0)))
private theorem list_map_attach {α β : Type*} (l : List α) (f : ∀ x ∈ l, β) (g : α → β)
    (h : ∀ x (hx : x ∈ l), f x hx = g x) :
    l.attach.map (fun ⟨x, hx⟩ => f x hx) = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, h a (List.mem_cons_self ..)]
    congr 1; exact ih (fun x hx => f x (List.mem_cons_of_mem _ hx)) (fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem lowBand_of_env {tk nCells q : ℕ} (htk : tk < 4) (hnPos : 0 < nCells)
    (hq : q ∈ Task4791Analytic.oddComps105)
    (hhi : Task4791Analytic.highCut q ≤ Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * nCells)))
    (slackBands : List ℕ)
    (hPrin : principalModRawOK tk nCells q slackBands (twValOf tk) (wbsValOf tk) (primResValOf tk) = true)
    (items : List (EnvOrbit tk × (ℕ → ℕ × Bool)))
    (hEnv : envItemsOK q items slackBands = true) :
    LowBandPsiOK q := by
  have hqM : q ∈ mods26 := oddComps105_eq_mods26 ▸ hq
  have hphi := phi26_eq_totient hqM
  have hB : (tierOf tk).B = 1000000000 := by interval_cases tk <;> rfl
  unfold envItemsOK at hEnv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hEnv
  obtain ⟨⟨⟨hdvd, hplt⟩, horth⟩, hbud⟩ := hEnv
  have hHW : HalfWBound tk := fun k hk1 hk7 b hb => count_one_lt_halfW htk hk1 hk7 hb
  let mkEntry : ∀ it ∈ items, ModOrbitEntry (tierOf tk) (bwOf tk) 1 q := fun it hit => by
    let O := Classical.choose (it.1.sound hHW)
    have hO := Classical.choose_spec (it.1.sound hHW)
    exact
      { O := O, hfq := hO.1 ▸ hdvd it hit, rows := it.1.rows, thetaRows := it.1.thetaRows
        env := hO.2.2.2, pick := it.2
        pick_lt := fun a ha hca => hplt a (List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩) it hit }
  let entries := items.attach.map fun ⟨it, hit⟩ => mkEntry it hit
  have hOrtho : orthoEnvOK entries = true := by
    unfold orthoEnvOK
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun c hc => decide_eq_true ?_
    have h := horth a ha c hc; rw [hphi] at h; rw [← h]; congr 1; congr 1
    simp only [entries, List.map_map]
    exact list_map_attach items (fun it hit => let p := (mkEntry it hit).pick a
      let w := traceWeightList (mkEntry it hit).O.S (mkEntry it hit).O.f (mkEntry it hit).O.ind ((mkEntry it hit).rows.getD p.1 []) c
      if p.2 then -w else w)
      (fun it => let p := it.2 a; let w := traceWeightList it.1.S it.1.f it.1.ind (it.1.rows.getD p.1 []) c; if p.2 then -w else w)
      (fun it hit => by dsimp only [mkEntry]; have hO := Classical.choose_spec (it.1.sound hHW); rw [hO.1, hO.2.1, hO.2.2.1])
  have hBud : bandBudgetOK (bwOf tk).lens.length entries slackBands = true := by
    have hl8 : (bwOf tk).lens.length = 8 := by interval_cases tk <;> decide
    rw [hl8]; unfold bandBudgetOK
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => decide_eq_true ?_
    have h := hbud a ha b hb
    have hmap : entries.map (fun E => (E.thetaRows.getD (E.pick a).1 []).getD b 0) =
        items.map (fun it => (it.1.thetaRows.getD (it.2 a).1 []).getD b 0) := by
      simp only [entries, List.map_map]
      exact list_map_attach items (fun it hit => ((mkEntry it hit).thetaRows.getD ((mkEntry it hit).pick a).1 []).getD b 0)
        (fun it => (it.1.thetaRows.getD (it.2 a).1 []).getD b 0) (fun _ _ => rfl)
    rw [hmap]; exact h
  exact modulus_of_orbit_env_8band (bwOf tk) (primOf tk) (by decide) hnPos hq (oddComps105_dvd_wheel43 hq)
    (tier_node0_le htk) (tier_node_eq htk nCells ▸ hhi)
    (rho_eq_rho43 hqM ▸ errorBound_all hqM) (by unfold uniform; positivity)
    (by rw [hB]; exact rho_eq_rho43 hqM ▸ endpoint_all hqM)
    (by unfold endpointError; positivity) (longD_ok hqM) slackBands
    (principalModRawOK_sound htk hqM slackBands hPrin) entries hOrtho hBud
def directAccumRawF (m : ℕ) (bias : ℕ × ℕ × ℕ × ℕ) (a : ℕ) (isHi : Bool) :
    List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool)) → ℕ × ℕ
  | [] => (0, 0)
  | (qs, pick) :: rest =>
    let p := pick a
    loadPair (if isHi then rowCombWF (qs.map (·.2.2.1)) (qs.map (·.2.2.2)) bias.2.2.1 bias.2.2.2 p.1
               else rowCombWF (qs.map (·.1)) (qs.map (·.2.1)) bias.1 bias.2.1 p.1) fun c =>
    load (if isHi then (c.1 >>> 128) &&& m else c.1 &&& m) fun r1 =>
    load (if isHi then (c.2 >>> 128) &&& m else c.2 &&& m) fun r2 =>
    loadPair (directAccumRawF m bias a isHi rest) fun tail =>
      if p.2 then (r2 + tail.1, r1 + tail.2) else (r1 + tail.1, r2 + tail.2)
def directItemsOrthoOK {tk : ℕ} (q : ℕ) (items : List (DirectOrbit tk × (ℕ → List ℤ × Bool))) : Bool :=
  let cop := (List.range q).filter (fun a => decide (a.Coprime q))
  let phiQ := (phi26 q : ℤ)
  items.all (fun it => decide (it.1.f ∣ q)) &&
  cop.all (fun a => items.all (fun it => decide ((it.2 a).1.length = it.1.S.d))) &&
  cop.all (fun a => cop.all (fun c =>
    let tot : ℤ := 1 + (items.map fun it =>
      let p := it.2 a; let w := traceWeightList it.1.S it.1.f it.1.ind p.1 c
      if p.2 then -w else w).sum
    decide (tot = if a = c then phiQ else 0)))
def loadDirectItems {α : Type} :
    List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool)) →
    (List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool)) → α) → α
  | [], k => k []
  | (qs, pick) :: rest, k =>
    loadQuadList qs fun qs' => loadDirectItems rest fun rest' => k ((qs', pick) :: rest')
theorem loadDirectItems_eq {α : Type} :
    ∀ (xs : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) (k : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool)) → α),
      loadDirectItems xs k = k xs
  | [], _ => rfl
  | (qs, pick) :: rest, k => by unfold loadDirectItems; rw [loadQuadList_eq, loadDirectItems_eq]
def directModRawOK (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)
    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) : Bool :=
  let phiQ := phi26 q; let pen := Task4791Analytic.resPenNum q; let Dlong := longD q
  let R := (tierR tk : ℕ); let cc := tierCC tk; let cap := orbitCap tk
  let uCap := 420 * R * 11200500000000; let netCap := netBudgetCapOf tk
  let sqCap := sqrtUnitCapOf tk; let cenCap := centerCapOf tk
  let nzCap := 420 * (tierJ0 tk + tierStride tk * cc + 1) * 1547
  let l14Cap := 5880 * (tierJ0 tk + tierStride tk * cc + 1)
  let loPosCap := uCap + (phiQ * (1386295 + pen)) * sqCap + (phiQ * Dlong) * nzCap
  let loNegCap := phiQ * netCap + cenCap
  let hiPosCap := uCap + phiQ * netCap
  let hiNegCap := (phiQ * 1386295) * sqCap + cenCap + (phiQ * Dlong) * nzCap + phiQ * l14Cap
  if decide (nCells ≤ cc ∧ uCap < 1 <<< 128 ∧ netCap < 1 <<< 128 ∧ sqCap < 1 <<< 128 ∧
      cenCap < 1 <<< 128 ∧ nzCap < 1 <<< 128 ∧ l14Cap < 1 <<< 128) then
    load (repeatBits 128 nCells 1) fun o =>
    load ((1 <<< (128 * nCells)) - 1) fun m =>
    load ((tw.u420RW &&& m) + (phiQ * (1386295 + pen)) * (tw.sqrtUnitHiW &&& m) + (phiQ * Dlong) * (tw.nzLogLoW &&& m)) fun loPos =>
    load (phiQ * (tw.netBudgetLoW &&& m) + (tw.centerLoW &&& m)) fun loNeg =>
    load ((tw.l420RW &&& m) + phiQ * (tw.netBudgetLoW &&& m)) fun hiPos =>
    load ((phiQ * 1386295) * (tw.sqrtUnitHiW &&& m) + (tw.centerHiW &&& m) + (phiQ * Dlong) * (tw.nzLogHiW &&& m) + phiQ * (tw.log14HiW &&& m)) fun hiNeg =>
    load (pr.pL &&& m) fun pL0 => load (pr.nL &&& m) fun nL0 =>
    load ((pr.pH >>> 128) &&& m) fun pH0 => load ((pr.nH >>> 128) &&& m) fun nH0 =>
    loadDirectItems rawItems fun rawItems =>
    let cop := (List.range q).filter (fun a => decide (a.Coprime q))
    cop.all fun a =>
      let eCaps := rawItems.map fun it => let r := (it.2 a).1; (listL1 r + r.sum.natAbs) * cap
      let sCap := eCaps.sum
      if eCaps.all (fun c => decide (c < 1 <<< 128)) &&
          decide (loPosCap + 2 * cap + sCap < 1 <<< 127 ∧ 2 * cap + sCap + loNegCap < 1 <<< 127 ∧
            2 * cap + sCap + hiNegCap < 1 <<< 127 ∧ hiPosCap + 2 * cap + sCap < 1 <<< 127) then
        loadPair (directAccumRawF m bias a false rawItems) fun accL =>
        loadPair (directAccumRawF m bias a true rawItems) fun accH =>
          allLeWithO 128 o (loPos + nL0 + accL.2) (pL0 + accL.1 + loNeg) &&
          allLeWithO 128 o (pH0 + accH.1 + hiNeg) (hiPos + nH0 + accH.2)
      else false
  else false
def directModRawOKL (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)
    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) (cls : List ℕ) : Bool :=
  let phiQ := phi26 q; let pen := Task4791Analytic.resPenNum q; let Dlong := longD q
  let R := (tierR tk : ℕ); let cc := tierCC tk; let cap := orbitCap tk
  let uCap := 420 * R * 11200500000000; let netCap := netBudgetCapOf tk
  let sqCap := sqrtUnitCapOf tk; let cenCap := centerCapOf tk
  let nzCap := 420 * (tierJ0 tk + tierStride tk * cc + 1) * 1547
  let l14Cap := 5880 * (tierJ0 tk + tierStride tk * cc + 1)
  let loPosCap := uCap + (phiQ * (1386295 + pen)) * sqCap + (phiQ * Dlong) * nzCap
  let loNegCap := phiQ * netCap + cenCap
  let hiPosCap := uCap + phiQ * netCap
  let hiNegCap := (phiQ * 1386295) * sqCap + cenCap + (phiQ * Dlong) * nzCap + phiQ * l14Cap
  if decide (nCells ≤ cc ∧ uCap < 1 <<< 128 ∧ netCap < 1 <<< 128 ∧ sqCap < 1 <<< 128 ∧
      cenCap < 1 <<< 128 ∧ nzCap < 1 <<< 128 ∧ l14Cap < 1 <<< 128) then
    load (repeatBits 128 nCells 1) fun o =>
    load ((1 <<< (128 * nCells)) - 1) fun m =>
    load ((tw.u420RW &&& m) + (phiQ * (1386295 + pen)) * (tw.sqrtUnitHiW &&& m) + (phiQ * Dlong) * (tw.nzLogLoW &&& m)) fun loPos =>
    load (phiQ * (tw.netBudgetLoW &&& m) + (tw.centerLoW &&& m)) fun loNeg =>
    load ((tw.l420RW &&& m) + phiQ * (tw.netBudgetLoW &&& m)) fun hiPos =>
    load ((phiQ * 1386295) * (tw.sqrtUnitHiW &&& m) + (tw.centerHiW &&& m) + (phiQ * Dlong) * (tw.nzLogHiW &&& m) + phiQ * (tw.log14HiW &&& m)) fun hiNeg =>
    load (pr.pL &&& m) fun pL0 => load (pr.nL &&& m) fun nL0 =>
    load ((pr.pH >>> 128) &&& m) fun pH0 => load ((pr.nH >>> 128) &&& m) fun nH0 =>
    loadDirectItems rawItems fun rawItems =>
    let cop := cls
    cop.all fun a =>
      let eCaps := rawItems.map fun it => let r := (it.2 a).1; (listL1 r + r.sum.natAbs) * cap
      let sCap := eCaps.sum
      if eCaps.all (fun c => decide (c < 1 <<< 128)) &&
          decide (loPosCap + 2 * cap + sCap < 1 <<< 127 ∧ 2 * cap + sCap + loNegCap < 1 <<< 127 ∧
            2 * cap + sCap + hiNegCap < 1 <<< 127 ∧ hiPosCap + 2 * cap + sCap < 1 <<< 127) then
        loadPair (directAccumRawF m bias a false rawItems) fun accL =>
        loadPair (directAccumRawF m bias a true rawItems) fun accH =>
          allLeWithO 128 o (loPos + nL0 + accL.2) (pL0 + accL.1 + loNeg) &&
          allLeWithO 128 o (pH0 + accH.1 + hiNeg) (hiPos + nH0 + accH.2)
      else false
  else false
theorem directModRawOK_eq_L (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)
    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) :
    directModRawOK tk nCells q tw pr bias rawItems =
      directModRawOKL tk nCells q tw pr bias rawItems ((List.range q).filter (fun a => decide (a.Coprime q))) := rfl
theorem directModRawOKL_append {tk nCells q : ℕ} {tw : TierWords tk} {pr : PrimResult} {bias : ℕ × ℕ × ℕ × ℕ}
    {rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))} {c1 c2 : List ℕ}
    (h1 : directModRawOKL tk nCells q tw pr bias rawItems c1 = true)
    (h2 : directModRawOKL tk nCells q tw pr bias rawItems c2 = true) :
    directModRawOKL tk nCells q tw pr bias rawItems (c1 ++ c2) = true := by
  unfold directModRawOKL at h1 h2 ⊢
  simp only [load_eq, loadPair_eq, loadDirectItems_eq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢
  · rw [List.all_append, h1, h2]; rfl
theorem directModRawOK_of_L {tk nCells q : ℕ} {tw : TierWords tk} {pr : PrimResult} {bias : ℕ × ℕ × ℕ × ℕ}
    {rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))} {cls : List ℕ}
    (h : directModRawOKL tk nCells q tw pr bias rawItems cls = true)
    (hcls : (List.range q).filter (fun a => decide (a.Coprime q)) = cls) :
    directModRawOK tk nCells q tw pr bias rawItems = true := by
  rw [directModRawOK_eq_L, hcls]; exact h
theorem lowBand_of_direct {tk nCells q : ℕ} (htk : tk < 4) (hnPos : 0 < nCells)
    (hq : q ∈ Task4791Analytic.oddComps105)
    (hhi : Task4791Analytic.highCut q ≤ Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * nCells)))
    (items : List (DirectOrbit tk × (ℕ → List ℤ × Bool)))
    (hOrthoRaw : directItemsOrthoOK q items = true)
    (hDirRaw : directModRawOK tk nCells q (twValOf tk) (primResValOf tk) (biasValOf tk)
      (items.map fun it => (it.1.quads, it.2)) = true) :
    LowBandPsiOK q := by
  have hqM : q ∈ mods26 := oddComps105_eq_mods26 ▸ hq
  have hphi := phi26_eq_totient hqM
  have hB : (tierOf tk).B = 1000000000 := by interval_cases tk <;> rfl
  unfold directItemsOrthoOK at hOrthoRaw
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hOrthoRaw
  obtain ⟨⟨hdvd, hplen⟩, horth⟩ := hOrthoRaw
  have hHW : HalfWBound tk := fun k hk1 hk7 b hb => count_one_lt_halfW htk hk1 hk7 hb
  let mkEntry : ∀ it ∈ items, DirectOrbitEntry (tierOf tk) q := fun it hit =>
    { O := it.1.data hHW, hfq := it.1.hf_eq hHW ▸ hdvd it hit, pick := it.2
      pick_len := fun a ha hca => it.1.hS_eq hHW ▸ hplen a (List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true hca⟩) it hit }
  let entries := items.attach.map fun ⟨it, hit⟩ => mkEntry it hit
  have hOrtho : orthoDirectOK entries = true := by
    unfold orthoDirectOK
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun c hc => decide_eq_true ?_
    have h := horth a ha c hc; rw [hphi] at h; rw [← h]; congr 1; congr 1
    simp only [entries, List.map_map]
    exact list_map_attach items (fun it hit => let p := (mkEntry it hit).pick a
      let w := traceWeightList (mkEntry it hit).O.S (mkEntry it hit).O.f (mkEntry it hit).O.ind p.1 c
      if p.2 then -w else w)
      (fun it => let p := it.2 a; let w := traceWeightList it.1.S it.1.f it.1.ind p.1 c; if p.2 then -w else w)
      (fun it _ => by dsimp only [mkEntry]; rw [it.1.hf_eq hHW, it.1.hS_eq hHW, it.1.hind_eq hHW])
  have hnw : (tierOf tk).nodeW = 128 := by interval_cases tk <;> rfl
  have hcc : (tierOf tk).cellCount = tierCC tk := by interval_cases tk <;> rfl
  have hcap : (primOf tk).cap = orbitCap tk := by interval_cases tk <;> rfl
  have htw : (tierOf tk).u420RW = (twValOf tk).u420RW ∧ (tierOf tk).l420RW = (twValOf tk).l420RW ∧
      (tierOf tk).netBudgetLoW = (twValOf tk).netBudgetLoW ∧ (tierOf tk).sqrtUnitHiW = (twValOf tk).sqrtUnitHiW ∧
      (tierOf tk).centerLoW = (twValOf tk).centerLoW ∧ (tierOf tk).centerHiW = (twValOf tk).centerHiW ∧
      (tierOf tk).nzLogLoW = (twValOf tk).nzLogLoW ∧ (tierOf tk).nzLogHiW = (twValOf tk).nzLogHiW ∧
      (tierOf tk).log14HiW = (twValOf tk).log14HiW := by interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcaps : (tierOf tk).u420RCap = 420 * (tierR tk : ℕ) * 11200500000000 ∧
      (tierOf tk).l420RCap = 420 * (tierR tk : ℕ) * 11200500000000 ∧
      (tierOf tk).netBudgetCap = netBudgetCapOf tk ∧ (tierOf tk).sqrtUnitCap = sqrtUnitCapOf tk ∧
      (tierOf tk).centerCap = centerCapOf tk ∧ (tierOf tk).nzLogCap = 420 * (tierJ0 tk + tierStride tk * tierCC tk + 1) * 1547 ∧
      (tierOf tk).log14Cap = 5880 * (tierJ0 tk + tierStride tk * tierCC tk + 1) := by
    interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpr : (primOf tk).pL = (primResValOf tk).pL ∧ (primOf tk).nL = (primResValOf tk).nL ∧
      (primOf tk).pH = (primResValOf tk).pH ∧ (primOf tk).nH = (primResValOf tk).nH ∧
      (primOf tk).bpL = 0 ∧ (primOf tk).bnL = 0 ∧ (primOf tk).bpH = 0 ∧ (primOf tk).bnH = 0 := by
    interval_cases tk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hacc_eq : ∀ a isHi,
      directAccumRawF ((1 <<< (128 * nCells)) - 1) (biasValOf tk) a isHi (items.map fun it => (it.1.quads, it.2)) =
      directAccumW nCells a isHi entries := fun a isHi => by
    suffices ∀ (L : List (DirectOrbit tk × (ℕ → List ℤ × Bool))) (hsub : ∀ x ∈ L, x ∈ items),
        directAccumRawF ((1 <<< (128 * nCells)) - 1) (biasValOf tk) a isHi (L.map fun it => (it.1.quads, it.2)) =
        directAccumW nCells a isHi (L.attach.map fun ⟨it, hit⟩ => mkEntry it (hsub it hit)) by
      exact this items (fun _ h => h)
    intro L; induction L with
    | nil => intro _; rfl
    | cons it rest ih =>
      intro hsub
      have htail := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hmap_cons : (it :: rest).attach.map (fun ⟨x, hx⟩ => mkEntry x (hsub x hx)) =
          mkEntry it (hsub it (List.mem_cons_self ..)) :: rest.attach.map (fun ⟨x, hx⟩ => mkEntry x (hsub x (List.mem_cons_of_mem _ hx))) := by
        simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
      rw [hmap_cons, List.map_cons]
      unfold directAccumRawF directAccumW
      rw [loadPair_eq, load_eq, load_eq, loadPair_eq, hnw, ← htail]
      dsimp only [mkEntry]
      rw [it.1.hpL hHW, it.1.hnL hHW, it.1.hpH hHW, it.1.hnH hHW, it.1.hbpL hHW, it.1.hbnL hHW, it.1.hbpH hHW, it.1.hbnH hHW]
      cases isHi <;> simp only [rowCombWF_eq, Bool.false_eq_true, ite_false, ite_true]
  have hDir : directModOK (primOf tk) nCells q (longD q) entries = true := by
    unfold directModRawOK at hDirRaw; dsimp only at hDirRaw
    split_ifs at hDirRaw with hcond
    have hn20 : nCells < 2 ^ 20 := by
      have hle : nCells ≤ tierCC tk := (of_decide_eq_true hcond).1
      have h20 : tierCC tk < 2 ^ 20 := by interval_cases tk <;> decide
      omega
    simp only [load_eq, loadPair_eq, loadDirectItems_eq, allLeWithO_rep_eq (w := 128) (by decide)] at hDirRaw
    unfold directModOK RefTier.phiLoPosW RefTier.phiLoNegW RefTier.phiHiPosW RefTier.phiHiNegW
      RefTier.phiLoPosCap RefTier.phiLoNegCap RefTier.phiHiPosCap RefTier.phiHiNegCap
    dsimp only
    rw [← hphi, hnw, hcc, hcap, htw.1, htw.2.1, htw.2.2.1, htw.2.2.2.1, htw.2.2.2.2.1,
      htw.2.2.2.2.2.1, htw.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.2,
      hcaps.1, hcaps.2.1, hcaps.2.2.1, hcaps.2.2.2.1, hcaps.2.2.2.2.1, hcaps.2.2.2.2.2.1, hcaps.2.2.2.2.2.2,
      hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1, hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2]
    simp only [Nat.zero_and, Nat.zero_shiftRight, Nat.add_zero, Nat.one_shiftLeft] at hcond hDirRaw ⊢
    rw [ite_eq_left (by
      simp only [decide_eq_true_eq] at hcond ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hcond
      exact ⟨a1, a2, a2, a3, a4, a5, a6, a7⟩)]
    refine List.all_eq_true.mpr fun a ha => ?_
    have haR := List.all_eq_true.mp hDirRaw a ha
    have heCaps : entries.map (directEntryCap a) = (items.map fun it => (it.1.quads, it.2)).map
        (fun it => let r := (it.2 a).1; (listL1 r + r.sum.natAbs) * orbitCap tk) := by
      simp only [entries, List.map_map]
      exact list_map_attach items (fun it hit => directEntryCap a (mkEntry it hit)) _
        (fun it _ => by simp [directEntryCap, mkEntry, it.1.hcap hHW])
    have heFits : (entries.all fun E => decide (directEntryCap a E < 2 ^ 128)) =
        (((items.map fun it => (it.1.quads, it.2)).map fun it => let r := (it.2 a).1; (listL1 r + r.sum.natAbs) * orbitCap tk).all
          fun c => decide (c < 2 ^ 128)) := by
      conv_rhs => rw [← heCaps, List.all_map]
      rfl
    have hsCap : directSumCap a entries = ((items.map fun it => (it.1.quads, it.2)).map
        fun it => let r := (it.2 a).1; (listL1 r + r.sum.natAbs) * orbitCap tk).sum := by
      unfold directSumCap; rw [heCaps]
    rw [heFits, hsCap]
    split_ifs at haR with hfitA
    rw [ite_eq_left hfitA, ← hacc_eq a false, ← hacc_eq a true]
    simp only [Nat.one_shiftLeft] at haR ⊢; exact haR
  exact modulus_of_direct (primOf tk) hnPos hq (oddComps105_dvd_wheel43 hq)
    (tier_node0_le htk) (tier_node_eq htk nCells ▸ hhi)
    (rho_eq_rho43 hqM ▸ errorBound_all hqM) (by unfold uniform; positivity)
    (by rw [hB]; exact rho_eq_rho43 hqM ▸ endpoint_all hqM)
    (by unfold endpointError; positivity) (longD_ok hqM) entries hOrtho hDir
end Task4791Tiers
