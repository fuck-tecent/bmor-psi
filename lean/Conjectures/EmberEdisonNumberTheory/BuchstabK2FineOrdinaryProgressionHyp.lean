import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryProgressionHyp.Audit

open BuchstabSwitchingK2.FiniteSlabs

private theorem ordinaryProgressionRosserCoeff (l : List (Nat × Nat)) :
    l.foldr
      (fun q (next : Bool → Nat → Finset Nat → ℝ) side k c =>
        match side with
        | false =>
          next false k c -
            if q.2 ≤ k ∧ 3 * q.2 < k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next true (k - q.2) (c.erase q.1)
            else 0
        | true =>
          next true k c -
            if q.2 ≤ k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next false (k - q.2) (c.erase q.1)
            else 0)
      (fun _ _ c => if c = ∅ then 1 else 0) =
    (fun side k c => rosserDivisorCoeff side k l c) := by
  induction l with
  | nil => funext side k c; cases side <;> rfl
  | cons q l ih => rcases q with ⟨p, cost⟩; rw [List.foldr_cons, ih]; funext side k c; cases side <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryProgressionHyp :
    let headProfValid := fun (stepInv foldPrime : Nat) (prim : Bool) (cap : Nat)
      (prof0 prof1 : List (Int × Int)) =>
    let block := (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock stepInv foldPrime).2
    let E := (block.map Prod.fst).toFinset
    let weight := fun (u : Finset Nat) =>
      u.prod (fun p => if prim then (p : ℝ) - 2 else (p : ℝ) - 1)
    let rosser := block.reverse.foldr
      (fun q (next : Bool → Nat → Finset Nat → ℝ) side k c =>
        match side with
        | false =>
          next false k c -
            if q.2 ≤ k ∧ 3 * q.2 < k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next true (k - q.2) (c.erase q.1)
            else 0
        | true =>
          next true k c -
            if q.2 ≤ k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next false (k - q.2) (c.erase q.1)
            else 0)
      (fun _ _ c => if c = ∅ then 1 else 0)
    let bounded := fun (side : Bool) (prof : List (Int × Int)) =>
      ∀ k ≤ cap,
        let pr := if k < prof.length then prof.getD k (0, 0) else prof.getLastD (0, 0)
        let coeff := BuchstabSwitchingK2.FiniteSlabs.upperConductorCoeff (rosser side k) E
        0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
        BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff weight E ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : Int) ∧
        BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff
          (fun u => weight u * (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum)
          E ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : Int)
    prof0 ≠ [] ∧ prof1 ≠ [] ∧ bounded false prof0 ∧ bounded true prof1
  ∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    {grids : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrids} {grid : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrid} {dpTab : BuchstabSwitchingK2.FiniteSlabs.DpRowTab}
    {bins18 : Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18} {treeEntries : List BuchstabSwitchingK2.FiniteSlabs.TreeCertEntry}
    {c : BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert} {N maxBin cap : Nat}
    {headProf00 headProf01 headProfP0 headProfP1 : List (Int × Int)}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (hZ1 : 1 ≤ c.zBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid c.stepInv j (bins18 j))
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hloCap_le : (c.lowerCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hordCap_le : (c.ordCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (htreeCap_le : ∀ pPower j rowIdx md treeIdx totNoExtraHi,
      BuchstabSwitchingK2.FiniteSlabs.CellUsesRow c pPower j rowIdx →
      dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
      ((pPower * j : Nat) : ℝ) / (c.stepInv : ℝ) +
        ((BuchstabSwitchingK2.FiniteSlabs.computeTreeMoments18 (treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2 : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.OrdS18 : ℝ) ≤
        (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlm2_fold : c.lowerMode = 2 → c.ordFoldPrime ≠ 0)
    (hfold_cfg : c.ordFoldPrime ≠ 0 →
      (c.stepInv = 16 ∨ c.stepInv = 8) ∧
      (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin ∧
      headProfValid c.stepInv c.ordFoldPrime false cap headProf00 headProf01 ∧
      (c.mode = .quad → headProfValid c.stepInv c.ordFoldPrime true cap headProfP0 headProfP1))
    (hquadBins : c.mode = .quad → ∀ j box, grid.bins.get j = some box → 1 ≤ j →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBinQuadValid grid.stepInv j box)
    (hbetaTab : c.mode = .quad → BuchstabSwitchingK2.FiniteSlabs.checkBetaZeroTabRange grid (max c.lowerCap c.ordCap) = true)
    (htreeTab : BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp :
      let hb := (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock c.stepInv c.ordFoldPrime).1
      let fold0 := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 bins18 hb c.zBin cap headProf00 headProf01 (-18) (c.mode == .quad)
      let foldP := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 bins18 hb c.zBin cap headProfP0 headProfP1 (-18) true
      BuchstabSwitchingK2.FiniteSlabs.checkDpTabForCfg c.dpCfgId (BuchstabSwitchingK2.FiniteSlabs.runGapDp18 bins18 c.zBin cap).1 (BuchstabSwitchingK2.FiniteSlabs.runCountDp18 bins18 c.zBin cap).1
        fold0.1.1 fold0.2.1 foldP.1.1 foldP.2.1 true
        (c.ordFoldPrime != 0) (c.ordFoldPrime != 0 && c.mode == .quad) dpTab = true)
    (hscal :
      let hb := (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock c.stepInv c.ordFoldPrime).1
      let foldP := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 bins18 hb c.zBin cap headProfP0 headProfP1 (-18) true
      BuchstabSwitchingK2.FiniteSlabs.checkCellOrdScalars grid bins18 c
        ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
        ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero)
        (foldP.1.2.getD c.lowerCap BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero) (foldP.2.2.getD c.lowerCap BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero) = true)
    (hpruned : BuchstabSwitchingK2.FiniteSlabs.checkCellPrunedRows grids dpTab
      (fun idx => (BuchstabSwitchingK2.FiniteSlabs.computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins c.stepInv c.zBin).length = true),
    ∃ hGrid : BuchstabSwitchingK2.FiniteSlabs.PrimeGridHyp grids grid dpTab c N,
      Nonempty (BuchstabSwitchingK2.FiniteSlabs.ProgressionBoundHyp grids grid dpTab c N hGrid) := by
  dsimp only
  intro hGRH grids grid dpTab bins18 treeEntries c N maxBin cap
    headProf00 headProf01 headProfP0 headProfP1
    heven hstep_eq hgrid hmaxBin hmaxBin14 hZ1 h2z hloCap hbins18
    ha42 haN hNb hloCap_le hordCap_le htreeCap_le hlm2_fold hfold_cfg
    hquadBins hbetaTab htreeTab htreeBound hdp hscal hpruned
  have hfold_cfg' :
      c.ordFoldPrime ≠ 0 →
        (c.stepInv = 16 ∨ c.stepInv = 8) ∧
        (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin ∧
        HeadProfValid c.stepInv c.ordFoldPrime false cap headProf00 headProf01 ∧
        (c.mode = .quad → HeadProfValid c.stepInv c.ordFoldPrime true cap headProfP0 headProfP1) := by
    simpa only [HeadProfValid, headProfileMass, headProfileDeg, ordinaryProgressionRosserCoeff] using hfold_cfg
  exact ⟨build_primeGridHyp heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18
    htreeTab htreeBound hdp hscal hpruned,
    ⟨build_progressionBoundHyp hGRH heven hstep_eq hgrid hmaxBin hmaxBin14 hZ1 h2z hloCap hbins18
      ha42 haN hNb hloCap_le hordCap_le htreeCap_le hlm2_fold hfold_cfg' hquadBins
      hbetaTab htreeTab htreeBound hdp hscal hpruned⟩⟩
