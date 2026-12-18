import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryPrimeGridHyp.Audit

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryPrimeGridHyp :
    ∀ {grids : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrids} {grid : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrid} {dpTab : BuchstabSwitchingK2.FiniteSlabs.DpRowTab}
    {bins18 : Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18} {treeEntries : List BuchstabSwitchingK2.FiniteSlabs.TreeCertEntry}
    {c : BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert} {N maxBin cap : Nat}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List BuchstabSwitchingK2.FiniteSlabs.SciHi18}
    {hasFold hasPrim : Bool} {fCntLo18 fDegLo18 : BuchstabSwitchingK2.FiniteSlabs.SciHi18}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid c.stepInv j (bins18 j))
    (htreeTab : BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp : BuchstabSwitchingK2.FiniteSlabs.checkDpTabForCfg c.dpCfgId (BuchstabSwitchingK2.FiniteSlabs.runGapDp18 bins18 c.zBin cap).1 (BuchstabSwitchingK2.FiniteSlabs.runCountDp18 bins18 c.zBin cap).1
      foldUpB0 foldUpD0 foldUpBP foldUpDP true hasFold hasPrim dpTab = true)
    (hscal : BuchstabSwitchingK2.FiniteSlabs.checkCellOrdScalars grid bins18 c
      ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero)
      fCntLo18 fDegLo18 = true)
    (hpruned : BuchstabSwitchingK2.FiniteSlabs.checkCellPrunedRows grids dpTab
      (fun idx => (BuchstabSwitchingK2.FiniteSlabs.computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins c.stepInv c.zBin).length = true),
    ∃ h : BuchstabSwitchingK2.FiniteSlabs.PrimeGridHyp grids grid dpTab c N,
      h.allPrimes = BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins c.stepInv c.zBin ∧
      h.volReal = (BuchstabSwitchingK2.FiniteSlabs.computeVolLo18 bins18 c.zBin : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.OrdS18 : ℝ) ∧
      h.foldBlockLen = (if c.ordFoldPrime = 0 then 0 else if c.ordFoldPrime = 19 then 7 else if c.ordFoldPrime = 47 then 14 else 0) ∧
      h.foldCoprimeMod = (if c.ordFoldPrime = 0 then 1 else ((((BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock c.stepInv c.ordFoldPrime).2).map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N)).prod id) ∧
      h.treeOf = (fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree) ∧
      h.treePrime = (fun i => BuchstabSwitchingK2.FiniteSlabs.oddPrimes52.getD i 3) := by
  intro grids grid dpTab bins18 treeEntries c N maxBin cap
    foldUpB0 foldUpD0 foldUpBP foldUpDP hasFold hasPrim fCntLo18 fDegLo18
    heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound
    hdp hscal hpruned
  exact ⟨build_primeGridHyp heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap
    hbins18 htreeTab htreeBound hdp hscal hpruned, rfl, rfl, rfl, rfl, rfl, rfl⟩
