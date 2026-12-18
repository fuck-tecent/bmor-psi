import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksBridge.OrdinaryAllChunksBridge

/-!
Entry module of the conditional ordinary-side bridge over `allChunksTo3685`.

The two hypothesis predicates of the upstream builder are not archived names, so the statement
expands them and mentions only names of the imported modules. The proof is one application of
`BuchstabSwitchingK2.FiniteSlabs.ordinary_all18_hyp_bridge`.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksBridge
    (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hBins18 : (∀ j : ℕ, 1 ≤ j → j ≤ 76 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 16 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 16 j)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 174 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 132 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 170 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 348 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)))
    (hHeads : (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 16 47 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.2) ∧
      (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 16 47 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.2) ∧
      (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 47 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.2) ∧
      (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 47 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.2) ∧
      (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 19 false cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.2) ∧
      (∀ cap : ℕ, BuchstabSwitchingK2.FiniteSlabs.HeadProfValid 8 19 true cap (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.2))
    (hOrd : ∀ ch ∈ BuchstabSwitchingK2.FiniteSlabs.allChunksTo3685, ∀ c ∈ ch.certs,
      BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt ch.dpTab BuchstabSwitchingK2.FiniteSlabs.sharedTreeMaxLogTab.get c)
    (hTreeTab : BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaTab BuchstabSwitchingK2.FiniteSlabs.sharedTreeEntries BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt.treeMetaTab = true) :
    ∀ ch ∈ BuchstabSwitchingK2.FiniteSlabs.allChunksTo3685, ∀ c ∈ ch.certs,
      BuchstabSwitchingK2.FiniteSlabs.checkCellCert BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ grid : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrid,
          BuchstabSwitchingK2.FiniteSlabs.findPrimeGrid BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt c.stepInv = some grid ∧
          ∃ hGrid : BuchstabSwitchingK2.FiniteSlabs.PrimeGridHyp BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt grid ch.dpTab c N,
            Nonempty (BuchstabSwitchingK2.FiniteSlabs.ProgressionBoundHyp BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt grid ch.dpTab c N hGrid) :=
  BuchstabSwitchingK2.FiniteSlabs.ordinary_all18_hyp_bridge hGRH hBins18 hHeads hOrd hTreeTab
