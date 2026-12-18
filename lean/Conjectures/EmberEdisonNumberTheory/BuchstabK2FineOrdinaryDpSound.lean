import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpSound.DynamicProgramming

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpSound :
  ∀ (stepInv zBin cap : ℕ) (bins18 : ℕ → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18),
    (∀ j, 1 ≤ j → j ≤ zBin → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid stepInv j (bins18 j)) →
    (0 < stepInv → 2 * zBin ≤ cap → let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let res := BuchstabSwitchingK2.FiniteSlabs.runGapDp18 bins18 zBin cap
    res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
    (∀ k ≤ cap, 0 ≤ res.1.getD k (-1) ∧
      (BuchstabSwitchingK2.FiniteSlabs.rosserExpectedGap g (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins stepInv zBin)).1 k ≤ (res.1.getD k (-1) : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.S28 : ℝ)) ∧
    (∀ k ≤ cap, 0 ≤ res.2.getD k (-1) ∧
      (BuchstabSwitchingK2.FiniteSlabs.rosserExpectedGap g (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins stepInv zBin)).2 k ≤ (res.2.getD k (-1) : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.S28 : ℝ))) ∧
    (let res := BuchstabSwitchingK2.FiniteSlabs.runCountDp18 bins18 zBin cap
    res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
    (∀ k ≤ cap, BuchstabSwitchingK2.FiniteSlabs.SciHi18.MemUpper
      (BuchstabSwitchingK2.FiniteSlabs.rosserSupportCount false k (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins stepInv zBin) : ℝ)
      (res.1.getD k BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero)) ∧
    (∀ k ≤ cap, BuchstabSwitchingK2.FiniteSlabs.SciHi18.MemUpper
      (BuchstabSwitchingK2.FiniteSlabs.rosserSupportCount true k (BuchstabSwitchingK2.FiniteSlabs.allPrimesOfBins stepInv zBin) : ℝ)
      (res.2.getD k BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero))) := by
  intro stepInv zBin cap bins18 hb
  exact ⟨fun hsi hcap => runGapDp18_sound hsi hcap hb, runCountDp18_sound hb⟩
