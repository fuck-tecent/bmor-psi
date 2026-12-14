import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid2_P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid4_P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid8_P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid16_P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid32_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseSharedGrids : CoarseSharedGrids := ⟨cPrimes2980, [coarseGrid_2, coarseGrid_4, coarseGrid_8, coarseGrid_16, coarseGrid_32], (⟨92675691276,(-10)⟩, ⟨42559720181,(-9)⟩), ⟨10015011256,(-10)⟩, 10020020014, 13254533612, cFixedBins64, cExpNegEven13⟩

theorem coarse_shared_grids_valid : checkCoarseSharedGrids coarseSharedGrids = true := by
  unfold checkCoarseSharedGrids coarseSharedGrids
  have hc := cConst_valid
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hc ⊢
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨cPrimes2980_valid, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨coarseGrid_2_valid, ⟨coarseGrid_4_valid, ⟨coarseGrid_8_valid, ⟨coarseGrid_16_valid, coarseGrid_32_valid⟩⟩⟩⟩⟩

end BuchstabSwitchingK2.FiniteSlabs
