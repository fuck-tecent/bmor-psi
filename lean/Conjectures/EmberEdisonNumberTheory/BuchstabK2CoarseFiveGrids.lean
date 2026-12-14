import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseShared

/-
Shared multi-resolution prime grids of the coarse slab.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids :
    (∃ gs : BuchstabSwitchingK2.FiniteSlabs.CoarseSharedGrids,
  gs.grids.map (fun g => g.step) = [2, 4, 8, 16, 32] ∧
    BuchstabSwitchingK2.FiniteSlabs.checkCoarseSharedGrids gs = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids, rfl,
    BuchstabSwitchingK2.FiniteSlabs.coarse_shared_grids_valid⟩
