import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk

/-
Coarse cell certificates covering [3684, 57600].
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells :
    (∃ (trajs : List BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj)
     (chunks : List BuchstabSwitchingK2.FiniteSlabs.CoarseChunkBundleDP),
  trajs.map (fun t => t.dpStep) = [4, 8, 16, 32] ∧
    chunks.length = 8 ∧
    BuchstabSwitchingK2.FiniteSlabs.checkCoarseChunkCoverDP
      BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids trajs 3684 57600 chunks = true) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTrajs, ?_⟩
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarse3684To57600Chunks, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  exact BuchstabSwitchingK2.FiniteSlabs.coarse_3684_to_57600_cover_valid
