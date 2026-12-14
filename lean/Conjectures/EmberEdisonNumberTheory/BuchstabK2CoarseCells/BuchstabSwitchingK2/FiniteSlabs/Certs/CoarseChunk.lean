import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarse3684To57600Chunks : List CoarseChunkBundleDP := [coarseChunk_00, coarseChunk_01, coarseChunk_02, coarseChunk_03, coarseChunk_04, coarseChunk_05, coarseChunk_06, coarseChunk_07]

theorem coarse_3684_to_57600_cover_valid :
    checkCoarseChunkCoverDP coarseSharedGrids coarseDpTrajs 3684 57600 coarse3684To57600Chunks = true := by
  simp only [coarse3684To57600Chunks, checkCoarseChunkCoverDP, checkCoarseChunkCoverDP.loop,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨rfl, ⟨coarseChunk_00_valid, rfl⟩, ⟨coarseChunk_01_valid, rfl⟩, ⟨coarseChunk_02_valid, rfl⟩, ⟨coarseChunk_03_valid, rfl⟩, ⟨coarseChunk_04_valid, rfl⟩, ⟨coarseChunk_05_valid, rfl⟩, ⟨coarseChunk_06_valid, rfl⟩, ⟨coarseChunk_07_valid, rfl⟩⟩

end BuchstabSwitchingK2.FiniteSlabs
