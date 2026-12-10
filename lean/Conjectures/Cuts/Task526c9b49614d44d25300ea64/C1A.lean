import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BanksAll

noncomputable section
namespace Ap2PowC1A
open Ap2PowMomentLaw Ap2PowLogShort Ap2PowBinTransfer Ap2PowResolvedCoarse Ap2PowEdges Ap2PowAtomTuples Ap2PowHistBank Ap2PowScalarChain Ap2PowHistTile Ap2PowTilesChecked Ap2PowBanksAll

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def c1_0 : {xs : List (List ℕ) // xs = c1ChunksFromBanks bankEntry 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem c1_0_spec :
    c1_0.1.length = c1NumChunks 0 ∧
    (∀ c < c1NumChunks 0, (c1_0.1.getD c []).length = 2 * 2 ^ 0) ∧
    (∀ c < c1NumChunks 0, ∀ u < 2 * 2 ^ 0,
      Fits 8 (c1ChunkTiles 0 c * 2 ^ (19 - 0))
        (fun i => count (4 * 2 ^ 0) capB (logBin (4194304 / 2 ^ 0)) 1
          ((oddResidues 0).getD u 0) (jBase 0 + c * Kchunk 0 + i))) ∧
    (∀ c < c1NumChunks 0, ∀ u < 2 * 2 ^ 0,
      (c1_0.1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 0 c * 2 ^ (19 - 0))
          (fun i => count (4 * 2 ^ 0) capB (logBin (4194304 / 2 ^ 0)) 1
            ((oddResidues 0).getD u 0) (jBase 0 + c * Kchunk 0 + i))) := by
  simpa only [← c1_0.2] using c1ChunksFromBanks_spec (k := 0) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def c1_1 : {xs : List (List ℕ) // xs = c1ChunksFromBanks bankEntry 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem c1_1_spec :
    c1_1.1.length = c1NumChunks 1 ∧
    (∀ c < c1NumChunks 1, (c1_1.1.getD c []).length = 2 * 2 ^ 1) ∧
    (∀ c < c1NumChunks 1, ∀ u < 2 * 2 ^ 1,
      Fits 8 (c1ChunkTiles 1 c * 2 ^ (19 - 1))
        (fun i => count (4 * 2 ^ 1) capB (logBin (4194304 / 2 ^ 1)) 1
          ((oddResidues 1).getD u 0) (jBase 1 + c * Kchunk 1 + i))) ∧
    (∀ c < c1NumChunks 1, ∀ u < 2 * 2 ^ 1,
      (c1_1.1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 1 c * 2 ^ (19 - 1))
          (fun i => count (4 * 2 ^ 1) capB (logBin (4194304 / 2 ^ 1)) 1
            ((oddResidues 1).getD u 0) (jBase 1 + c * Kchunk 1 + i))) := by
  simpa only [← c1_1.2] using c1ChunksFromBanks_spec (k := 1) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def c1_2 : {xs : List (List ℕ) // xs = c1ChunksFromBanks bankEntry 2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem c1_2_spec :
    c1_2.1.length = c1NumChunks 2 ∧
    (∀ c < c1NumChunks 2, (c1_2.1.getD c []).length = 2 * 2 ^ 2) ∧
    (∀ c < c1NumChunks 2, ∀ u < 2 * 2 ^ 2,
      Fits 8 (c1ChunkTiles 2 c * 2 ^ (19 - 2))
        (fun i => count (4 * 2 ^ 2) capB (logBin (4194304 / 2 ^ 2)) 1
          ((oddResidues 2).getD u 0) (jBase 2 + c * Kchunk 2 + i))) ∧
    (∀ c < c1NumChunks 2, ∀ u < 2 * 2 ^ 2,
      (c1_2.1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 2 c * 2 ^ (19 - 2))
          (fun i => count (4 * 2 ^ 2) capB (logBin (4194304 / 2 ^ 2)) 1
            ((oddResidues 2).getD u 0) (jBase 2 + c * Kchunk 2 + i))) := by
  simpa only [← c1_2.2] using c1ChunksFromBanks_spec (k := 2) (by decide)

end Ap2PowC1A
end
