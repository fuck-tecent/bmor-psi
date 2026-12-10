import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BanksAll

noncomputable section
namespace Ap2PowC1B
open Ap2PowMomentLaw Ap2PowLogShort Ap2PowBinTransfer Ap2PowResolvedCoarse Ap2PowEdges Ap2PowAtomTuples Ap2PowHistBank Ap2PowScalarChain Ap2PowHistTile Ap2PowTilesChecked Ap2PowBanksAll

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def c1_3 : {xs : List (List ℕ) // xs = c1ChunksFromBanks bankEntry 3} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem c1_3_spec :
    c1_3.1.length = c1NumChunks 3 ∧
    (∀ c < c1NumChunks 3, (c1_3.1.getD c []).length = 2 * 2 ^ 3) ∧
    (∀ c < c1NumChunks 3, ∀ u < 2 * 2 ^ 3,
      Fits 8 (c1ChunkTiles 3 c * 2 ^ (19 - 3))
        (fun i => count (4 * 2 ^ 3) capB (logBin (4194304 / 2 ^ 3)) 1
          ((oddResidues 3).getD u 0) (jBase 3 + c * Kchunk 3 + i))) ∧
    (∀ c < c1NumChunks 3, ∀ u < 2 * 2 ^ 3,
      (c1_3.1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 3 c * 2 ^ (19 - 3))
          (fun i => count (4 * 2 ^ 3) capB (logBin (4194304 / 2 ^ 3)) 1
            ((oddResidues 3).getD u 0) (jBase 3 + c * Kchunk 3 + i))) := by
  simpa only [← c1_3.2] using c1ChunksFromBanks_spec (k := 3) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def c1_4 : {xs : List (List ℕ) // xs = c1ChunksFromBanks bankEntry 4} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem c1_4_spec :
    c1_4.1.length = c1NumChunks 4 ∧
    (∀ c < c1NumChunks 4, (c1_4.1.getD c []).length = 2 * 2 ^ 4) ∧
    (∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      Fits 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
        (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
          ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i))) ∧
    (∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      (c1_4.1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
          (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
            ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i))) := by
  simpa only [← c1_4.2] using c1ChunksFromBanks_spec (k := 4) (by decide)

end Ap2PowC1B
end
