import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4A

noncomputable section
namespace Ap2PowScalar4B
open Ap2PowWords Ap2PowMomentLaw Ap2PowHistBank Ap2PowScalarChain Ap2PowBanksAll Ap2PowC1B Ap2PowSignedOps Ap2PowScalar4A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def sc4Raw :
    {xs : List ℕ //
      xs = chunkSqN 96 (Kchunk 4) (nOutTop4 4 + 1)
        (truncChunksN 96 (Kchunk 4) (limTop4 4) (truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem sc4Raw_ok :
    (truncChunksN 96 (Kchunk 4) (limTop4Raw 4) sc4Raw.1).all (checkHighZeroFast 96 39 (Kchunk 4)) = true := by decide
theorem sc4_ok :
    (truncChunksN 96 (Kchunk 4) (limTop4 4) sc4Raw.1).all (checkHighZeroFast 96 25 (Kchunk 4)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def sc4_4 :
    {xs : List ℕ //
      xs = (truncChunksN 96 (Kchunk 4) (limTop4 4) sc4Raw.1).map (coarsen4N 96 (d1Chunk 4 - 2) (Kchunk 4 / 4))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

end Ap2PowScalar4B
end
