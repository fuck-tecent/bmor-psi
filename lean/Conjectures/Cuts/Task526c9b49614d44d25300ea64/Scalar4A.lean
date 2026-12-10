import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B

noncomputable section
namespace Ap2PowScalar4A
open Ap2PowWords Ap2PowMomentLaw Ap2PowHistBank Ap2PowScalarChain Ap2PowBanksAll Ap2PowC1B Ap2PowSignedOps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def sc1 : {xs : List ℕ // xs = s1Chunks 4 c1_4.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem sc1_ok : sc1.1.all (checkHighZeroFast 96 10 (Kchunk 4)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def sc2Raw : {xs : List ℕ // xs = chunkSqN 96 (Kchunk 4) (nOutTop4 2 + 1) sc1.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem sc2Raw_ok : sc2Raw.1.all (checkHighZeroFast 96 34 (Kchunk 4)) = true := by decide
theorem sc2_ok :
    (truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1).all (checkHighZeroFast 96 24 (Kchunk 4)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def sc3Raw :
    {xs : List ℕ //
      xs = chunkMulN 96 (Kchunk 4) (nOutTop4 3 + 1)
        (truncChunksN 96 (Kchunk 4) (limTop4 3) (truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1)) sc1.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

theorem sc3Raw_ok :
    (truncChunksN 96 (Kchunk 4) (limTop4Raw 3) sc3Raw.1).all (checkHighZeroFast 96 34 (Kchunk 4)) = true := by decide
theorem sc3_ok :
    (truncChunksN 96 (Kchunk 4) (limTop4 3) sc3Raw.1).all (checkHighZeroFast 96 26 (Kchunk 4)) = true := by decide

end Ap2PowScalar4A
end
