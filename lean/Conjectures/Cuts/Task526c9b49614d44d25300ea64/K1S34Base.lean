import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB

noncomputable section
namespace Ap2PowK1S34
open Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine

def streamChunkMomLit (K W0 len c x : ℕ) : List ℕ :=
  let s := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [s.1, s.2, r.1, r.2, seg]

theorem streamChunkMomLit_get0 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 0 0 = (lowSumsChunk44 K x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get1 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 1 0 = (lowSumsChunk44 K x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get2 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 2 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get3 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 3 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get4 (K W0 len c x : ℕ) :
    (streamChunkMomLit K W0 len c x).getD 4 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunkMomLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

def streamChunk3Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 3) (stageW0 k 3 false) (evalStageMom44PairSplitLen k 3) c x

def streamChunk4Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 4) (stageW0 k 4 false) (evalStageMom44PairSplitLen k 4) c x

end Ap2PowK1S34
end
