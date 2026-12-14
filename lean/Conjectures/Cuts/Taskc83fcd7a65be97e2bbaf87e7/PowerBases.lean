import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerReconstruct

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowScalarChain Ap2PowCoordEngine Ap2PowScalar4
open Ap2PowMomentEngine (BiasPack)


/- Hold the numerical dimensions of the log window fixed while computing the two endpoints. -/
open Ap2PowMomentEngine (extractWin44to30 lowSumsRange44to30)

def fixedPair (b : Fin 2) (k p d K W n : ℕ) (col : List ℕ) : ℕ × ℕ :=
  let low := lowSumsRange44to30 K W col
  let win := extractWin44to30 d K W n col
  (evalStageMom44SideSplit b k p false low.1 low.2 win,
   evalStageMom44SideSplit b k p true low.1 low.2 win)

theorem fixedPair_eq (b : Fin 2) {k p : ℕ} (hp : p ≠ 1) (col : List ℕ) :
    fixedPair b k p (dChunk k p) (KStage k p) (stageW0 b k p false)
      (evalStageMom44PairSplitLen b k p) col = evalStageMom44Pair b k p col := by
  unfold fixedPair
  exact evalStageMom44SideSplit_pair_pre_eq b hp rfl rfl

theorem stageSmall (k : ℕ) (hk : k ≤ 4) :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all k hk).stage_lt p (by clear hm; revert p hp; decide) m hm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias30raw :
    {x : BiasPack // x = mkBiasPackFast 0 3} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias30 : BiasPack := bias30raw.1

theorem bias30_eq : bias30 = mkBiasPack 0 3 :=
  bias30raw.2.trans (mkBiasPackFast_eq 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias31raw :
    {x : BiasPack // x = mkBiasPackFast 1 3} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias31 : BiasPack := bias31raw.1

theorem bias31_eq : bias31 = mkBiasPack 1 3 :=
  bias31raw.2.trans (mkBiasPackFast_eq 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias40raw :
    {x : BiasPack // x = mkBiasPackFast 0 4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias40 : BiasPack := bias40raw.1

theorem bias40_eq : bias40 = mkBiasPack 0 4 :=
  bias40raw.2.trans (mkBiasPackFast_eq 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias41raw :
    {x : BiasPack // x = mkBiasPackFast 1 4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias41 : BiasPack := bias41raw.1

theorem bias41_eq : bias41 = mkBiasPack 1 4 :=
  bias41raw.2.trans (mkBiasPackFast_eq 1 (by decide))

end QuadAP.Power
