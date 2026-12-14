import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power220B

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block220

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 2 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMomPosChSound 0 2 0 2 1 0 m01_0.1 := by
  rw [m01_0.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_1 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 2 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_1 : StageMomPosChSound 0 2 0 2 1 1 m01_1.1 := by
  rw [m01_1.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

private noncomputable def m01 : List (ℕ × ℕ) := [m01_0.1, m01_1.1]

private theorem hm01 : StageMomPosSound 0 2 0 2 1 m01 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm01_0
  · exact hm01_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 0 2 2 false) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 18987327 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 0 2 2 false) (evalStageMom44PairSplitLen 0 2 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 18987327 1687233 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 false m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 true m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMomPosChSound 0 2 0 2 2 0 (m02_0false.1, m02_0true.1) := by
  rw [m02_0false.2, m02_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (2 : ℕ) ≠ 1) m02_0lo.2 m02_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 0 2 2 false) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 18987327 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 0 2 2 false) (evalStageMom44PairSplitLen 0 2 2) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 18987327 1687233 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 false m02_1lo.1.1 m02_1lo.1.2 m02_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 true m02_1lo.1.1 m02_1lo.1.2 m02_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_1 : StageMomPosChSound 0 2 0 2 2 1 (m02_1false.1, m02_1true.1) := by
  rw [m02_1false.2, m02_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (2 : ℕ) ≠ 1) m02_1lo.2 m02_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

private noncomputable def m02 : List (ℕ × ℕ) := [(m02_0false.1, m02_0true.1), (m02_1false.1, m02_1true.1)]

private theorem hm02 : StageMomPosSound 0 2 0 2 2 m02 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm02_0
  · exact hm02_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 0 2 3 false) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 15201598 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 0 2 3 false) (evalStageMom44PairSplitLen 0 2 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 15201598 1687234 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 false m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 true m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMomPosChSound 0 2 0 2 3 0 (m03_0false.1, m03_0true.1) := by
  rw [m03_0false.2, m03_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (3 : ℕ) ≠ 1) m03_0lo.2 m03_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 0 2 3 false) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 15201598 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 0 2 3 false) (evalStageMom44PairSplitLen 0 2 3) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 15201598 1687234 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 false m03_1lo.1.1 m03_1lo.1.2 m03_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 true m03_1lo.1.1 m03_1lo.1.2 m03_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_1 : StageMomPosChSound 0 2 0 2 3 1 (m03_1false.1, m03_1true.1) := by
  rw [m03_1false.2, m03_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (3 : ℕ) ≠ 1) m03_1lo.2 m03_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

private noncomputable def m03 : List (ℕ × ℕ) := [(m03_0false.1, m03_0true.1), (m03_1false.1, m03_1true.1)]

private theorem hm03 : StageMomPosSound 0 2 0 2 3 m03 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm03_0
  · exact hm03_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 0 2 4 false) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 11415869 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 0 2 4 false) (evalStageMom44PairSplitLen 0 2 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 11415869 1687235 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 false m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 true m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMomPosChSound 0 2 0 2 4 0 (m04_0false.1, m04_0true.1) := by
  rw [m04_0false.2, m04_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (4 : ℕ) ≠ 1) m04_0lo.2 m04_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 0 2 4 false) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 11415869 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 0 2 4 false) (evalStageMom44PairSplitLen 0 2 4) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 11415869 1687235 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 false m04_1lo.1.1 m04_1lo.1.2 m04_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 true m04_1lo.1.1 m04_1lo.1.2 m04_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_1 : StageMomPosChSound 0 2 0 2 4 1 (m04_1false.1, m04_1true.1) := by
  rw [m04_1false.2, m04_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (4 : ℕ) ≠ 1) m04_1lo.2 m04_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

private noncomputable def m04 : List (ℕ × ℕ) := [(m04_0false.1, m04_0true.1), (m04_1false.1, m04_1true.1)]

private theorem hm04 : StageMomPosSound 0 2 0 2 4 m04 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm04_0
  · exact hm04_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 0 2 5 false) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 1907534 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 0 2 5 false) (evalStageMom44PairSplitLen 0 2 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 1907534 421810 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 false m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 true m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMomPosChSound 0 2 0 2 5 0 (m05_0false.1, m05_0true.1) := by
  rw [m05_0false.2, m05_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (5 : ℕ) ≠ 1) m05_0lo.2 m05_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 0 2 5 false) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 1907534 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 0 2 5 false) (evalStageMom44PairSplitLen 0 2 5) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 1907534 421810 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 false m05_1lo.1.1 m05_1lo.1.2 m05_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 true m05_1lo.1.1 m05_1lo.1.2 m05_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_1 : StageMomPosChSound 0 2 0 2 5 1 (m05_1false.1, m05_1true.1) := by
  rw [m05_1false.2, m05_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (5 : ℕ) ≠ 1) m05_1lo.2 m05_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

private noncomputable def m05 : List (ℕ × ℕ) := [(m05_0false.1, m05_0true.1), (m05_1false.1, m05_1true.1)]

private theorem hm05 : StageMomPosSound 0 2 0 2 5 m05 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm05_0
  · exact hm05_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 0 2 6 false) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 240274 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 0 2 6 false) (evalStageMom44PairSplitLen 0 2 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 240274 105454 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 false m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 true m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMomPosChSound 0 2 0 2 6 0 (m06_0false.1, m06_0true.1) := by
  rw [m06_0false.2, m06_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (6 : ℕ) ≠ 1) m06_0lo.2 m06_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 0 2 6 false) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 240274 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 0 2 6 false) (evalStageMom44PairSplitLen 0 2 6) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 240274 105454 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 false m06_1lo.1.1 m06_1lo.1.2 m06_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 true m06_1lo.1.1 m06_1lo.1.2 m06_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_1 : StageMomPosChSound 0 2 0 2 6 1 (m06_1false.1, m06_1true.1) := by
  rw [m06_1false.2, m06_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (6 : ℕ) ≠ 1) m06_1lo.2 m06_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

private noncomputable def m06 : List (ℕ × ℕ) := [(m06_0false.1, m06_0true.1), (m06_1false.1, m06_1true.1)]

private theorem hm06 : StageMomPosSound 0 2 0 2 6 m06 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm06_0
  · exact hm06_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 0 2 7 false) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 915 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 0 2 7 false) (evalStageMom44PairSplitLen 0 2 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 915 26365 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 false m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 true m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMomPosChSound 0 2 0 2 7 0 (m07_0false.1, m07_0true.1) := by
  rw [m07_0false.2, m07_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (7 : ℕ) ≠ 1) m07_0lo.2 m07_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 0 2 7 false) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 915 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 0 2 7 false) (evalStageMom44PairSplitLen 0 2 7) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 915 26365 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_1false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 false m07_1lo.1.1 m07_1lo.1.2 m07_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_1true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 true m07_1lo.1.1 m07_1lo.1.2 m07_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_1 : StageMomPosChSound 0 2 0 2 7 1 (m07_1false.1, m07_1true.1) := by
  rw [m07_1false.2, m07_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (7 : ℕ) ≠ 1) m07_1lo.2 m07_1win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

private noncomputable def m07 : List (ℕ × ℕ) := [(m07_0false.1, m07_0true.1), (m07_1false.1, m07_1true.1)]

private theorem hm07 : StageMomPosSound 0 2 0 2 7 m07 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm07_0
  · exact hm07_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 2 bias20 m01 m02 m03 m04 m05 m06 m07} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 2 0 2 pairs0 := by
  rw [pairs0, pairs0raw.2, bias20_eq]
  exact combineStageMomsPos_sound 0 (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 2 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMomPosChSound 1 2 0 2 1 0 m11_0.1 := by
  rw [m11_0.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_1 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 2 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_1 : StageMomPosChSound 1 2 0 2 1 1 m11_1.1 := by
  rw [m11_1.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

private noncomputable def m11 : List (ℕ × ℕ) := [m11_0.1, m11_1.1]

private theorem hm11 : StageMomPosSound 1 2 0 2 1 m11 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm11_0
  · exact hm11_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 1 2 2 false) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 20674559 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 1 2 2 false) (evalStageMom44PairSplitLen 1 2 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 20674559 727233 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 false m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 true m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMomPosChSound 1 2 0 2 2 0 (m12_0false.1, m12_0true.1) := by
  rw [m12_0false.2, m12_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (2 : ℕ) ≠ 1) m12_0lo.2 m12_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 1 2 2 false) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 20674559 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 1 2 2 false) (evalStageMom44PairSplitLen 1 2 2) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 20674559 727233 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 false m12_1lo.1.1 m12_1lo.1.2 m12_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 true m12_1lo.1.1 m12_1lo.1.2 m12_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_1 : StageMomPosChSound 1 2 0 2 2 1 (m12_1false.1, m12_1true.1) := by
  rw [m12_1false.2, m12_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (2 : ℕ) ≠ 1) m12_1lo.2 m12_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

private noncomputable def m12 : List (ℕ × ℕ) := [(m12_0false.1, m12_0true.1), (m12_1false.1, m12_1true.1)]

private theorem hm12 : StageMomPosSound 1 2 0 2 2 m12 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm12_0
  · exact hm12_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 1 2 3 false) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 16888830 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 1 2 3 false) (evalStageMom44PairSplitLen 1 2 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 16888830 727234 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 false m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 true m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMomPosChSound 1 2 0 2 3 0 (m13_0false.1, m13_0true.1) := by
  rw [m13_0false.2, m13_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (3 : ℕ) ≠ 1) m13_0lo.2 m13_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 1 2 3 false) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 16888830 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 1 2 3 false) (evalStageMom44PairSplitLen 1 2 3) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 16888830 727234 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 false m13_1lo.1.1 m13_1lo.1.2 m13_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 true m13_1lo.1.1 m13_1lo.1.2 m13_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_1 : StageMomPosChSound 1 2 0 2 3 1 (m13_1false.1, m13_1true.1) := by
  rw [m13_1false.2, m13_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (3 : ℕ) ≠ 1) m13_1lo.2 m13_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

private noncomputable def m13 : List (ℕ × ℕ) := [(m13_0false.1, m13_0true.1), (m13_1false.1, m13_1true.1)]

private theorem hm13 : StageMomPosSound 1 2 0 2 3 m13 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm13_0
  · exact hm13_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 1 2 4 false) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 13103101 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 1 2 4 false) (evalStageMom44PairSplitLen 1 2 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 13103101 727235 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 false m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 true m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMomPosChSound 1 2 0 2 4 0 (m14_0false.1, m14_0true.1) := by
  rw [m14_0false.2, m14_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (4 : ℕ) ≠ 1) m14_0lo.2 m14_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 1 2 4 false) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 13103101 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 1 2 4 false) (evalStageMom44PairSplitLen 1 2 4) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 13103101 727235 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 false m14_1lo.1.1 m14_1lo.1.2 m14_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 true m14_1lo.1.1 m14_1lo.1.2 m14_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_1 : StageMomPosChSound 1 2 0 2 4 1 (m14_1false.1, m14_1true.1) := by
  rw [m14_1false.2, m14_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (4 : ℕ) ≠ 1) m14_1lo.2 m14_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

private noncomputable def m14 : List (ℕ × ℕ) := [(m14_0false.1, m14_0true.1), (m14_1false.1, m14_1true.1)]

private theorem hm14 : StageMomPosSound 1 2 0 2 4 m14 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm14_0
  · exact hm14_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 1 2 5 false) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 2329342 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 1 2 5 false) (evalStageMom44PairSplitLen 1 2 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 2329342 181810 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 false m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 true m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMomPosChSound 1 2 0 2 5 0 (m15_0false.1, m15_0true.1) := by
  rw [m15_0false.2, m15_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (5 : ℕ) ≠ 1) m15_0lo.2 m15_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 1 2 5 false) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 2329342 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 1 2 5 false) (evalStageMom44PairSplitLen 1 2 5) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 2329342 181810 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 false m15_1lo.1.1 m15_1lo.1.2 m15_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 true m15_1lo.1.1 m15_1lo.1.2 m15_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_1 : StageMomPosChSound 1 2 0 2 5 1 (m15_1false.1, m15_1true.1) := by
  rw [m15_1false.2, m15_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (5 : ℕ) ≠ 1) m15_1lo.2 m15_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

private noncomputable def m15 : List (ℕ × ℕ) := [(m15_0false.1, m15_0true.1), (m15_1false.1, m15_1true.1)]

private theorem hm15 : StageMomPosSound 1 2 0 2 5 m15 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm15_0
  · exact hm15_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 1 2 6 false) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 345726 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 1 2 6 false) (evalStageMom44PairSplitLen 1 2 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 345726 45454 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 false m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 true m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMomPosChSound 1 2 0 2 6 0 (m16_0false.1, m16_0true.1) := by
  rw [m16_0false.2, m16_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (6 : ℕ) ≠ 1) m16_0lo.2 m16_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 1 2 6 false) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 345726 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 1 2 6 false) (evalStageMom44PairSplitLen 1 2 6) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 345726 45454 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 false m16_1lo.1.1 m16_1lo.1.2 m16_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 true m16_1lo.1.1 m16_1lo.1.2 m16_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_1 : StageMomPosChSound 1 2 0 2 6 1 (m16_1false.1, m16_1true.1) := by
  rw [m16_1false.2, m16_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (6 : ℕ) ≠ 1) m16_1lo.2 m16_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

private noncomputable def m16 : List (ℕ × ℕ) := [(m16_0false.1, m16_0true.1), (m16_1false.1, m16_1true.1)]

private theorem hm16 : StageMomPosSound 1 2 0 2 6 m16 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm16_0
  · exact hm16_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 1 2 7 false) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 27278 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 1 2 7 false) (evalStageMom44PairSplitLen 1 2 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 27278 11365 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 false m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 true m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMomPosChSound 1 2 0 2 7 0 (m17_0false.1, m17_0true.1) := by
  rw [m17_0false.2, m17_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (7 : ℕ) ≠ 1) m17_0lo.2 m17_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_1lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 1 2 7 false) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 27278 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_1win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 1 2 7 false) (evalStageMom44PairSplitLen 1 2 7) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 27278 11365 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_1false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 false m17_1lo.1.1 m17_1lo.1.2 m17_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_1true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 true m17_1lo.1.1 m17_1lo.1.2 m17_1win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_1 : StageMomPosChSound 1 2 0 2 7 1 (m17_1false.1, m17_1true.1) := by
  rw [m17_1false.2, m17_1true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (7 : ℕ) ≠ 1) m17_1lo.2 m17_1win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

private noncomputable def m17 : List (ℕ × ℕ) := [(m17_0false.1, m17_0true.1), (m17_1false.1, m17_1true.1)]

private theorem hm17 : StageMomPosSound 1 2 0 2 7 m17 := by
  refine ⟨by change 2 = 2 ^ (2 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (2 - 1 : ℕ) = (2 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 by omega) with
      rfl | rfl
  · exact hm17_0
  · exact hm17_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 2 bias21 m11 m12 m13 m14 m15 m16 m17} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 2 0 2 pairs1 := by
  rw [pairs1, pairs1raw.2, bias21_eq]
  exact combineStageMomsPos_sound 1 (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 2 (by decide))

end Block220

end QuadAP.Power
