import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power100B

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block100

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMom0 0 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMom0Sound 0 1 0 1 m01_0.1 := by
  rw [m01_0.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb1 (stageSmall 1 (by decide) 1 (by decide))

private noncomputable def m01 : ℕ × ℕ := m01_0.1

private theorem hm01 : StageMom0Sound 0 1 0 1 m01 := hm01_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 2) (stageW0 0 1 2 false) b2} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 37974655 b2}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 2) (KStage 1 2) (stageW0 0 1 2 false) (evalStageMom44PairSplitLen 0 1 2) b2} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 37974655 3374465 b2}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 2 false m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 2 true m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMom0Sound 0 1 0 2 (m02_0false.1, m02_0true.1) := by
  rw [m02_0false.2, m02_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (2 : ℕ) ≠ 1) m02_0lo.2 m02_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb2 (stageSmall 1 (by decide) 2 (by decide))

private noncomputable def m02 : ℕ × ℕ := (m02_0false.1, m02_0true.1)

private theorem hm02 : StageMom0Sound 0 1 0 2 m02 := hm02_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 3) (stageW0 0 1 3 false) b3} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 30403198 b3}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 3) (KStage 1 3) (stageW0 0 1 3 false) (evalStageMom44PairSplitLen 0 1 3) b3} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 30403198 3374466 b3}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 3 false m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 3 true m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMom0Sound 0 1 0 3 (m03_0false.1, m03_0true.1) := by
  rw [m03_0false.2, m03_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (3 : ℕ) ≠ 1) m03_0lo.2 m03_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb3 (stageSmall 1 (by decide) 3 (by decide))

private noncomputable def m03 : ℕ × ℕ := (m03_0false.1, m03_0true.1)

private theorem hm03 : StageMom0Sound 0 1 0 3 m03 := hm03_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 4) (stageW0 0 1 4 false) b4} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 22831741 b4}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 4) (KStage 1 4) (stageW0 0 1 4 false) (evalStageMom44PairSplitLen 0 1 4) b4} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 22831741 3374467 b4}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 4 false m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 4 true m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMom0Sound 0 1 0 4 (m04_0false.1, m04_0true.1) := by
  rw [m04_0false.2, m04_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (4 : ℕ) ≠ 1) m04_0lo.2 m04_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb4 (stageSmall 1 (by decide) 4 (by decide))

private noncomputable def m04 : ℕ × ℕ := (m04_0false.1, m04_0true.1)

private theorem hm04 : StageMom0Sound 0 1 0 4 m04 := hm04_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 5) (stageW0 0 1 5 false) b5} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 3815070 b5}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 5) (KStage 1 5) (stageW0 0 1 5 false) (evalStageMom44PairSplitLen 0 1 5) b5} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 3815070 843618 b5}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 5 false m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 5 true m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMom0Sound 0 1 0 5 (m05_0false.1, m05_0true.1) := by
  rw [m05_0false.2, m05_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (5 : ℕ) ≠ 1) m05_0lo.2 m05_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb5 (stageSmall 1 (by decide) 5 (by decide))

private noncomputable def m05 : ℕ × ℕ := (m05_0false.1, m05_0true.1)

private theorem hm05 : StageMom0Sound 0 1 0 5 m05 := hm05_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 6) (stageW0 0 1 6 false) b6} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 480550 b6}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 6) (KStage 1 6) (stageW0 0 1 6 false) (evalStageMom44PairSplitLen 0 1 6) b6} := by
  change {x : ℕ // x = extractWin44to30 20 655360 480550 210906 b6}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 6 false m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 6 true m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMom0Sound 0 1 0 6 (m06_0false.1, m06_0true.1) := by
  rw [m06_0false.2, m06_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (6 : ℕ) ≠ 1) m06_0lo.2 m06_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb6 (stageSmall 1 (by decide) 6 (by decide))

private noncomputable def m06 : ℕ × ℕ := (m06_0false.1, m06_0true.1)

private theorem hm06 : StageMom0Sound 0 1 0 6 m06 := hm06_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 7) (stageW0 0 1 7 false) b7} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 1832 b7}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 7) (KStage 1 7) (stageW0 0 1 7 false) (evalStageMom44PairSplitLen 0 1 7) b7} := by
  change {x : ℕ // x = extractWin44to30 18 163840 1832 52728 b7}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 7 false m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 1 7 true m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMom0Sound 0 1 0 7 (m07_0false.1, m07_0true.1) := by
  rw [m07_0false.2, m07_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (7 : ℕ) ≠ 1) m07_0lo.2 m07_0win.2]
  exact stageMom0_sound 0 (by decide) (by decide) hb7 (stageSmall 1 (by decide) 7 (by decide))

private noncomputable def m07 : ℕ × ℕ := (m07_0false.1, m07_0true.1)

private theorem hm07 : StageMom0Sound 0 1 0 7 m07 := hm07_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = [combineStageMoms0 bias10 m01 m02 m03 m04 m05 m06 m07]} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 1 0 0 pairs0 := by
  rw [pairs0, pairs0raw.2, bias10_eq]
  exact combineStageMoms0_sound 0 (by decide) (atom_logBin_supp 1 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMom0 1 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMom0Sound 1 1 0 1 m11_0.1 := by
  rw [m11_0.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb1 (stageSmall 1 (by decide) 1 (by decide))

private noncomputable def m11 : ℕ × ℕ := m11_0.1

private theorem hm11 : StageMom0Sound 1 1 0 1 m11 := hm11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 2) (stageW0 1 1 2 false) b2} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 41349119 b2}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 2) (KStage 1 2) (stageW0 1 1 2 false) (evalStageMom44PairSplitLen 1 1 2) b2} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 41349119 1454465 b2}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 2 false m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 2 true m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMom0Sound 1 1 0 2 (m12_0false.1, m12_0true.1) := by
  rw [m12_0false.2, m12_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (2 : ℕ) ≠ 1) m12_0lo.2 m12_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb2 (stageSmall 1 (by decide) 2 (by decide))

private noncomputable def m12 : ℕ × ℕ := (m12_0false.1, m12_0true.1)

private theorem hm12 : StageMom0Sound 1 1 0 2 m12 := hm12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 3) (stageW0 1 1 3 false) b3} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 33777662 b3}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 3) (KStage 1 3) (stageW0 1 1 3 false) (evalStageMom44PairSplitLen 1 1 3) b3} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 33777662 1454466 b3}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 3 false m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 3 true m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMom0Sound 1 1 0 3 (m13_0false.1, m13_0true.1) := by
  rw [m13_0false.2, m13_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (3 : ℕ) ≠ 1) m13_0lo.2 m13_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb3 (stageSmall 1 (by decide) 3 (by decide))

private noncomputable def m13 : ℕ × ℕ := (m13_0false.1, m13_0true.1)

private theorem hm13 : StageMom0Sound 1 1 0 3 m13 := hm13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 4) (stageW0 1 1 4 false) b4} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 26206205 b4}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 4) (KStage 1 4) (stageW0 1 1 4 false) (evalStageMom44PairSplitLen 1 1 4) b4} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 26206205 1454467 b4}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 4 false m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 4 true m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMom0Sound 1 1 0 4 (m14_0false.1, m14_0true.1) := by
  rw [m14_0false.2, m14_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (4 : ℕ) ≠ 1) m14_0lo.2 m14_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb4 (stageSmall 1 (by decide) 4 (by decide))

private noncomputable def m14 : ℕ × ℕ := (m14_0false.1, m14_0true.1)

private theorem hm14 : StageMom0Sound 1 1 0 4 m14 := hm14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 5) (stageW0 1 1 5 false) b5} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 4658686 b5}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 5) (KStage 1 5) (stageW0 1 1 5 false) (evalStageMom44PairSplitLen 1 1 5) b5} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 4658686 363618 b5}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 5 false m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 5 true m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMom0Sound 1 1 0 5 (m15_0false.1, m15_0true.1) := by
  rw [m15_0false.2, m15_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (5 : ℕ) ≠ 1) m15_0lo.2 m15_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb5 (stageSmall 1 (by decide) 5 (by decide))

private noncomputable def m15 : ℕ × ℕ := (m15_0false.1, m15_0true.1)

private theorem hm15 : StageMom0Sound 1 1 0 5 m15 := hm15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 6) (stageW0 1 1 6 false) b6} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 691454 b6}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 6) (KStage 1 6) (stageW0 1 1 6 false) (evalStageMom44PairSplitLen 1 1 6) b6} := by
  change {x : ℕ // x = extractWin44to30 20 655360 691454 90906 b6}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 6 false m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 6 true m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMom0Sound 1 1 0 6 (m16_0false.1, m16_0true.1) := by
  rw [m16_0false.2, m16_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (6 : ℕ) ≠ 1) m16_0lo.2 m16_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb6 (stageSmall 1 (by decide) 6 (by decide))

private noncomputable def m16 : ℕ × ℕ := (m16_0false.1, m16_0true.1)

private theorem hm16 : StageMom0Sound 1 1 0 6 m16 := hm16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 1 7) (stageW0 1 1 7 false) b7} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 54558 b7}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 1 7) (KStage 1 7) (stageW0 1 1 7 false) (evalStageMom44PairSplitLen 1 1 7) b7} := by
  change {x : ℕ // x = extractWin44to30 18 163840 54558 22728 b7}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 7 false m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 1 7 true m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMom0Sound 1 1 0 7 (m17_0false.1, m17_0true.1) := by
  rw [m17_0false.2, m17_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (7 : ℕ) ≠ 1) m17_0lo.2 m17_0win.2]
  exact stageMom0_sound 1 (by decide) (by decide) hb7 (stageSmall 1 (by decide) 7 (by decide))

private noncomputable def m17 : ℕ × ℕ := (m17_0false.1, m17_0true.1)

private theorem hm17 : StageMom0Sound 1 1 0 7 m17 := hm17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = [combineStageMoms0 bias11 m11 m12 m13 m14 m15 m16 m17]} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 1 0 0 pairs1 := by
  rw [pairs1, pairs1raw.2, bias11_eq]
  exact combineStageMoms0_sound 1 (by decide) (atom_logBin_supp 1 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 1 (by decide))

end Block100

end QuadAP.Power
