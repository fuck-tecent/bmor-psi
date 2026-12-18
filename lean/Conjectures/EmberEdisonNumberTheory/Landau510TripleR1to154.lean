import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows9
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows17
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows33
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows41
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows57
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows65
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows81
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR9to12Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR33to36Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR57to60Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR81to84Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR105to108Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR129to132Exact
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR153to154Exact

namespace Landau.Landau510TripleR1to154Proof

private def chunk (start len : Nat) : Nat :=
  weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) start len

private theorem sharedChunkAdd (n b cell den width start left right : Nat) :
    weightedTripleChunkShared n b cell den width start (left + right) =
      weightedTripleChunkShared n b cell den width start left +
        weightedTripleChunkShared n b cell den width (start + left) right := by
  unfold weightedTripleChunkShared
  simpa only [Nat.add_assoc] using
    range_map_sum_add
      (fun index => weightedTripleRowTermShared n b cell den width (start + index + 1))
      left right

private theorem append (start left right x y : Nat)
    (hleft : chunk start left = x) (hright : chunk (start + left) right = y) :
    chunk start (left + right) = x + y :=
  (sharedChunkAdd 1200 300 510 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) start left right).trans
      (congrArg₂ Nat.add hleft hright)

private theorem prefixAdd (start len : Nat) :
    chunk 0 (start + len) = chunk 0 start + chunk start len := by
  simpa only [chunk, Nat.zero_add] using
    sharedChunkAdd 1200 300 510 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 0 start len

private theorem suffixOfPrefix (start len x y : Nat)
    (hstart : chunk 0 start = x) (hwhole : chunk 0 (start + len) = x + y) :
    chunk start len = y :=
  Nat.add_left_cancel <|
    (congrArg (fun value => value + chunk start len) hstart.symm).trans <|
      (prefixAdd start len).symm.trans hwhole

private theorem prefix0 : chunk 0 0 = 0 := rfl

private theorem prefix8 : chunk 0 8 = 53419973 :=
  append 0 0 8 0 53419973 prefix0 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows1.replay

private theorem prefix16 : chunk 0 16 = 410340889 :=
  append 0 8 8 53419973 356920916 prefix8 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows9.replay

private theorem prefix24 : chunk 0 24 = 1374196318 :=
  append 0 16 8 410340889 963855429 prefix16 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows17.replay

private theorem prefix32 : chunk 0 32 = 3178381809 :=
  append 0 24 8 1374196318 1804185491 prefix24 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows25.replay

private theorem prefix40 : chunk 0 40 = 5963165689 :=
  append 0 32 8 3178381809 2784783880 prefix32 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows33.replay

private theorem prefix48 : chunk 0 48 = 9837176386 :=
  append 0 40 8 5963165689 3874010697 prefix40 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows41.replay

private theorem prefix56 : chunk 0 56 = 14886925557 :=
  append 0 48 8 9837176386 5049749171 prefix48 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows49.replay

private theorem prefix64 : chunk 0 64 = 21174083175 :=
  append 0 56 8 14886925557 6287157618 prefix56 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows57.replay

private theorem prefix72 : chunk 0 72 = 28739957827 :=
  append 0 64 8 21174083175 7565874652 prefix64 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows65.replay

private theorem prefix80 : chunk 0 80 = 37609502234 :=
  append 0 72 8 28739957827 8869544407 prefix72 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows73.replay

private theorem prefix88 : chunk 0 88 = 47794402792 :=
  append 0 80 8 37609502234 10184900558 prefix80 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows81.replay

private theorem prefix96 : chunk 0 96 = 59248773606 :=
  append 0 88 8 47794402792 11454370814 prefix88 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows89.replay

private theorem prefix104 : chunk 0 104 = 71813251964 :=
  append 0 96 8 59248773606 12564478358 prefix96 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows97.replay

private theorem prefix112 : chunk 0 112 = 85313709901 :=
  append 0 104 8 71813251964 13500457937 prefix104 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows105.replay

private theorem prefix120 : chunk 0 120 = 99574357055 :=
  append 0 112 8 85313709901 14260647154 prefix112 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows113.replay

private theorem prefix128 : chunk 0 128 = 114414647612 :=
  append 0 120 8 99574357055 14840290557 prefix120 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows121.replay

private theorem prefix136 : chunk 0 136 = 129910100362 :=
  append 0 128 8 114414647612 15495452750 prefix128 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows129.replay

private theorem prefix144 : chunk 0 144 = 146901531634 :=
  append 0 136 8 129910100362 16991431272 prefix136 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows137.replay

private theorem prefix152 : chunk 0 152 = 165404666085 :=
  append 0 144 8 146901531634 18503134451 prefix144 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to299.Rows145.replay

private theorem prefix12 : chunk 0 12 = 176546357 :=
  append 0 8 4 53419973 123126384 prefix8 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR9to12Exact

private theorem prefix36 : chunk 0 36 = 4441022650 :=
  append 0 32 4 3178381809 1262640841 prefix32 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR33to36Exact

private theorem prefix60 : chunk 0 60 = 17872820431 :=
  append 0 56 4 14886925557 2985894874 prefix56 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR57to60Exact

private theorem prefix84 : chunk 0 84 = 42537285630 :=
  append 0 80 4 37609502234 4927783396 prefix80 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR81to84Exact

private theorem prefix108 : chunk 0 108 = 78457394162 :=
  append 0 104 4 71813251964 6644142198 prefix104 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR105to108Exact

private theorem prefix132 : chunk 0 132 = 122004752332 :=
  append 0 128 4 114414647612 7590104720 prefix128 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR129to132Exact

private theorem prefix154 : chunk 0 154 = 170257812074 :=
  append 0 152 2 165404666085 4853145989 prefix152 Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR153to154Exact

theorem rows1_12 : chunk 0 12 = 176546357 :=
  prefix12

theorem rows13_24 : chunk 12 12 = 1197649961 :=
  suffixOfPrefix 12 12 176546357 1197649961 prefix12 prefix24

theorem rows25_36 : chunk 24 12 = 3066826332 :=
  suffixOfPrefix 24 12 1374196318 3066826332 prefix24 prefix36

theorem rows37_48 : chunk 36 12 = 5396153736 :=
  suffixOfPrefix 36 12 4441022650 5396153736 prefix36 prefix48

theorem rows49_60 : chunk 48 12 = 8035644045 :=
  suffixOfPrefix 48 12 9837176386 8035644045 prefix48 prefix60

theorem rows61_72 : chunk 60 12 = 10867137396 :=
  suffixOfPrefix 60 12 17872820431 10867137396 prefix60 prefix72

theorem rows73_84 : chunk 72 12 = 13797327803 :=
  suffixOfPrefix 72 12 28739957827 13797327803 prefix72 prefix84

theorem rows85_96 : chunk 84 12 = 16711487976 :=
  suffixOfPrefix 84 12 42537285630 16711487976 prefix84 prefix96

theorem rows97_108 : chunk 96 12 = 19208620556 :=
  suffixOfPrefix 96 12 59248773606 19208620556 prefix96 prefix108

theorem rows109_120 : chunk 108 12 = 21116962893 :=
  suffixOfPrefix 108 12 78457394162 21116962893 prefix108 prefix120

theorem rows121_132 : chunk 120 12 = 22430395277 :=
  suffixOfPrefix 120 12 99574357055 22430395277 prefix120 prefix132

theorem rows133_144 : chunk 132 12 = 24896779302 :=
  suffixOfPrefix 132 12 122004752332 24896779302 prefix132 prefix144

theorem rows145_154 : chunk 144 10 = 23356280440 :=
  suffixOfPrefix 144 10 146901531634 23356280440 prefix144 prefix154

end Landau.Landau510TripleR1to154Proof

theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154 :
    (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 0 12 = 176546357) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 12 12 = 1197649961) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 24 12 = 3066826332) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 36 12 = 5396153736) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 48 12 = 8035644045) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 60 12 = 10867137396) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 72 12 = 13797327803) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 84 12 = 16711487976) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 96 12 = 19208620556) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 108 12 = 21116962893) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 120 12 = 22430395277) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 132 12 = 24896779302) ∧
      (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 144 10 = 23356280440) :=
  ⟨Landau.Landau510TripleR1to154Proof.rows1_12,
    Landau.Landau510TripleR1to154Proof.rows13_24,
    Landau.Landau510TripleR1to154Proof.rows25_36,
    Landau.Landau510TripleR1to154Proof.rows37_48,
    Landau.Landau510TripleR1to154Proof.rows49_60,
    Landau.Landau510TripleR1to154Proof.rows61_72,
    Landau.Landau510TripleR1to154Proof.rows73_84,
    Landau.Landau510TripleR1to154Proof.rows85_96,
    Landau.Landau510TripleR1to154Proof.rows97_108,
    Landau.Landau510TripleR1to154Proof.rows109_120,
    Landau.Landau510TripleR1to154Proof.rows121_132,
    Landau.Landau510TripleR1to154Proof.rows133_144,
    Landau.Landau510TripleR1to154Proof.rows145_154⟩
