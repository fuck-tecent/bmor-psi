import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows13
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows25
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows37
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows49
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows61
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows73
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows85
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows97
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows105
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows113
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows121
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows129
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows137
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows145
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR105to108Exact
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR129to132Exact
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR153to154Exact

namespace Landau.Landau511TripleR1to154Proof

private def chunk (start len : Nat) : Nat :=
  weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) start len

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
  (sharedChunkAdd 1200 300 511 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) start left right).trans
      (congrArg₂ Nat.add hleft hright)

private theorem prefixAdd (start len : Nat) :
    chunk 0 (start + len) = chunk 0 start + chunk start len := by
  simpa only [chunk, Nat.zero_add] using
    sharedChunkAdd 1200 300 511 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 0 start len

private theorem suffixOfPrefix (start len x y : Nat)
    (hstart : chunk 0 start = x) (hwhole : chunk 0 (start + len) = x + y) :
    chunk start len = y :=
  Nat.add_left_cancel <|
    (congrArg (fun value => value + chunk start len) hstart.symm).trans <|
      (prefixAdd start len).symm.trans hwhole

private theorem prefix0 : chunk 0 0 = 0 := rfl

private theorem prefix12 : chunk 0 12 = 177897746 :=
  append 0 0 12 0 177897746 prefix0 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows1.replay

private theorem prefix24 : chunk 0 24 = 1378527022 :=
  append 0 12 12 177897746 1200629276 prefix12 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows13.replay

private theorem prefix36 : chunk 0 36 = 4463962238 :=
  append 0 24 12 1378527022 3085435216 prefix24 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows25.replay

private theorem prefix48 : chunk 0 48 = 9898144595 :=
  append 0 36 12 4463962238 5434182357 prefix36 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows37.replay

private theorem prefix60 : chunk 0 60 = 17988981684 :=
  append 0 48 12 9898144595 8090837089 prefix48 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows49.replay

private theorem prefix72 : chunk 0 72 = 28928935110 :=
  append 0 60 12 17988981684 10939953426 prefix60 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows61.replay

private theorem prefix84 : chunk 0 84 = 42816563902 :=
  append 0 72 12 28928935110 13887628792 prefix72 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows73.replay

private theorem prefix96 : chunk 0 96 = 59638715229 :=
  append 0 84 12 42816563902 16822151327 prefix84 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows85.replay

private theorem prefix104 : chunk 0 104 = 72291699377 :=
  append 0 96 8 59638715229 12652984148 prefix96 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows97.replay

private theorem prefix112 : chunk 0 112 = 85891789226 :=
  append 0 104 8 72291699377 13600089849 prefix104 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows105.replay

private theorem prefix120 : chunk 0 120 = 100262603891 :=
  append 0 112 8 85891789226 14370814665 prefix112 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows113.replay

private theorem prefix128 : chunk 0 128 = 115223143825 :=
  append 0 120 8 100262603891 14960539934 prefix120 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows121.replay

private theorem prefix136 : chunk 0 136 = 130797714289 :=
  append 0 128 8 115223143825 15574570464 prefix128 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows129.replay

private theorem prefix144 : chunk 0 144 = 147849366965 :=
  append 0 136 8 130797714289 17051652676 prefix136 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows137.replay

private theorem prefix152 : chunk 0 152 = 166424369878 :=
  append 0 144 8 147849366965 18575002913 prefix144 Conjectures.EmberEdisonNumberTheory.Landau511TripleR97to160.Rows145.replay

private theorem prefix108 : chunk 0 108 = 78984301527 :=
  append 0 104 4 72291699377 6692602150 prefix104 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR105to108Exact

private theorem prefix132 : chunk 0 132 = 122866715763 :=
  append 0 128 4 115223143825 7643571938 prefix128 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR129to132Exact

private theorem prefix154 : chunk 0 154 = 171297198526 :=
  append 0 152 2 166424369878 4872828648 prefix152 Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR153to154Exact

theorem rows1_12 : chunk 0 12 = 177897746 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows1.replay

theorem rows13_24 : chunk 12 12 = 1200629276 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows13.replay

theorem rows25_36 : chunk 24 12 = 3085435216 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows25.replay

theorem rows37_48 : chunk 36 12 = 5434182357 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows37.replay

theorem rows49_60 : chunk 48 12 = 8090837089 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows49.replay

theorem rows61_72 : chunk 60 12 = 10939953426 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows61.replay

theorem rows73_84 : chunk 72 12 = 13887628792 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows73.replay

theorem rows85_96 : chunk 84 12 = 16822151327 :=
  Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to96.Rows85.replay

theorem rows97_108 : chunk 96 12 = 19345586298 :=
  suffixOfPrefix 96 12 59638715229 19345586298 prefix96 prefix108

theorem rows109_120 : chunk 108 12 = 21278302364 :=
  suffixOfPrefix 108 12 78984301527 21278302364 prefix108 prefix120

theorem rows121_132 : chunk 120 12 = 22604111872 :=
  suffixOfPrefix 120 12 100262603891 22604111872 prefix120 prefix132

theorem rows133_144 : chunk 132 12 = 24982651202 :=
  suffixOfPrefix 132 12 122866715763 24982651202 prefix132 prefix144

theorem rows145_154 : chunk 144 10 = 23447831561 :=
  suffixOfPrefix 144 10 147849366965 23447831561 prefix144 prefix154

end Landau.Landau511TripleR1to154Proof

theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154 :
    (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 0 12 = 177897746) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 12 12 = 1200629276) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 24 12 = 3085435216) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 36 12 = 5434182357) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 48 12 = 8090837089) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 60 12 = 10939953426) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 72 12 = 13887628792) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 84 12 = 16822151327) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 96 12 = 19345586298) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 108 12 = 21278302364) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 120 12 = 22604111872) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 132 12 = 24982651202) ∧
      (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 144 10 = 23447831561) :=
  ⟨Landau.Landau511TripleR1to154Proof.rows1_12,
    Landau.Landau511TripleR1to154Proof.rows13_24,
    Landau.Landau511TripleR1to154Proof.rows25_36,
    Landau.Landau511TripleR1to154Proof.rows37_48,
    Landau.Landau511TripleR1to154Proof.rows49_60,
    Landau.Landau511TripleR1to154Proof.rows61_72,
    Landau.Landau511TripleR1to154Proof.rows73_84,
    Landau.Landau511TripleR1to154Proof.rows85_96,
    Landau.Landau511TripleR1to154Proof.rows97_108,
    Landau.Landau511TripleR1to154Proof.rows109_120,
    Landau.Landau511TripleR1to154Proof.rows121_132,
    Landau.Landau511TripleR1to154Proof.rows133_144,
    Landau.Landau511TripleR1to154Proof.rows145_154⟩
