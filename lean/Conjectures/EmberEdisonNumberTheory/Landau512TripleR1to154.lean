import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR1to4Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR5to8Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR9to12Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR13to16Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR17to20Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR21to24Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR25to28Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR29to32Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR33to36Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR37to40Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR41to44Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR45to48Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR49to52Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR53to56Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR57to60Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR61to64Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR65to68Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR69to72Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR73to76Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR77to80Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR81to84Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR85to88Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR89to92Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR93to96Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR97to100Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR101to104Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR105to108Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR109to112Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR113to116Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR117to120Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR121to124Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR125to128Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR129to132Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR133to136Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR137to140Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR141to144Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR145to148Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR149to152Exact
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR153to154Exact

namespace Landau.Landau512TripleR1to154Proof

private def chunk (start len : Nat) : Nat :=
  weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start len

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
  (sharedChunkAdd 1200 300 512 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start left right).trans
      (congrArg₂ Nat.add hleft hright)

theorem rows1_12 : chunk 0 12 = 179262703 := by
  have combined : chunk 0 8 = 54248511 :=
    append 0 4 4 6657179 47591332 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR1to4Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR5to8Exact
  exact append 0 8 4 54248511 125014192 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR9to12Exact

theorem rows13_24 : chunk 12 12 = 1203724034 := by
  have combined : chunk 12 8 = 624133645 :=
    append 12 4 4 235927898 388205747 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR13to16Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR17to20Exact
  exact append 12 8 4 624133645 579590389 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR21to24Exact

theorem rows25_36 : chunk 24 12 = 3103641674 := by
  have combined : chunk 24 8 = 1824036945 :=
    append 24 4 4 794890370 1029146575 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR25to28Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR29to32Exact
  exact append 24 8 4 1824036945 1279604729 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR33to36Exact

theorem rows37_48 : chunk 36 12 = 5472469964 := by
  have combined : chunk 36 8 = 3364059468 :=
    append 36 4 4 1543796009 1820263459 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR37to40Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR41to44Exact
  exact append 36 8 4 3364059468 2108410496 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR45to48Exact

theorem rows49_60 : chunk 48 12 = 8146540040 := by
  have combined : chunk 48 8 = 5119762972 :=
    append 48 4 4 2406581919 2713181053 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR49to52Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR53to56Exact
  exact append 48 8 4 5119762972 3026777068 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR57to60Exact

theorem rows61_72 : chunk 60 12 = 11013430450 := by
  have combined : chunk 60 8 = 7016052307 :=
    append 60 4 4 3346087808 3669964499 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR61to64Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR65to68Exact
  exact append 60 8 4 7016052307 3997378143 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR69to72Exact

theorem rows73_84 : chunk 72 12 = 13978736320 := by
  have combined : chunk 72 8 = 8986634964 :=
    append 72 4 4 4327407367 4659227597 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR73to76Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR77to80Exact
  exact append 72 8 4 8986634964 4992101356 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR81to84Exact

theorem rows85_96 : chunk 84 12 = 16933623171 := by
  have combined : chunk 84 8 = 10976785354 :=
    append 84 4 4 5325331726 5651453628 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR85to88Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR89to92Exact
  exact append 84 8 4 10976785354 5956837817 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR93to96Exact

theorem rows97_108 : chunk 96 12 = 19483457396 := by
  have combined : chunk 96 8 = 12742082715 :=
    append 96 4 4 6240267030 6501815685 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR97to100Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR101to104Exact
  exact append 96 8 4 12742082715 6741374681 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR105to108Exact

theorem rows109_120 : chunk 108 12 = 21440661262 := by
  have combined : chunk 108 8 = 14113369910 :=
    append 108 4 4 6958986859 7154383051 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR109to112Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR113to116Exact
  exact append 108 8 4 14113369910 7327291352 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR117to120Exact

theorem rows121_132 : chunk 120 12 = 22789089236 := by
  have combined : chunk 120 8 = 15081517719 :=
    append 120 4 4 7477438316 7604079403 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR121to124Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR125to128Exact
  exact append 120 8 4 15081517719 7707571517 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR129to132Exact

theorem rows133_144 : chunk 132 12 = 25181640191 := by
  have combined : chunk 132 8 = 16393334909 :=
    append 132 4 4 7996337716 8396997193 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR133to136Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR137to140Exact
  exact append 132 8 4 16393334909 8788305282 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR141to144Exact

theorem rows145_154 : chunk 144 10 = 23619920505 := by
  have combined : chunk 144 8 = 18712245883 :=
    append 144 4 4 9170082498 9542163385 Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR145to148Exact Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR149to152Exact
  exact append 144 8 2 18712245883 4907674622 combined Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR153to154Exact

end Landau.Landau512TripleR1to154Proof

theorem Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154 :
    (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 0 12 = 179262703) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 12 12 = 1203724034) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 24 12 = 3103641674) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 36 12 = 5472469964) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 48 12 = 8146540040) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 60 12 = 11013430450) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 72 12 = 13978736320) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 84 12 = 16933623171) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 96 12 = 19483457396) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 108 12 = 21440661262) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 120 12 = 22789089236) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 132 12 = 25181640191) ∧
      (Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 144 10 = 23619920505) :=
  ⟨Landau.Landau512TripleR1to154Proof.rows1_12,
    Landau.Landau512TripleR1to154Proof.rows13_24,
    Landau.Landau512TripleR1to154Proof.rows25_36,
    Landau.Landau512TripleR1to154Proof.rows37_48,
    Landau.Landau512TripleR1to154Proof.rows49_60,
    Landau.Landau512TripleR1to154Proof.rows61_72,
    Landau.Landau512TripleR1to154Proof.rows73_84,
    Landau.Landau512TripleR1to154Proof.rows85_96,
    Landau.Landau512TripleR1to154Proof.rows97_108,
    Landau.Landau512TripleR1to154Proof.rows109_120,
    Landau.Landau512TripleR1to154Proof.rows121_132,
    Landau.Landau512TripleR1to154Proof.rows133_144,
    Landau.Landau512TripleR1to154Proof.rows145_154⟩
