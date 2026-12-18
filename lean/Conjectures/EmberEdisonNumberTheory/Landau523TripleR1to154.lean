import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR1to4Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR5to8Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR9to12Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR13to16Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR17to20Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR21to24Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR25to28Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR29to32Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR33to36Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR37to40Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR41to44Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR45to48Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR49to52Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR53to56Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR57to60Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR61to64Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR65to68Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR69to72Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR73to76Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR77to80Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR81to84Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR85to88Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR89to92Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR93to96Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR97to100Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR101to104Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR105to108Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR109to112Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR113to116Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR117to120Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR121to124Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR125to128Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR129to132Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR133to136Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR137to140Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR141to144Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR145to148Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR149to152Exact
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR153to154Exact

namespace Landau.Landau523TripleR1to154Proof

private def chunk (start len : Nat) : Nat :=
  weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) start len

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
  (sharedChunkAdd 1200 300 523 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) start left right).trans
      (congrArg₂ Nat.add hleft hright)

theorem rows1_12 : chunk 0 12 = 195056341 := by
  have combined : chunk 0 8 = 59068304 :=
    append 0 4 4 7253750 51814554 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR1to4Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR5to8Exact
  exact append 0 8 4 59068304 135988037 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR9to12Exact

theorem rows13_24 : chunk 12 12 = 1254700255 := by
  have combined : chunk 12 8 = 660290211 :=
    append 12 4 4 254952900 405337311 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR13to16Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR17to20Exact
  exact append 12 8 4 660290211 594410044 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR21to24Exact

theorem rows25_36 : chunk 24 12 = 3273772377 := by
  have combined : chunk 24 8 = 1910559876 :=
    append 24 4 4 825168633 1085391243 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR25to28Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR29to32Exact
  exact append 24 8 4 1910559876 1363212501 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR33to36Exact

theorem rows37_48 : chunk 36 12 = 5890415337 := by
  have combined : chunk 36 8 = 3615730909 :=
    append 36 4 4 1655595040 1960135869 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR37to40Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR41to44Exact
  exact append 36 8 4 3615730909 2274684428 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR45to48Exact

theorem rows49_60 : chunk 48 12 = 8786857592 := by
  have combined : chunk 48 8 = 5523997018 :=
    append 48 4 4 2597314771 2926682247 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR49to52Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR53to56Exact
  exact append 48 8 4 5523997018 3262860574 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR57to60Exact

theorem rows61_72 : chunk 60 12 = 11857469557 := by
  have combined : chunk 60 8 = 7556163851 :=
    append 60 4 4 3604824135 3951339716 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR61to64Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR65to68Exact
  exact append 60 8 4 7556163851 4301305706 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR69to72Exact

theorem rows73_84 : chunk 72 12 = 15024087327 := by
  have combined : chunk 72 8 = 9661498803 :=
    append 72 4 4 4653738486 5007760317 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR73to76Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR77to80Exact
  exact append 72 8 4 9661498803 5362588524 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR81to84Exact

theorem rows85_96 : chunk 84 12 = 18199831205 := by
  have combined : chunk 84 8 = 11788724668 :=
    append 84 4 4 5717525856 6071198812 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR85to88Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR89to92Exact
  exact append 84 8 4 11788724668 6411106537 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR93to96Exact

theorem rows97_108 : chunk 96 12 = 21043578619 := by
  have combined : chunk 96 8 = 13750250232 :=
    append 96 4 4 6728097368 7022152864 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR97to100Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR101to104Exact
  exact append 96 8 4 13750250232 7293328387 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR105to108Exact

theorem rows109_120 : chunk 108 12 = 23277212117 := by
  have combined : chunk 108 8 = 15308320416 :=
    append 108 4 4 7541545699 7766774717 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR109to112Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR113to116Exact
  exact append 108 8 4 15308320416 7968891701 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR117to120Exact

theorem rows121_132 : chunk 120 12 = 24881451112 := by
  have combined : chunk 120 8 = 16449387804 :=
    append 120 4 4 8147393179 8301994625 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR121to124Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR125to128Exact
  exact append 120 8 4 16449387804 8432063308 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR129to132Exact

theorem rows133_144 : chunk 132 12 = 26635651211 := by
  have combined : chunk 132 8 = 17377729649 :=
    append 132 4 4 8538312141 8839417508 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR133to136Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR137to140Exact
  exact append 132 8 4 17377729649 9257921562 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR141to144Exact

theorem rows145_154 : chunk 144 10 = 24909877304 := by
  have combined : chunk 144 8 = 19731261066 :=
    append 144 4 4 9666441454 10064819612 Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR145to148Exact Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR149to152Exact
  exact append 144 8 2 19731261066 5178616238 combined Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR153to154Exact

end Landau.Landau523TripleR1to154Proof

theorem Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154 :
    (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 0 12 = 195056341) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 12 12 = 1254700255) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 24 12 = 3273772377) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 36 12 = 5890415337) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 48 12 = 8786857592) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 60 12 = 11857469557) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 72 12 = 15024087327) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 84 12 = 18199831205) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 96 12 = 21043578619) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 108 12 = 23277212117) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 120 12 = 24881451112) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 132 12 = 26635651211) ∧
      (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 144 10 = 24909877304) :=
  ⟨Landau.Landau523TripleR1to154Proof.rows1_12,
    Landau.Landau523TripleR1to154Proof.rows13_24,
    Landau.Landau523TripleR1to154Proof.rows25_36,
    Landau.Landau523TripleR1to154Proof.rows37_48,
    Landau.Landau523TripleR1to154Proof.rows49_60,
    Landau.Landau523TripleR1to154Proof.rows61_72,
    Landau.Landau523TripleR1to154Proof.rows73_84,
    Landau.Landau523TripleR1to154Proof.rows85_96,
    Landau.Landau523TripleR1to154Proof.rows97_108,
    Landau.Landau523TripleR1to154Proof.rows109_120,
    Landau.Landau523TripleR1to154Proof.rows121_132,
    Landau.Landau523TripleR1to154Proof.rows133_144,
    Landau.Landau523TripleR1to154Proof.rows145_154⟩
