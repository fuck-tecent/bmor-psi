import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock14
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock1
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock15
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock16
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock23 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 16677303170647500000000⟩, ⟨0, 16677301427567520000000⟩)
  | .score2 => (⟨0, 208526887753420611017856⟩, ⟨0, 208526729095620709810916⟩)
  | .score3 => (⟨385537471286046060000000, 0⟩, ⟨385537783295026800000000, 0⟩)
  | .score4 => (⟨218409524242517761221536, 0⟩, ⟨218409683933216100367740, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨208526729095620709810916, 0⟩, ⟨208526887753420611017856, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30254287183860708, 0⟩, ⟨30254322951581616, 0⟩)
  | .rough => (⟨27926138276078740000000, 0⟩, ⟨27926159309088120000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk001_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk001 compactSamplesD6Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk001 compactSamplesD6Chunk001_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk001_ledger : (compactLinkedCheck geometryD6Chunk001 priceD6Chunk001_scores priceD6Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk001) 146932807680000000000000 383507783460) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk001_checked : compactChargeCheck geometryD6Chunk001 priceD6Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk001_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk001) 146932807680000000000000 383507783460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk001_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 39388772004690030000000⟩, ⟨0, 39388743621091410000000⟩)
  | .score2 => (⟨0, 182741036432832277746956⟩, ⟨0, 182740893930844058612816⟩)
  | .score3 => (⟨319260038690180250000000, 0⟩, ⟨319260293091331470000000, 0⟩)
  | .score4 => (⟨186221211110698645365692, 0⟩, ⟨186221353716478723936280, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨182740893930844058612816, 0⟩, ⟨182741036432832277746956, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨40218761565381204, 0⟩, ⟨40218795415452276, 0⟩)
  | .rough => (⟨24301459419636360000000, 0⟩, ⟨24301478283633420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk002_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk002 compactSamplesD6Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk002 compactSamplesD6Chunk002_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk002_ledger : (compactLinkedCheck geometryD6Chunk002 priceD6Chunk002_scores priceD6Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk002) 146932807680000000000000 336436783200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk002_checked : compactChargeCheck geometryD6Chunk002 priceD6Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk002_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk002) 146932807680000000000000 336436783200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk002_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54529411408418520000000⟩, ⟨0, 54529380359704860000000⟩)
  | .score2 => (⟨0, 136538375213482132814496⟩, ⟨0, 136538297184572867500680⟩)
  | .score3 => (⟨212751776174181570000000, 0⟩, ⟨212751899236164060000000, 0⟩)
  | .score4 => (⟨139717965404254095119526, 0⟩, ⟨139718044104476384041236, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨136538297184572867500680, 0⟩, ⟨136538375213482132814496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨26278733898257472, 0⟩, ⟨26278751168039088, 0⟩)
  | .rough => (⟨18176460119901620000000, 0⟩, ⟨18176470469472840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk003_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk003 compactSamplesD6Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk003 compactSamplesD6Chunk003_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk003_ledger : (compactLinkedCheck geometryD6Chunk003 priceD6Chunk003_scores priceD6Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk003) 146932807680000000000000 252158508000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk003_checked : compactChargeCheck geometryD6Chunk003 priceD6Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk003_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk003) 146932807680000000000000 252158508000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk003_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 27853387558568910000000⟩, ⟨0, 27853383249623340000000⟩)
  | .score2 => (⟨0, 43109050479306346777052⟩, ⟨0, 43109043742177582477996⟩)
  | .score3 => (⟨40305666891775110000000, 0⟩, ⟨40305673586895150000000, 0⟩)
  | .score4 => (⟨57737513192971754411470, 0⟩, ⟨57737521920668473347752, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43109043742177582477996, 0⟩, ⟨43109050479306346777052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6189640722138520000000, 0⟩, ⟨6189641679681980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk004_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk004 compactSamplesD6Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk004 compactSamplesD6Chunk004_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk004_ledger : (compactLinkedCheck geometryD6Chunk004 priceD6Chunk004_scores priceD6Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk004) 146932807680000000000000 84171376800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk004_checked : compactChargeCheck geometryD6Chunk004 priceD6Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk004_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk004) 146932807680000000000000 84171376800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk004_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 98517547200081330000000⟩, ⟨0, 98517453293826990000000⟩)
  | .score2 => (⟨0, 164548848011309084083328⟩, ⟨0, 164548690497635619066412⟩)
  | .score3 => (⟨224046840061169430000000, 0⟩, ⟨224047058122423440000000, 0⟩)
  | .score4 => (⟨168001817133479249864704, 0⟩, ⟨168001975271316315737954, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨164548690497635619066412, 0⟩, ⟨164548848011309084083328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨32414320168218540, 0⟩, ⟨32414356466712936, 0⟩)
  | .rough => (⟨21892767398628220000000, 0⟩, ⟨21892788266684740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk005_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk005 compactSamplesD6Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk005 compactSamplesD6Chunk005_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk005_ledger : (compactLinkedCheck geometryD6Chunk005 priceD6Chunk005_scores priceD6Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk005) 146932807680000000000000 305368509600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk005_checked : compactChargeCheck geometryD6Chunk005 priceD6Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk005_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk005) 146932807680000000000000 305368509600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk005_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 18299586404764980000000⟩, ⟨0, 18299577784915170000000⟩)
  | .score2 => (⟨0, 30511260644410173841056⟩, ⟨0, 30511246259326812316352⟩)
  | .score3 => (⟨41254760230682160000000, 0⟩, ⟨41254779751369200000000, 0⟩)
  | .score4 => (⟨31367093528437773911666, 0⟩, ⟨31367108264507825217156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨30511246259326812316352, 0⟩, ⟨30511260644410173841056, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6262154181663588, 0⟩, ⟨6262157165121540, 0⟩)
  | .rough => (⟨4066572841092260000000, 0⟩, ⟨4066574756614440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk006_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk006 compactSamplesD6Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk006 compactSamplesD6Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk007 compactSamplesD6Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk007 compactSamplesD6Chunk007_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk006_ledger : (compactLinkedCheck geometryD6Chunk006 priceD6Chunk006_scores priceD6Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk006) 146932807680000000000000 56840313600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk006_checked : compactChargeCheck geometryD6Chunk006 priceD6Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk006_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk006) 146932807680000000000000 56840313600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk006_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 27889600548289350000000⟩, ⟨0, 27889584056499120000000⟩)
  | .score2 => (⟨0, 34305159694965307829296⟩, ⟨0, 34305139291894979188244⟩)
  | .score3 => (⟨39201459095969700000000, 0⟩, ⟨39201482727084420000000, 0⟩)
  | .score4 => (⟨35157031695343990473944, 0⟩, ⟨35157052420108198799194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨34305139291894979188244, 0⟩, ⟨34305159694965307829296, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6786857519358912, 0⟩, ⟨6786861802953624, 0⟩)
  | .rough => (⟨4568575029491060000000, 0⟩, ⟨4568577740542500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk007_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk008 compactSamplesD6Chunk008_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk008 compactSamplesD6Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk009 compactSamplesD6Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk009 compactSamplesD6Chunk009_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk007_ledger : (compactLinkedCheck geometryD6Chunk007 priceD6Chunk007_scores priceD6Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk007) 146932807680000000000000 64100937600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk007_checked : compactChargeCheck geometryD6Chunk007 priceD6Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk007_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk007) 146932807680000000000000 64100937600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk007_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 68095540550953470000000⟩, ⟨0, 68095489675209060000000⟩)
  | .score2 => (⟨0, 62476838280532466007052⟩, ⟨0, 62476791242064426647100⟩)
  | .score3 => (⟨55939345286983440000000, 0⟩, ⟨55939387796454630000000, 0⟩)
  | .score4 => (⟨62476776357884231184000, 0⟩, ⟨62476823396341064318080, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨62476791242064426647100, 0⟩, ⟨62476838280532466007052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨14884180195463100, 0⟩, ⟨14884191401688972, 0⟩)
  | .rough => (⟨8268988997479500000000, 0⟩, ⟨8268995223160540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk008_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk010 compactSamplesD6Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk010 compactSamplesD6Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk011 compactSamplesD6Chunk011_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk008_ledger : (compactLinkedCheck geometryD6Chunk008 priceD6Chunk008_scores priceD6Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk008) 146932807680000000000000 117310939200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk008_checked : compactChargeCheck geometryD6Chunk008 priceD6Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk008_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk008) 146932807680000000000000 117310939200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk008_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7378319912686470000000⟩, ⟨0, 7378317775005480000000⟩)
  | .score2 => (⟨0, 5634431173881262923400⟩, ⟨0, 5634429596123567297904⟩)
  | .score3 => (⟨3807684757575720000000, 0⟩, ⟨3807685752208530000000, 0⟩)
  | .score4 => (⟨5634428253803263388160, 0⟩, ⟨5634429831560583136000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5634429596123567297904, 0⟩, ⟨5634431173881262923400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨1342320303909744, 0⟩, ⟨1342320679787400, 0⟩)
  | .rough => (⟨745733502172080000000, 0⟩, ⟨745733710993000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk009_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk011 compactSamplesD6Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk012 compactSamplesD6Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk012 compactSamplesD6Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk013 compactSamplesD6Chunk013_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk013 compactSamplesD6Chunk013_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk009_ledger : (compactLinkedCheck geometryD6Chunk009 priceD6Chunk009_scores priceD6Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk009) 146932807680000000000000 10890936000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk009_checked : compactChargeCheck geometryD6Chunk009 priceD6Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk009_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk009) 146932807680000000000000 10890936000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk009_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4203238236541770000000⟩, ⟨0, 4203234558400020000000⟩)
  | .score2 => (⟨0, 383769510971758560260980⟩, ⟨0, 383769454803421452745952⟩)
  | .score3 => (⟨368136022182611460000000, 0⟩, ⟨368136074597450790000000, 0⟩)
  | .score4 => (⟨710804137559379762767756, 0⟩, ⟨710804240251212564744162, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨383769454803421452745952, 0⟩, ⟨383769510971758560260980, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨531010077493464, 0⟩, ⟨531010527976584, 0⟩)
  | .rough => (⟨61614034392257360000000, 0⟩, ⟨61614043365684940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk010_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk014 compactSamplesD6Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk014 compactSamplesD6Chunk014_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk015 compactSamplesD6Chunk015_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk010_ledger : (compactLinkedCheck geometryD6Chunk010 priceD6Chunk010_scores priceD6Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk010) 146932807680000000000000 788230638000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk010_checked : compactChargeCheck geometryD6Chunk010 priceD6Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk010_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk010) 146932807680000000000000 788230638000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk010_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 590769523176547756385752⟩, ⟨0, 590769094531185252606620⟩)
  | .score3 => (⟨533896802597999070000000, 0⟩, ⟨533897086410323730000000, 0⟩)
  | .score4 => (⟨1110391985986820435743042, 0⟩, ⟨1110392830014433008618380, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨590769094531185252606620, 0⟩, ⟨590769523176547756385752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94945057803187700000000, 0⟩, ⟨94945126692638920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk011_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk015 compactSamplesD6Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk016 compactSamplesD6Chunk016_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk016 compactSamplesD6Chunk016_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk011_ledger : (compactLinkedCheck geometryD6Chunk011 priceD6Chunk011_scores priceD6Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk011) 146932807680000000000000 1211529483360) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk011_checked : compactChargeCheck geometryD6Chunk011 priceD6Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk011_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk011) 146932807680000000000000 1211529483360 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk011_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 220328031435305072049048⟩, ⟨0, 220327820592639686202728⟩)
  | .score3 => (⟨212459025248291280000000, 0⟩, ⟨212459228560914480000000, 0⟩)
  | .score4 => (⟨409180208398039203783196, 0⟩, ⟨409180599962960645486436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨220327820592639686202728, 0⟩, ⟨220328031435305072049048, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35409837541381880000000, 0⟩, ⟨35409871426819080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk012_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk017 compactSamplesD6Chunk017_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk012_ledger : (compactLinkedCheck geometryD6Chunk012 priceD6Chunk012_scores priceD6Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk012) 146932807680000000000000 451883549700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk012_checked : compactChargeCheck geometryD6Chunk012 priceD6Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk012_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk012) 146932807680000000000000 451883549700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk012_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 253569020043881659961152⟩, ⟨0, 253568653679649834152844⟩)
  | .score3 => (⟨145419520166818170000000, 0⟩, ⟨145419732678589020000000, 0⟩)
  | .score4 => (⟨507614358088479347818266, 0⟩, ⟨507615090615489483686864, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨253568653679649834152844, 0⟩, ⟨253569020043881659961152, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40752115680316740000000, 0⟩, ⟨40752174560297920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk013_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk017 compactSamplesD6Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk018 compactSamplesD6Chunk018_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk013_ledger : (compactLinkedCheck geometryD6Chunk013 priceD6Chunk013_scores priceD6Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk013) 146932807680000000000000 514506732420) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk013_checked : compactChargeCheck geometryD6Chunk013 priceD6Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk013_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk013) 146932807680000000000000 514506732420 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk013_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 215508400593086145417768⟩, ⟨0, 215508353086149002269292⟩)
  | .score3 => (⟨311717520554533380000000, 0⟩, ⟨311717589269942520000000, 0⟩)
  | .score4 => (⟨361746121804372321408210, 0⟩, ⟨361746201548150343173340, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨215508353086149002269292, 0⟩, ⟨215508400593086145417768, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34635280061614820000000, 0⟩, ⟨34635287696660280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk014_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk018 compactSamplesD6Chunk018_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk014_ledger : (compactLinkedCheck geometryD6Chunk014 priceD6Chunk014_scores priceD6Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk014) 146932807680000000000000 451883549700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk014_checked : compactChargeCheck geometryD6Chunk014 priceD6Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk014_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk014) 146932807680000000000000 451883549700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk014_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_misc : geometryD6Chunk015Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_vertices01 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_vertices02 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_vertices03 : sliceAll geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_vertices_all : sliceLedger geometryD6Chunk015Packet.geometry.vertices (geometryD6Chunk015Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_vertices01, geometryD6Chunk015_vertices02, geometryD6Chunk015_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes01 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes02 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes03 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes04 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes05 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes06 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes07 : sliceAll geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_planes_all : sliceLedger geometryD6Chunk015Packet.geometry.planes (fun G => G.check geometryD6Chunk015Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_planes01, geometryD6Chunk015_planes02, geometryD6Chunk015_planes03, geometryD6Chunk015_planes04, geometryD6Chunk015_planes05, geometryD6Chunk015_planes06, geometryD6Chunk015_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs01 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs02 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs03 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs04 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs05 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs06 : sliceAll (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 25 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_pairs_all : sliceLedger (List.range geometryD6Chunk015Packet.geometry.faces.length) geometryD6Chunk015Packet.pairTests 0 [5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_pairs01, geometryD6Chunk015_pairs02, geometryD6Chunk015_pairs03, geometryD6Chunk015_pairs04, geometryD6Chunk015_pairs05, geometryD6Chunk015_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows01 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows02 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows03 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows04 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows05 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows06 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows07 : sliceAll (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_rows_all : sliceLedger (List.finRange geometryD6Chunk015Packet.masses.length) (geometryD6Chunk015Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk015_rows01, geometryD6Chunk015_rows02, geometryD6Chunk015_rows03, geometryD6Chunk015_rows04, geometryD6Chunk015_rows05, geometryD6Chunk015_rows06, geometryD6Chunk015_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 207888411432333485670680⟩, ⟨0, 207888382508427888770256⟩)
  | .score3 => (⟨284014855862152380000000, 0⟩, ⟨284014885270843650000000, 0⟩)
  | .score4 => (⟨355133576918999036397864, 0⟩, ⟨355133630072680853375020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207888382508427888770256, 0⟩, ⟨207888411432333485670680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨33410641613771760000000, 0⟩, ⟨33410646262257800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk016_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk019 compactSamplesD6Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk020 compactSamplesD6Chunk020_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk016_ledger : (compactLinkedCheck geometryD6Chunk016 priceD6Chunk016_scores priceD6Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk016) 146932807680000000000000 435331001670) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk016_checked : compactChargeCheck geometryD6Chunk016 priceD6Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk016_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk016) 146932807680000000000000 435331001670 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk016_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 115714261037966581205424⟩, ⟨0, 115714217572124277818852⟩)
  | .score3 => (⟨195267793062062910000000, 0⟩, ⟨195267866410690920000000, 0⟩)
  | .score4 => (⟨183902926692167492718958, 0⟩, ⟨183902995771799870224296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨115714217572124277818852, 0⟩, ⟨115714261037966581205424, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18596932672577420000000, 0⟩, ⟨18596939658161040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk017_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk020 compactSamplesD6Chunk020_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk017_ledger : (compactLinkedCheck geometryD6Chunk017 priceD6Chunk017_scores priceD6Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk017) 146932807680000000000000 246023558700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk017_checked : compactChargeCheck geometryD6Chunk017 priceD6Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk017_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk017) 146932807680000000000000 246023558700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk017_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 77928466595973273226468⟩, ⟨0, 77928456054442563777056⟩)
  | .score3 => (⟨112717974751647840000000, 0⟩, ⟨112717989999223020000000, 0⟩)
  | .score4 => (⟨130808464508232015759280, 0⟩, ⟨130808482202942208735590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨77928456054442563777056, 0⟩, ⟨77928466595973273226468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12524219416849760000000, 0⟩, ⟨12524221111024780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk018_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk021 compactSamplesD6Chunk021_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk018_ledger : (compactLinkedCheck geometryD6Chunk018 priceD6Chunk018_scores priceD6Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk018) 146932807680000000000000 163152657750) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk018_checked : compactChargeCheck geometryD6Chunk018 priceD6Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk018_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk018) 146932807680000000000000 163152657750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk018_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 195220838737996473448244⟩, ⟨0, 195220750489938005428216⟩)
  | .score3 => (⟨398174197486404930000000, 0⟩, ⟨398174375299713240000000, 0⟩)
  | .score4 => (⟨284802579460020653409404, 0⟩, ⟨284802709009648492836238, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨195220750489938005428216, 0⟩, ⟨195220838737996473448244, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31374771651448360000000, 0⟩, ⟨31374785834175740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk019_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk021 compactSamplesD6Chunk021_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk022 compactSamplesD6Chunk022_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk019_ledger : (compactLinkedCheck geometryD6Chunk019 priceD6Chunk019_scores priceD6Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk019) 146932807680000000000000 419979437850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk019_checked : compactChargeCheck geometryD6Chunk019 priceD6Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk019_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk019) 146932807680000000000000 419979437850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk019_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 299805353348960077295776⟩, ⟨0, 299805094140327148728476⟩)
  | .score3 => (⟨404192303255031000000000, 0⟩, ⟨404192612106936780000000, 0⟩)
  | .score4 => (⟨727335190269485891696866, 0⟩, ⟨727335861333256353794648, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨299805094140327148728476, 0⟩, ⟨299805353348960077295776, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62829064033116860000000, 0⟩, ⟨62829120221605480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk020_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk022 compactSamplesD6Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk023 compactSamplesD6Chunk023_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk020_ledger : (compactLinkedCheck geometryD6Chunk020 priceD6Chunk020_scores priceD6Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk020) 146932807680000000000000 793684850640) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk020_checked : compactChargeCheck geometryD6Chunk020 priceD6Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk020_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk020) 146932807680000000000000 793684850640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk020_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 254637830472712309609000⟩, ⟨0, 254637558182429234828792⟩)
  | .score3 => (⟨216158135637607620000000, 0⟩, ⟨216158330806525740000000, 0⟩)
  | .score4 => (⟨722049823638982528065448, 0⟩, ⟨722050609068680741182904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨254637558182429234828792, 0⟩, ⟨254637830472712309609000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57293471789631140000000, 0⟩, ⟨57293533054967500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk021_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk023 compactSamplesD6Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk024 compactSamplesD6Chunk024_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk021_ledger : (compactLinkedCheck geometryD6Chunk021 priceD6Chunk021_scores priceD6Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk021) 146932807680000000000000 710622032580) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk021_checked : compactChargeCheck geometryD6Chunk021 priceD6Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk021_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk021) 146932807680000000000000 710622032580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk021_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk022 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 142806982819734317526232⟩, ⟨0, 142806911543799356298592⟩)
  | .score3 => (⟨144592051437155880000000, 0⟩, ⟨144592123604066730000000, 0⟩)
  | .score4 => (⟨396289206203243812137344, 0⟩, ⟨396289403993976640329824, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨142806911543799356298592, 0⟩, ⟨142806982819734317526232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32131566986034640000000, 0⟩, ⟨32131583023125940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk022_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk024 compactSamplesD6Chunk024_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk022_ledger : (compactLinkedCheck geometryD6Chunk022 priceD6Chunk022_scores priceD6Chunk022 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk022) 146932807680000000000000 400422167640) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk022_checked : compactChargeCheck geometryD6Chunk022 priceD6Chunk022 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk022_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk022_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk022) 146932807680000000000000 400422167640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk022_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk023 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 152854874941900145656824⟩, ⟨0, 152854714805368907306416⟩)
  | .score3 => (⟨71736665449698420000000, 0⟩, ⟨71736723514759230000000, 0⟩)
  | .score4 => (⟨454923268499512293381440, 0⟩, ⟨454923751424062824519120, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨152854714805368907306416, 0⟩, ⟨152854874941900145656824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34392323556367720000000, 0⟩, ⟨34392359587100580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk023_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk025 compactSamplesD6Chunk025_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk025 compactSamplesD6Chunk025_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk023_ledger : (compactLinkedCheck geometryD6Chunk023 priceD6Chunk023_scores priceD6Chunk023 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk023) 146932807680000000000000 423663448770) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk023_checked : compactChargeCheck geometryD6Chunk023 priceD6Chunk023 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk023_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk023_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk023) 146932807680000000000000 423663448770 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk023_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk024 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 306833130938410197371064⟩, ⟨0, 306832995085439738305896⟩)
  | .score3 => (⟨261386966182509840000000, 0⟩, ⟨261387086115834120000000, 0⟩)
  | .score4 => (⟨1373994113613086417977416, 0⟩, ⟨1373994728837365491043272, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨306832995085439738305896, 0⟩, ⟨306833130938410197371064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨103682653371253740000000, 0⟩, ⟨103682699856997620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk024_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk026 compactSamplesD6Chunk026_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk026 compactSamplesD6Chunk026_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk027 compactSamplesD6Chunk027_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk024_ledger : (compactLinkedCheck geometryD6Chunk024 priceD6Chunk024_scores priceD6Chunk024 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk024) 146932807680000000000000 1258871576670) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk024_checked : compactChargeCheck geometryD6Chunk024 priceD6Chunk024 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk024_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk024_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk024) 146932807680000000000000 1258871576670 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk024_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 269649200178745943165800⟩, ⟨0, 269649134250481601690100⟩)
  | .score3 => (⟨265541458665165510000000, 0⟩, ⟨265541523041612100000000, 0⟩)
  | .score4 => (⟨1339780562409389573700174, 0⟩, ⟨1339780890183801801501884, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨269649134250481601690100, 0⟩, ⟨269649200178745943165800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101118488542985940000000, 0⟩, ⟨101118513266100520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk025_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk027 compactSamplesD6Chunk027_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk028 compactSamplesD6Chunk028_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk025_ledger : (compactLinkedCheck geometryD6Chunk025 priceD6Chunk025_scores priceD6Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk025) 146932807680000000000000 1225488608820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk025_checked : compactChargeCheck geometryD6Chunk025 priceD6Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk025_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk025) 146932807680000000000000 1225488608820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk025_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk026 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 80336899209126810000000⟩, ⟨0, 80336835107720460000000⟩)
  | .score2 => (⟨0, 424909052820396392404724⟩, ⟨0, 424908767377463352163684⟩)
  | .score3 => (⟨321347340430881840000000, 0⟩, ⟨321347596836507240000000, 0⟩)
  | .score4 => (⟨1077988822273370240942270, 0⟩, ⟨1077989396568208511478550, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨424908767377463352163684, 0⟩, ⟨424909052820396392404724, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87930321734616820000000, 0⟩, ⟨87930371796719420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk026_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk028 compactSamplesD6Chunk028_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk029 compactSamplesD6Chunk029_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk026_ledger : (compactLinkedCheck geometryD6Chunk026 priceD6Chunk026_scores priceD6Chunk026 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk026) 146932807680000000000000 1105028531820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk026_checked : compactChargeCheck geometryD6Chunk026 priceD6Chunk026 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk026_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk026_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk026) 146932807680000000000000 1105028531820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk026_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk027 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21801087702302730000000⟩, ⟨0, 21801083359159890000000⟩)
  | .score2 => (⟨0, 90434118002449809361492⟩, ⟨0, 90434099986454577501156⟩)
  | .score3 => (⟨65403250077479670000000, 0⟩, ⟨65403263106908190000000, 0⟩)
  | .score4 => (⟨167949030581854518307542, 0⟩, ⟨167949064040128937044094, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90434099986454577501156, 0⟩, ⟨90434118002449809361492, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14534055572773260000000, 0⟩, ⟨14534058468201820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk027_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk029 compactSamplesD6Chunk029_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk027_ledger : (compactLinkedCheck geometryD6Chunk027 priceD6Chunk027_scores priceD6Chunk027 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk027) 146932807680000000000000 185412628800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk027_checked : compactChargeCheck geometryD6Chunk027 priceD6Chunk027 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk027_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk027_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk027) 146932807680000000000000 185412628800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk027_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk028 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19936682985548580000000⟩, ⟨0, 19936676504579520000000⟩)
  | .score2 => (⟨0, 82700293045566584517832⟩, ⟨0, 82700266161553789121408⟩)
  | .score3 => (⟨39873353009159040000000, 0⟩, ⟨39873365971097160000000, 0⟩)
  | .score4 => (⟨160970152234901005401664, 0⟩, ⟨160970204562708801161756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨82700266161553789121408, 0⟩, ⟨82700293045566584517832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13291117669719680000000, 0⟩, ⟨13291121990365720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk028_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk030 compactSamplesD6Chunk030_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk028_ledger : (compactLinkedCheck geometryD6Chunk028 priceD6Chunk028_scores priceD6Chunk028 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk028) 146932807680000000000000 169022246400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk028_checked : compactChargeCheck geometryD6Chunk028 priceD6Chunk028 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk028_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk028_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk028) 146932807680000000000000 169022246400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk028_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk029 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 52468806155877150000000⟩, ⟨0, 52468781471059770000000⟩)
  | .score2 => (⟨0, 217648324347003742532860⟩, ⟨0, 217648221950750936483508⟩)
  | .score3 => (⟨252464556712136190000000, 0⟩, ⟨252464679229302660000000, 0⟩)
  | .score4 => (⟨368997063170772571455054, 0⟩, ⟨368997235386073306399586, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨217648221950750936483508, 0⟩, ⟨217648324347003742532860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34979187647373180000000, 0⟩, ⟨34979204103918100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk029_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk030 compactSamplesD6Chunk030_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk031 compactSamplesD6Chunk031_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk029_ledger : (compactLinkedCheck geometryD6Chunk029 priceD6Chunk029_scores priceD6Chunk029 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk029) 146932807680000000000000 455463388800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk029_checked : compactChargeCheck geometryD6Chunk029 priceD6Chunk029 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk029_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk029_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk029) 146932807680000000000000 455463388800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk029_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk030 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 67187404138523340000000⟩, ⟨0, 67187361417962730000000⟩)
  | .score2 => (⟨0, 278703233394163453152536⟩, ⟨0, 278703056182995272425492⟩)
  | .score3 => (⟨403124168507776380000000, 0⟩, ⟨403124424831140040000000, 0⟩)
  | .score4 => (⟨442938722531289486306518, 0⟩, ⟨442939004170427310149044, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨278703056182995272425492, 0⟩, ⟨278703233394163453152536, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44791574278641820000000, 0⟩, ⟨44791602759015560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk030_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk031 compactSamplesD6Chunk031_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk032 compactSamplesD6Chunk032_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk030_ledger : (compactLinkedCheck geometryD6Chunk030 priceD6Chunk030_scores priceD6Chunk030 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk030) 146932807680000000000000 591704870400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk030_checked : compactChargeCheck geometryD6Chunk030 priceD6Chunk030 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk030_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk030_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk030) 146932807680000000000000 591704870400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk030_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21738598664324790000000⟩, ⟨0, 21738594095340450000000⟩)
  | .score2 => (⟨0, 90174904282862795619116⟩, ⟨0, 90174885330043808002180⟩)
  | .score3 => (⟨150175219554479130000000, 0⟩, ⟨150175249112071470000000, 0⟩)
  | .score4 => (⟨136001171204453917355798, 0⟩, ⟨136001200531936130391922, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90174885330043808002180, 0⟩, ⟨90174904282862795619116, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14492396063560300000000, 0⟩, ⟨14492399109549860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk031_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk032 compactSamplesD6Chunk032_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk033 compactSamplesD6Chunk033_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk031_ledger : (compactLinkedCheck geometryD6Chunk031 priceD6Chunk031_scores priceD6Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk031) 146932807680000000000000 194125377600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk031_checked : compactChargeCheck geometryD6Chunk031 priceD6Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk031_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk031) 146932807680000000000000 194125377600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk031_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk032 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36822482490408780000000⟩, ⟨0, 36822476986093920000000⟩)
  | .score2 => (⟨0, 139524527146507066719176⟩, ⟨0, 139524506192289078570440⟩)
  | .score3 => (⟨238805647830555660000000, 0⟩, ⟨238805683940196840000000, 0⟩)
  | .score4 => (⟨237789249492505320131764, 0⟩, ⟨237789284872876860211660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨139524506192289078570440, 0⟩, ⟨139524527146507066719176, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24548317990729280000000, 0⟩, ⟨24548321660272520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk032_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk033 compactSamplesD6Chunk033_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk034 compactSamplesD6Chunk034_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk032_ledger : (compactLinkedCheck geometryD6Chunk032 priceD6Chunk032_scores priceD6Chunk032 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk032) 146932807680000000000000 324177336000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk032_checked : compactChargeCheck geometryD6Chunk032 priceD6Chunk032 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk032_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk032_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk032) 146932807680000000000000 324177336000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk032_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19555672166943750000000⟩, ⟨0, 19555667793022470000000⟩)
  | .score2 => (⟨0, 57942710907689031795000⟩, ⟨0, 57942697947927071353144⟩)
  | .score3 => (⟨41193678379913340000000, 0⟩, ⟨41193687160985580000000, 0⟩)
  | .score4 => (⟨160019759492798311622048, 0⟩, ⟨160019795443832882211168, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨57942697947927071353144, 0⟩, ⟨57942710907689031795000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13037111862014980000000, 0⟩, ⟨13037114777962500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk033_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk034 compactSamplesD6Chunk034_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk035 compactSamplesD6Chunk035_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk033_ledger : (compactLinkedCheck geometryD6Chunk033 priceD6Chunk033_scores priceD6Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk033) 146932807680000000000000 163438128000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk033_checked : compactChargeCheck geometryD6Chunk033 priceD6Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk033_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk033) 146932807680000000000000 163438128000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk033_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 79401223125882060000000⟩, ⟨0, 79401132979624950000000⟩)
  | .score2 => (⟨0, 238428709093735966543096⟩, ⟨0, 238428533677973298554404⟩)
  | .score3 => (⟨322947478354982880000000, 0⟩, ⟨322947684223042890000000, 0⟩)
  | .score4 => (⟨2184479393311651673653598, 0⟩, ⟨2184480384679541177061248, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨238428533677973298554404, 0⟩, ⟨238428709093735966543096, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨162364230250238620000000, 0⟩, ⟨162364307398107220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk034_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk035 compactSamplesD6Chunk035_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk036 compactSamplesD6Chunk036_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk034_ledger : (compactLinkedCheck geometryD6Chunk034 priceD6Chunk034_scores priceD6Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk034) 146932807680000000000000 1949847975750) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk034_checked : compactChargeCheck geometryD6Chunk034 priceD6Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk034_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk034) 146932807680000000000000 1949847975750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk034_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk035 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 22522689447793020000000⟩, ⟨0, 22522673821857900000000⟩)
  | .score2 => (⟨0, 99119355834212726121276⟩, ⟨0, 99119302379407455497244⟩)
  | .score3 => (⟨44528902196438550000000, 0⟩, ⟨44528932772465580000000, 0⟩)
  | .score4 => (⟨930196269738312172486470, 0⟩, ⟨930196666379411502628314, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨99119302379407455497244, 0⟩, ⟨99119355834212726121276, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨66463993251637920000000, 0⟩, ⟨66464022136478100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk035_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk036 compactSamplesD6Chunk036_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk037 compactSamplesD6Chunk037_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk037 compactSamplesD6Chunk037_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk035_ledger : (compactLinkedCheck geometryD6Chunk035 priceD6Chunk035_scores priceD6Chunk035 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk035) 146932807680000000000000 795690787650) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk035_checked : compactChargeCheck geometryD6Chunk035 priceD6Chunk035 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk035_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk035_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk035) 146932807680000000000000 795690787650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk035_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk036 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54647418665148000000000⟩, ⟨0, 54647366152683480000000⟩)
  | .score2 => (⟨0, 113342764718369462549600⟩, ⟨0, 113342655803656631511896⟩)
  | .score3 => (⟨136618415381708700000000, 0⟩, ⟨136618546662870000000000, 0⟩)
  | .score4 => (⟨180133837990680919950484, 0⟩, ⟨180134011087253404488400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨113342655803656631511896, 0⟩, ⟨113342764718369462549600, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18215788717561160000000, 0⟩, ⟨18215806221716000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk036_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk038 compactSamplesD6Chunk038_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk038 compactSamplesD6Chunk038_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk036_ledger : (compactLinkedCheck geometryD6Chunk036 priceD6Chunk036_scores priceD6Chunk036 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk036) 146932807680000000000000 240800817600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk036_checked : compactChargeCheck geometryD6Chunk036 priceD6Chunk036 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk036_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk036_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk036) 146932807680000000000000 240800817600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk036_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk037 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 11408278060956300000000⟩, ⟨0, 11408276723011260000000⟩)
  | .score2 => (⟨0, 23043080469341299644128⟩, ⟨0, 23043078003142418096600⟩)
  | .score3 => (⟨32659184203328250000000, 0⟩, ⟨32659187435519670000000, 0⟩)
  | .score4 => (⟨36149585933591914490800, 0⟩, ⟨36149590424183187923284, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23043078003142418096600, 0⟩, ⟨23043080469341299644128, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3802758907670420000000, 0⟩, ⟨3802759353652100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk037_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk039 compactSamplesD6Chunk039_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk039 compactSamplesD6Chunk039_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk037_ledger : (compactLinkedCheck geometryD6Chunk037 priceD6Chunk037_scores priceD6Chunk037 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk037) 146932807680000000000000 51031814400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk037_checked : compactChargeCheck geometryD6Chunk037 priceD6Chunk037 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk037_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk037_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk037) 146932807680000000000000 51031814400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk037_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 94857308590562640000000⟩, ⟨0, 94857209077627530000000⟩)
  | .score2 => (⟨0, 50488559252514760429580⟩, ⟨0, 50488398207281943022568⟩)
  | .score3 => (⟨126476278770170040000000, 0⟩, ⟨126476411454083520000000, 0⟩)
  | .score4 => (⟨1539538830101347475983812, 0⟩, ⟨1539539435660919204339506, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨131160551195849114731804, 0⟩, ⟨131160688793945738710752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨111835350823893960000000, 0⟩, ⟨111835399315856980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk038_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk040 compactSamplesD6Chunk040_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk040 compactSamplesD6Chunk040_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk038_ledger : (compactLinkedCheck geometryD6Chunk038 priceD6Chunk038_scores priceD6Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk038) 146932807680000000000000 1341341199000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk038_checked : compactChargeCheck geometryD6Chunk038 priceD6Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk038_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk038) 146932807680000000000000 1341341199000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk038_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk039 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 971025153049260000000⟩, ⟨0, 971024686390710000000⟩)
  | .score2 => (⟨574810654753523939593032, 0⟩, ⟨574811092190722593721404, 0⟩)
  | .score3 => (⟨1294699581854280000000, 0⟩, ⟨1294700204065680000000, 0⟩)
  | .score4 => (⟨4303281056446660623347310, 0⟩, ⟨4303284480226675061692468, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1342651068170847869028, 0⟩, ⟨1342651713426946308168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨296262058397998740000000, 0⟩, ⟨296262294888875820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk039_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk041 compactSamplesD6Chunk041_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk041 compactSamplesD6Chunk041_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk042 compactSamplesD6Chunk042_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk039_ledger : (compactLinkedCheck geometryD6Chunk039 priceD6Chunk039_scores priceD6Chunk039 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk039) 146932807680000000000000 3315456442800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk039_checked : compactChargeCheck geometryD6Chunk039 priceD6Chunk039 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk039_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk039_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk039) 146932807680000000000000 3315456442800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk039_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk040 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 29960993763869520000000⟩, ⟨0, 29960990707536690000000⟩)
  | .score2 => (⟨0, 122475301432165977558232⟩, ⟨0, 122475289176148681203264⟩)
  | .score3 => (⟨184840708012468140000000, 0⟩, ⟨184840726409651520000000, 0⟩)
  | .score4 => (⟨131352598471535708684828, 0⟩, ⟨131352611633130969772144, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨122475289176148681203264, 0⟩, ⟨122475301432165977558232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨422896980604000, 0⟩, ⟨422896985536200, 0⟩)
  | .rough => (⟨20396890785628460000000, 0⟩, ⟨20396892828115880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk040_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk042 compactSamplesD6Chunk042_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk043 compactSamplesD6Chunk043_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk040_ledger : (compactLinkedCheck geometryD6Chunk040 priceD6Chunk040_scores priceD6Chunk040 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk040) 146932807680000000000000 278835698100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk040_checked : compactChargeCheck geometryD6Chunk040 priceD6Chunk040 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk040_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk040_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk040) 146932807680000000000000 278835698100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk040_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk041 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8463021686424330000000⟩, ⟨0, 8463021085155270000000⟩)
  | .score2 => (⟨0, 35105858583677470978132⟩, ⟨0, 35105856089524983461708⟩)
  | .score3 => (⟨59241147596086890000000, 0⟩, ⟨59241151804970310000000, 0⟩)
  | .score4 => (⟨35105850447510926691528, 0⟩, ⟨35105852941663013361912, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨35105856089524983461708, 0⟩, ⟨35105858583677470978132, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5642014056770180, 0⟩, ⟨5642014457616220, 0⟩)
  | .rough => (⟨5642014056770180000000, 0⟩, ⟨5642014457616220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk041_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk043 compactSamplesD6Chunk043_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk041_ledger : (compactLinkedCheck geometryD6Chunk041 priceD6Chunk041_scores priceD6Chunk041 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk041) 146932807680000000000000 78243543600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk041_checked : compactChargeCheck geometryD6Chunk041 priceD6Chunk041 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk041_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk041_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk041) 146932807680000000000000 78243543600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk041_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk042 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 263478888608539440000000⟩, ⟨0, 263478804976805100000000⟩)
  | .score2 => (⟨0, 507440683934956764397776⟩, ⟨0, 507440522866475352939540⟩)
  | .score3 => (⟨526957609953610200000000, 0⟩, ⟨526957777217078880000000, 0⟩)
  | .score4 => (⟨585508221300629131728800, 0⟩, ⟨585508407148853325742720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨507440522866475352939540, 0⟩, ⟨507440683934956764397776, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87826268325601700000000, 0⟩, ⟨87826296202846480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk042_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk044 compactSamplesD6Chunk044_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk042_ledger : (compactLinkedCheck geometryD6Chunk042 priceD6Chunk042_scores priceD6Chunk042 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk042) 146932807680000000000000 1192804166700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk042_checked : compactChargeCheck geometryD6Chunk042 priceD6Chunk042 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk042_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk042_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk042) 146932807680000000000000 1192804166700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk042_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk043 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 128493010643840940000000⟩, ⟨0, 128492979247488780000000⟩)
  | .score2 => (⟨0, 256985952758076203284832⟩, ⟨0, 256985889965388628005984⟩)
  | .score3 => (⟨321232448118721950000000, 0⟩, ⟨321232526609602350000000, 0⟩)
  | .score4 => (⟨276021842156349746287668, 0⟩, ⟨276021909600337822095764, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨256985889965388628005984, 0⟩, ⟨256985952758076203284832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42830993082496260000000, 0⟩, ⟨42831003547946980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk043_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk044 compactSamplesD6Chunk044_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk043_ledger : (compactLinkedCheck geometryD6Chunk043 priceD6Chunk043_scores priceD6Chunk043 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk043) 146932807680000000000000 588442551300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk043_checked : compactChargeCheck geometryD6Chunk043 priceD6Chunk043 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk043_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk043_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk043) 146932807680000000000000 588442551300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk043_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk044 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 81570608569344420000000⟩, ⟨0, 81570589161902520000000⟩)
  | .score2 => (⟨0, 169183440331570459539684⟩, ⟨0, 169183400079108865045304⟩)
  | .score3 => (⟨244711767485707560000000, 0⟩, ⟨244711825708033260000000, 0⟩)
  | .score4 => (⟨169183372888912477744464, 0⟩, ⟨169183413141367603091544, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨169183400079108865045304, 0⟩, ⟨169183440331570459539684, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨27190196387300840, 0⟩, ⟨27190202856448140, 0⟩)
  | .rough => (⟨27190196387300840000000, 0⟩, ⟨27190202856448140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk044_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk045 compactSamplesD6Chunk045_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk044_ledger : (compactLinkedCheck geometryD6Chunk044 priceD6Chunk044_scores priceD6Chunk044 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk044) 146932807680000000000000 378808108200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk044_checked : compactChargeCheck geometryD6Chunk044 priceD6Chunk044 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk044_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk044_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk044) 146932807680000000000000 378808108200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk044_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 148795406392459120000000⟩, ⟨0, 148795290119443520000000⟩)
  | .score2 => (⟨0, 206660228791312958488120⟩, ⟨0, 206660067301058731327520⟩)
  | .score3 => (⟨148795290119443520000000, 0⟩, ⟨148795406392459120000000, 0⟩)
  | .score4 => (⟨271831775713274238438648, 0⟩, ⟨271831988130618044908338, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨206660067301058731327520, 0⟩, ⟨206660228791312958488120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨37198822529860880000000, 0⟩, ⟨37198851598114780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk045_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk045 compactSamplesD6Chunk045_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk045_ledger : (compactLinkedCheck geometryD6Chunk045 priceD6Chunk045_scores priceD6Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk045) 146932807680000000000000 502138828800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk045_checked : compactChargeCheck geometryD6Chunk045 priceD6Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk045_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk045) 146932807680000000000000 502138828800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk045_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk046 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 276058343730278720000000⟩, ⟨0, 276057974987855440000000⟩)
  | .score2 => (⟨0, 398750832054055901945616⟩, ⟨0, 398750299426256612568132⟩)
  | .score3 => (⟨345072468734819300000000, 0⟩, ⟨345072929662848400000000, 0⟩)
  | .score4 => (⟨460096440941109074763040, 0⟩, ⟨460097055511568713147520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨398750299426256612568132, 0⟩, ⟨398750832054055901945616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨69014493746963860000000, 0⟩, ⟨69014585932569680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk046_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk046 compactSamplesD6Chunk046_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk046_ledger : (compactLinkedCheck geometryD6Chunk046 priceD6Chunk046_scores priceD6Chunk046 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk046) 146932807680000000000000 942459688800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk046_checked : compactChargeCheck geometryD6Chunk046 priceD6Chunk046 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk046_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk046_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk046) 146932807680000000000000 942459688800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk046_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk047 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 65234502275892320000000⟩, ⟨0, 65234496188458240000000⟩)
  | .score2 => (⟨0, 97851727320037569643072⟩, ⟨0, 97851718188888884616704⟩)
  | .score3 => (⟨106006056306244640000000, 0⟩, ⟨106006066198325020000000, 0⟩)
  | .score4 => (⟨105099978509710239852608, 0⟩, ⟨105099988317238899826744, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨97851718188888884616704, 0⟩, ⟨97851727320037569643072, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16308624047114560000000, 0⟩, ⟨16308625568973080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk047_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk046 compactSamplesD6Chunk046_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk047_ledger : (compactLinkedCheck geometryD6Chunk047 priceD6Chunk047_scores priceD6Chunk047 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk047) 146932807680000000000000 225553507200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk047_checked : compactChargeCheck geometryD6Chunk047 priceD6Chunk047 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk047_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk047_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk047) 146932807680000000000000 225553507200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk047_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 125336692426440160000000⟩, ⟨0, 125336624885179200000000⟩)
  | .score2 => (⟨0, 194968137387914987054824⟩, ⟨0, 194968032323758663232880⟩)
  | .score3 => (⟨250673249770358400000000, 0⟩, ⟨250673384852880320000000, 0⟩)
  | .score4 => (⟨194968000989602441938080, 0⟩, ⟨194968106053741880444784, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨194968032323758663232880, 0⟩, ⟨194968137387914987054824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨31334156221294800, 0⟩, ⟨31334173106610040, 0⟩)
  | .rough => (⟨31334156221294800000000, 0⟩, ⟨31334173106610040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk048_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk047 compactSamplesD6Chunk047_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk048_ledger : (compactLinkedCheck geometryD6Chunk048 priceD6Chunk048_scores priceD6Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk048) 146932807680000000000000 440320860000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk048_checked : compactChargeCheck geometryD6Chunk048 priceD6Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk048_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk048) 146932807680000000000000 440320860000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk048_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk049 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1203021682448497920000000⟩, ⟨0, 1203021434953629090000000⟩)
  | .score2 => (⟨0, 1485211537780773869655040⟩, ⟨0, 1485211232231638645659080⟩)
  | .score3 => (⟨802014289969086060000000, 0⟩, ⟨802014454965665280000000, 0⟩)
  | .score4 => (⟨1841661724790278461782124, 0⟩, ⟨1841662103671164340403712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1485211232231638645659080, 0⟩, ⟨1485211537780773869655040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨267338096656362020000000, 0⟩, ⟨267338151655221760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk049_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk047 compactSamplesD6Chunk047_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk049_ledger : (compactLinkedCheck geometryD6Chunk049 priceD6Chunk049_scores priceD6Chunk049 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk049) 146932807680000000000000 3624763023000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk049_checked : compactChargeCheck geometryD6Chunk049 priceD6Chunk049 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk049_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk049_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk049) 146932807680000000000000 3624763023000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk049_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk050 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 800759215479600270000000⟩, ⟨0, 800759090653743780000000⟩)
  | .score2 => (⟨0, 1028135008250823561226572⟩, ⟨0, 1028134847980631833996008⟩)
  | .score3 => (⟨800759090653743780000000, 0⟩, ⟨800759215479600270000000, 0⟩)
  | .score4 => (⟨1186309289407566694077760, 0⟩, ⟨1186309474334687523199840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1028134847980631833996008, 0⟩, ⟨1028135008250823561226572, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨177946464589720840000000, 0⟩, ⟨177946492328800060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk050_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk048 compactSamplesD6Chunk048_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk050_ledger : (compactLinkedCheck geometryD6Chunk050 priceD6Chunk050_scores priceD6Chunk050 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk050) 146932807680000000000000 2436640147800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk050_checked : compactChargeCheck geometryD6Chunk050 priceD6Chunk050 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk050_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk050_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk050) 146932807680000000000000 2436640147800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk050_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk051 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 412535090451116340000000⟩, ⟨0, 412534886686499970000000⟩)
  | .score2 => (⟨0, 550046640589011848491968⟩, ⟨0, 550046368902929138133344⟩)
  | .score3 => (⟨550046515581999960000000, 0⟩, ⟨550046787268155120000000, 0⟩)
  | .score4 => (⟨590790459493498644970388, 0⟩, ⟨590790751304434444035336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨550046368902929138133344, 0⟩, ⟨550046640589011848491968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨91674419263666660000000, 0⟩, ⟨91674464544692520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk051_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk048 compactSamplesD6Chunk048_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk051_ledger : (compactLinkedCheck geometryD6Chunk051 priceD6Chunk051_scores priceD6Chunk051 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk051) 146932807680000000000000 1270235982600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk051_checked : compactChargeCheck geometryD6Chunk051 priceD6Chunk051 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk051_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk051_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk051) 146932807680000000000000 1270235982600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk051_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk052 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 357378381218036340000000⟩, ⟨0, 357378147095405850000000⟩)
  | .score2 => (⟨0, 494152694579893068065912⟩, ⟨0, 494152370854858765606780⟩)
  | .score3 => (⟨595630245159009750000000, 0⟩, ⟨595630635363393900000000, 0⟩)
  | .score4 => (⟨494152291437492744405480, 0⟩, ⟨494152615162475019613392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨494152370854858765606780, 0⟩, ⟨494152694579893068065912, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨79417366021201300, 0⟩, ⟨79417418048452520, 0⟩)
  | .rough => (⟨79417366021201300000000, 0⟩, ⟨79417418048452520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk052_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk049 compactSamplesD6Chunk049_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk052_ledger : (compactLinkedCheck geometryD6Chunk052 priceD6Chunk052_scores priceD6Chunk052 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk052) 146932807680000000000000 1115372350800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk052_checked : compactChargeCheck geometryD6Chunk052 priceD6Chunk052 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk052_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk052_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk052) 146932807680000000000000 1115372350800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk052_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk053 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 774061294096857250000000⟩, ⟨0, 774060596286821690000000⟩)
  | .score2 => (⟨0, 813155076795276784335900⟩, ⟨0, 813154343742510315295596⟩)
  | .score3 => (⟨492584015818886530000000, 0⟩, ⟨492584459879818250000000, 0⟩)
  | .score4 => (⟨938254892924343242753120, 0⟩, ⟨938255738754351043948000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨813154343742510315295596, 0⟩, ⟨813155076795276784335900, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨140738290233967580000000, 0⟩, ⟨140738417108519500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk053_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk049 compactSamplesD6Chunk049_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk053_ledger : (compactLinkedCheck geometryD6Chunk053 priceD6Chunk053_scores priceD6Chunk053 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk053) 146932807680000000000000 1940307566400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk053_checked : compactChargeCheck geometryD6Chunk053 priceD6Chunk053 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk053_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk053_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk053) 146932807680000000000000 1940307566400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk053_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk054 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 217728386861123380000000⟩, ⟨0, 217728305380363800000000⟩)
  | .score2 => (⟨0, 237521813236603873127744⟩, ⟨0, 237521724348526216621440⟩)
  | .score3 => (⟨197934823073058000000000, 0⟩, ⟨197934897146475800000000, 0⟩)
  | .score4 => (⟨255115889497523885804880, 0⟩, ⟨255115984969889873641688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨237521724348526216621440, 0⟩, ⟨237521813236603873127744, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39586964614611600000000, 0⟩, ⟨39586979429295160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk054_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk050 compactSamplesD6Chunk050_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk054_ledger : (compactLinkedCheck geometryD6Chunk054 priceD6Chunk054_scores priceD6Chunk054 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk054) 146932807680000000000000 553170643200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk054_checked : compactChargeCheck geometryD6Chunk054 priceD6Chunk054 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk054_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk054_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk054) 146932807680000000000000 553170643200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk054_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk055 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 516936046530893220000000⟩, ⟨0, 516935563257405160000000⟩)
  | .score2 => (⟨0, 584816385019469514524424⟩, ⟨0, 584815838285968998017872⟩)
  | .score3 => (⟨610923847486024280000000, 0⟩, ⟨610924418627419260000000, 0⟩)
  | .score4 => (⟨584815744297684769398752, 0⟩, ⟨584816291031097417998384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨584815838285968998017872, 0⟩, ⟨584816385019469514524424, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨93988284228619120, 0⟩, ⟨93988372096526040, 0⟩)
  | .rough => (⟨93988284228619120000000, 0⟩, ⟨93988372096526040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk055_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk050 compactSamplesD6Chunk050_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk055_ledger : (compactLinkedCheck geometryD6Chunk055 priceD6Chunk055_scores priceD6Chunk055 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk055) 146932807680000000000000 1331748734400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk055_checked : compactChargeCheck geometryD6Chunk055 priceD6Chunk055 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk055_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk055_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk055) 146932807680000000000000 1331748734400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk055_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk056 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 279039814533873770000000⟩, ⟨0, 279039571954152880000000⟩)
  | .score2 => (⟨0, 265421822207731551662680⟩, ⟨0, 265421590410291491369796⟩)
  | .score3 => (⟨224681684766092690000000, 0⟩, ⟨224681887220788780000000, 0⟩)
  | .score4 => (⟨268807835223101225063708, 0⟩, ⟨268808067851635064508636, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨265421590410291491369796, 0⟩, ⟨265421822207731551662680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨35310016734665740, 0⟩, ⟨35310052184577640, 0⟩)
  | .rough => (⟨42929164916023520000000, 0⟩, ⟨42929202235980580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk056_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk051 compactSamplesD6Chunk051_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk051 compactSamplesD6Chunk051_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk056_ledger : (compactLinkedCheck geometryD6Chunk056 priceD6Chunk056_scores priceD6Chunk056 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk056) 146932807680000000000000 608558832000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk056_checked : compactChargeCheck geometryD6Chunk056 priceD6Chunk056 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk056_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk056_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk056) 146932807680000000000000 608558832000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk056_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk057 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 988713964704741390000000⟩, ⟨0, 988713545274829260000000⟩)
  | .score2 => (⟨0, 884747593578729627972772⟩, ⟨0, 884747235811594555075304⟩)
  | .score3 => (⟨358862943988356720000000, 0⟩, ⟨358863160042529400000000, 0⟩)
  | .score4 => (⟨1033550357688039338663016, 0⟩, ⟨1033550738060684009512740, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨884747235811594555075304, 0⟩, ⟨884747593578729627972772, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨42546498159866440, 0⟩, ⟨42546540520512020, 0⟩)
  | .rough => (⟨154148966339171600000000, 0⟩, ⟨154149025653995560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk057_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk052 compactSamplesD6Chunk052_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk052 compactSamplesD6Chunk052_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk057_ledger : (compactLinkedCheck geometryD6Chunk057 priceD6Chunk057_scores priceD6Chunk057 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk057) 146932807680000000000000 2180169165000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk057_checked : compactChargeCheck geometryD6Chunk057 priceD6Chunk057 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk057_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk057_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk057) 146932807680000000000000 2180169165000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk057_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk058 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1409143733423312160000000⟩, ⟨0, 1409143116786839880000000⟩)
  | .score2 => (⟨0, 1301589953716760182806544⟩, ⟨0, 1301589386342254026351824⟩)
  | .score3 => (⟨330872120948263950000000, 0⟩, ⟨330872250908423520000000, 0⟩)
  | .score4 => (⟨1621076822006986812587372, 0⟩, ⟨1621077533581764727368928, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1301589386342254026351824, 0⟩, ⟨1301589953716760182806544, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨234857186131139980000000, 0⟩, ⟨234857288903885360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk058_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk053 compactSamplesD6Chunk053_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk053 compactSamplesD6Chunk053_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk058_ledger : (compactLinkedCheck geometryD6Chunk058 priceD6Chunk058_scores priceD6Chunk058 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk058) 146932807680000000000000 3285599399700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk058_checked : compactChargeCheck geometryD6Chunk058 priceD6Chunk058 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk058_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk058_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk058) 146932807680000000000000 3285599399700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk058_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk059 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 630311355148576320000000⟩, ⟨0, 630311132007724440000000⟩)
  | .score2 => (⟨0, 567566099623110652074348⟩, ⟨0, 567565894151595327151412⟩)
  | .score3 => (⟨49204085684033100000000, 0⟩, ⟨49204133772039990000000, 0⟩)
  | .score4 => (⟨739745637459143461458336, 0⟩, ⟨739745894798126036154996, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨567565894151595327151412, 0⟩, ⟨567566099623110652074348, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨105051855334620740000000, 0⟩, ⟨105051892524762720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk059_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk054 compactSamplesD6Chunk054_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk054 compactSamplesD6Chunk054_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk059_ledger : (compactLinkedCheck geometryD6Chunk059 priceD6Chunk059_scores priceD6Chunk059 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk059) 146932807680000000000000 1458197972550) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk059_checked : compactChargeCheck geometryD6Chunk059 priceD6Chunk059 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk059_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk059_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk059) 146932807680000000000000 1458197972550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk059_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk060 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1923799723486950240000000⟩, ⟨0, 1923799249092196920000000⟩)
  | .score2 => (⟨0, 1767921682945152310664756⟩, ⟨0, 1767921250016611891545476⟩)
  | .score3 => (⟨390676300680283500000000, 0⟩, ⟨390676376580237330000000, 0⟩)
  | .score4 => (⟨2222179535338846251381888, 0⟩, ⟨2222180086339828979677852, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1767921250016611891545476, 0⟩, ⟨1767921682945152310664756, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨320633208182032820000000, 0⟩, ⟨320633287247825040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk060_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk055 compactSamplesD6Chunk055_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk055 compactSamplesD6Chunk055_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk060_ledger : (compactLinkedCheck geometryD6Chunk060 priceD6Chunk060_scores priceD6Chunk060 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk060) 146932807680000000000000 4460203105650) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk060_checked : compactChargeCheck geometryD6Chunk060 priceD6Chunk060 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk060_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk060_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk060) 146932807680000000000000 4460203105650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk060_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk061 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1113118259668305240000000⟩, ⟨0, 1113118102951047840000000⟩)
  | .score2 => (⟨0, 1007535453445004794564700⟩, ⟨0, 1007535312171875583646768⟩)
  | .score3 => (⟨122156671798267920000000, 0⟩, ⟨122156685088617360000000, 0⟩)
  | .score4 => (⟨1301153299113417478389760, 0⟩, ⟨1301153482883377937856408, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1007535312171875583646768, 0⟩, ⟨1007535453445004794564700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨185519683825174640000000, 0⟩, ⟨185519709944717540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk061_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk056 compactSamplesD6Chunk056_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk056 compactSamplesD6Chunk056_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk061_ledger : (compactLinkedCheck geometryD6Chunk061 priceD6Chunk061_scores priceD6Chunk061 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk061) 146932807680000000000000 2582449246800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk061_checked : compactChargeCheck geometryD6Chunk061 priceD6Chunk061 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk061_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk061_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk061) 146932807680000000000000 2582449246800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk061_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk062 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 538040805888244920000000⟩, ⟨0, 538040678873032320000000⟩)
  | .score2 => (⟨0, 518113227148320226424484⟩, ⟨0, 518113104837408160054464⟩)
  | .score3 => (⟨269020339436516160000000, 0⟩, ⟨269020402944122460000000, 0⟩)
  | .score4 => (⟨597822737396400856430080, 0⟩, ⟨597822878524358405224480, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨518113104837408160054464, 0⟩, ⟨518113227148320226424484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨89673446478838720000000, 0⟩, ⟨89673467648040820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk062_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk057 compactSamplesD6Chunk057_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk062_ledger : (compactLinkedCheck geometryD6Chunk062 priceD6Chunk062_scores priceD6Chunk062 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk062) 146932807680000000000000 1274592357000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk062_checked : compactChargeCheck geometryD6Chunk062 priceD6Chunk062 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk062_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk062_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk062) 146932807680000000000000 1274592357000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk062_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk063 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 194316525558697920000000⟩, ⟨0, 194316292817412960000000⟩)
  | .score2 => (⟨0, 187119566106622757527584⟩, ⟨0, 187119341985446590976592⟩)
  | .score3 => (⟨97158146408706480000000, 0⟩, ⟨97158262779348960000000, 0⟩)
  | .score4 => (⟨215906905656550925594240, 0⟩, ⟨215907164257875218356480, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187119341985446590976592, 0⟩, ⟨187119566106622757527584, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32386048802902160000000, 0⟩, ⟨32386087593116320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk063_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk057 compactSamplesD6Chunk057_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk063_ledger : (compactLinkedCheck geometryD6Chunk063 priceD6Chunk063_scores priceD6Chunk063 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk063) 146932807680000000000000 458029843650) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk063_checked : compactChargeCheck geometryD6Chunk063 priceD6Chunk063 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk063_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk063_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk063) 146932807680000000000000 458029843650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk063_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk064 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1553363817348521760000000⟩, ⟨0, 1553363402929624920000000⟩)
  | .score2 => (⟨0, 1495831415636239355018352⟩, ⟨0, 1495831016566299522950484⟩)
  | .score3 => (⟨776681701464812460000000, 0⟩, ⟨776681908674260880000000, 0⟩)
  | .score4 => (⟨1725958646204737497944480, 0⟩, ⟨1725959106669994245101440, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1495831016566299522950484, 0⟩, ⟨1495831415636239355018352, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨258893900488270820000000, 0⟩, ⟨258893969558086960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk064_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk058 compactSamplesD6Chunk058_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk064_ledger : (compactLinkedCheck geometryD6Chunk064 priceD6Chunk064_scores priceD6Chunk064 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk064) 146932807680000000000000 3658227502500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk064_checked : compactChargeCheck geometryD6Chunk064 priceD6Chunk064 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk064_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk064_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk064) 146932807680000000000000 3658227502500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk064_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk065 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8116330636560240000000000⟩, ⟨0, 8116324721176561080000000⟩)
  | .score2 => (⟨0, 7515118855544131262160000⟩, ⟨0, 7515113378338554769039720⟩)
  | .score3 => (⟨2029081180294140270000000, 0⟩, ⟨2029082659140060000000000, 0⟩)
  | .score4 => (⟨9318739561072009897911516, 0⟩, ⟨9318746352806175467448000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7515113378338554769039720, 0⟩, ⟨7515118855544131262160000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1352720786862760180000000, 0⟩, ⟨1352721772760040000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk065_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk058 compactSamplesD6Chunk058_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk065_ledger : (compactLinkedCheck geometryD6Chunk065 priceD6Chunk065_scores priceD6Chunk065 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk065) 146932807680000000000000 18675842271300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk065_checked : compactChargeCheck geometryD6Chunk065 priceD6Chunk065 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk065_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk065_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk065) 146932807680000000000000 18675842271300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk065_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk066 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5467479716721094320000000⟩, ⟨0, 5467476397503519120000000⟩)
  | .score2 => (⟨0, 4859980573173934011275896⟩, ⟨0, 4859977622759159855767336⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨6479969556181502307298768, 0⟩, ⟨6479973490067499046024048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4859977622759159855767336, 0⟩, ⟨4859980573173934011275896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨911246066250586520000000, 0⟩, ⟨911246619453515720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk066_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk059 compactSamplesD6Chunk059_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk066_ledger : (compactLinkedCheck geometryD6Chunk066 priceD6Chunk066_scores priceD6Chunk066 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk066) 146932807680000000000000 12452352399900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk066_checked : compactChargeCheck geometryD6Chunk066 priceD6Chunk066 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk066_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk066_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk066) 146932807680000000000000 12452352399900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk066_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk067 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5118739531273910520000000⟩, ⟨0, 5118737897474910480000000⟩)
  | .score2 => (⟨0, 4929155239632259313897604⟩, ⟨0, 4929153666344762978079096⟩)
  | .score3 => (⟨2559368948737455240000000, 0⟩, ⟨2559369765636955260000000, 0⟩)
  | .score4 => (⟨5687484277755279433373120, 0⟩, ⟨5687486093086775567150880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4929153666344762978079096, 0⟩, ⟨4929155239632259313897604, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨853122982912485080000000, 0⟩, ⟨853123255212318420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk067_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk059 compactSamplesD6Chunk059_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk067_ledger : (compactLinkedCheck geometryD6Chunk067 priceD6Chunk067_scores priceD6Chunk067 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk067) 146932807680000000000000 11929269471300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk067_checked : compactChargeCheck geometryD6Chunk067 priceD6Chunk067 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk067_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk067_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk067) 146932807680000000000000 11929269471300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk067_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk068 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 93773471621479800000000⟩, ⟨0, 93773420207241600000000⟩)
  | .score2 => (⟨0, 93773446615220700938720⟩, ⟨0, 93773395200996211402240⟩)
  | .score3 => (⟨70330065155431200000000, 0⟩, ⟨70330103716109850000000, 0⟩)
  | .score4 => (⟨100719558152085404956480, 0⟩, ⟨100719613374763033495940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨93773395200996211402240, 0⟩, ⟨93773446615220700938720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨15628903367873600000000, 0⟩, ⟨15628911936913300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk068_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk060 compactSamplesD6Chunk060_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk068_ledger : (compactLinkedCheck geometryD6Chunk068 priceD6Chunk068_scores priceD6Chunk068 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk068) 146932807680000000000000 225941774850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk068_checked : compactChargeCheck geometryD6Chunk068 priceD6Chunk068 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk068_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk068_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk068) 146932807680000000000000 225941774850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk068_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk069 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 341988058892498160000000⟩, ⟨0, 341987871380634720000000⟩)
  | .score2 => (⟨0, 341987967695682455333824⟩, ⟨0, 341987780183869018497408⟩)
  | .score3 => (⟨256490903535476040000000, 0⟩, ⟨256491044169373620000000, 0⟩)
  | .score4 => (⟨367320155569731016683216, 0⟩, ⟨367320356971279474787848, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨341987780183869018497408, 0⟩, ⟨341987967695682455333824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56997978563439120000000, 0⟩, ⟨56998009815416360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk069_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk060 compactSamplesD6Chunk060_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk069_ledger : (compactLinkedCheck geometryD6Chunk069 priceD6Chunk069_scores priceD6Chunk069 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk069) 146932807680000000000000 822708807300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk069_checked : compactChargeCheck geometryD6Chunk069 priceD6Chunk069 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk069_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk069_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk069) 146932807680000000000000 822708807300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk069_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk070 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 139481417772980640000000⟩, ⟨0, 139481391438136800000000⟩)
  | .score2 => (⟨0, 139481380577935900538496⟩, ⟨0, 139481354243099083163520⟩)
  | .score3 => (⟨104611043578602600000000, 0⟩, ⟨104611063329735480000000, 0⟩)
  | .score4 => (⟨149813284884348484673040, 0⟩, ⟨149813313169909891167792, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨139481354243099083163520, 0⟩, ⟨139481380577935900538496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23246898573022800000000, 0⟩, ⟨23246902962163440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk070_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk061 compactSamplesD6Chunk061_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk070_ledger : (compactLinkedCheck geometryD6Chunk070 priceD6Chunk070_scores priceD6Chunk070 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk070) 146932807680000000000000 335018064300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk070_checked : compactChargeCheck geometryD6Chunk070 priceD6Chunk070 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk070_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk070_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk070) 146932807680000000000000 335018064300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk070_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk071 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 264800012901931800000000⟩, ⟨0, 264799810009566000000000⟩)
  | .score2 => (⟨0, 264799942288595026151520⟩, ⟨0, 264799739396283330782400⟩)
  | .score3 => (⟨198599857507174500000000, 0⟩, ⟨198600009676448850000000, 0⟩)
  | .score4 => (⟨284414494042950921709800, 0⟩, ⟨284414711964291432111540, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨264799739396283330782400, 0⟩, ⟨264799942288595026151520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44133301668261000000000, 0⟩, ⟨44133335483655300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk071_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk061 compactSamplesD6Chunk061_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk071_ledger : (compactLinkedCheck geometryD6Chunk071 priceD6Chunk071_scores priceD6Chunk071 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk071) 146932807680000000000000 637296178500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk071_checked : compactChargeCheck geometryD6Chunk071 priceD6Chunk071 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk071_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk071_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk071) 146932807680000000000000 637296178500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk071_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_misc : geometryD6Chunk072Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_vertices01 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_vertices02 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_vertices03 : sliceAll geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_vertices_all : sliceLedger geometryD6Chunk072Packet.geometry.vertices (geometryD6Chunk072Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_vertices01, geometryD6Chunk072_vertices02, geometryD6Chunk072_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes01 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes02 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes03 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes04 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes05 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes06 : sliceAll geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_planes_all : sliceLedger geometryD6Chunk072Packet.geometry.planes (fun G => G.check geometryD6Chunk072Packet.geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_planes01, geometryD6Chunk072_planes02, geometryD6Chunk072_planes03, geometryD6Chunk072_planes04, geometryD6Chunk072_planes05, geometryD6Chunk072_planes06] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs01 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs02 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs03 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs04 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs05 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs06 : sliceAll (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_pairs_all : sliceLedger (List.range geometryD6Chunk072Packet.geometry.faces.length) geometryD6Chunk072Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_pairs01, geometryD6Chunk072_pairs02, geometryD6Chunk072_pairs03, geometryD6Chunk072_pairs04, geometryD6Chunk072_pairs05, geometryD6Chunk072_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows01 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows02 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows03 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows04 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows05 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows06 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows07 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows08 : sliceAll (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_rows_all : sliceLedger (List.finRange geometryD6Chunk072Packet.masses.length) (geometryD6Chunk072Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk072_rows01, geometryD6Chunk072_rows02, geometryD6Chunk072_rows03, geometryD6Chunk072_rows04, geometryD6Chunk072_rows05, geometryD6Chunk072_rows06, geometryD6Chunk072_rows07, geometryD6Chunk072_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk073 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 330777946033659480000000⟩, ⟨0, 330777878277855000000000⟩)
  | .score2 => (⟨0, 343028891639387384973548⟩, ⟨0, 343028821374126984135500⟩)
  | .score3 => (⟨330777878277855000000000, 0⟩, ⟨330777946033659480000000, 0⟩)
  | .score4 => (⟨343028766244480604493000, 0⟩, ⟨343028836509729712696968, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨343028821374126984135500, 0⟩, ⟨343028891639387384973548, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨55129646379642500, 0⟩, ⟨55129657672276580, 0⟩)
  | .rough => (⟨55129646379642500000000, 0⟩, ⟨55129657672276580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk073_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk062 compactSamplesD6Chunk062_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk063 compactSamplesD6Chunk063_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk073_ledger : (compactLinkedCheck geometryD6Chunk073 priceD6Chunk073_scores priceD6Chunk073 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk073) 146932807680000000000000 808054763850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk073_checked : compactChargeCheck geometryD6Chunk073 priceD6Chunk073 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk073_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk073_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk073) 146932807680000000000000 808054763850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk073_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk074 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 288524803540465920000000⟩, ⟨0, 288524729541168240000000⟩)
  | .score2 => (⟨0, 299210829366739996836992⟩, ⟨0, 299210752626747595165624⟩)
  | .score3 => (⟨288524729541168240000000, 0⟩, ⟨288524803540465920000000, 0⟩)
  | .score4 => (⟨299210704539292671637584, 0⟩, ⟨299210781279272740092672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨299210752626747595165624, 0⟩, ⟨299210829366739996836992, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨48087454923528040, 0⟩, ⟨48087467256744320, 0⟩)
  | .rough => (⟨48087454923528040000000, 0⟩, ⟨48087467256744320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk074_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk063 compactSamplesD6Chunk063_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk064 compactSamplesD6Chunk064_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk074_ledger : (compactLinkedCheck geometryD6Chunk074 priceD6Chunk074_scores priceD6Chunk074 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk074) 146932807680000000000000 705124768350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk074_checked : compactChargeCheck geometryD6Chunk074 priceD6Chunk074 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk074_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk074_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk074) 146932807680000000000000 705124768350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk074_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_misc : geometryD6Chunk075Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_vertices01 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_vertices02 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_vertices03 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_vertices_all : sliceLedger geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_vertices01, geometryD6Chunk075_vertices02, geometryD6Chunk075_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes01 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes02 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes03 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes04 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes05 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes06 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes07 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes08 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_planes_all : sliceLedger geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_planes01, geometryD6Chunk075_planes02, geometryD6Chunk075_planes03, geometryD6Chunk075_planes04, geometryD6Chunk075_planes05, geometryD6Chunk075_planes06, geometryD6Chunk075_planes07, geometryD6Chunk075_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs01 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs02 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs03 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs04 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs05 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs06 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs07 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_pairs_all : sliceLedger (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_pairs01, geometryD6Chunk075_pairs02, geometryD6Chunk075_pairs03, geometryD6Chunk075_pairs04, geometryD6Chunk075_pairs05, geometryD6Chunk075_pairs06, geometryD6Chunk075_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows01 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows02 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows03 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows04 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows05 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows06 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows07 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows08 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows09 : sliceAll (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_rows_all : sliceLedger (List.finRange geometryD6Chunk075Packet.masses.length) (geometryD6Chunk075Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_rows01, geometryD6Chunk075_rows02, geometryD6Chunk075_rows03, geometryD6Chunk075_rows04, geometryD6Chunk075_rows05, geometryD6Chunk075_rows06, geometryD6Chunk075_rows07, geometryD6Chunk075_rows08, geometryD6Chunk075_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk076 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1689374785051251360000000⟩, ⟨0, 1689373529614542720000000⟩)
  | .score2 => (⟨0, 1001110573904265913863096⟩, ⟨0, 1001109829942076464620192⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨2064789099925388722263872, 0⟩, ⟨2064790634347460694429936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1001109829942076464620192, 0⟩, ⟨1001110573904265913863096, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨281562254935757120000000, 0⟩, ⟨281562464175208560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk076_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk065 compactSamplesD6Chunk065_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk065 compactSamplesD6Chunk065_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk076_ledger : (compactLinkedCheck geometryD6Chunk076 priceD6Chunk076_scores priceD6Chunk076 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk076) 146932807680000000000000 3781431477000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk076_checked : compactChargeCheck geometryD6Chunk076 priceD6Chunk076 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk076_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk076_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk076) 146932807680000000000000 3781431477000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk076_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk077 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4323515365293062160000000⟩, ⟨0, 4323513744156854280000000⟩)
  | .score2 => (⟨0, 2562082130580124144090476⟩, ⟨0, 2562081169907209046392758⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨5284292606591005115210828, 0⟩, ⟨5284294587978965117605016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2562081169907209046392758, 0⟩, ⟨2562082130580124144090476, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨720585624026142380000000, 0⟩, ⟨720585894215510360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk077_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk066 compactSamplesD6Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk066 compactSamplesD6Chunk066_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk077_ledger : (compactLinkedCheck geometryD6Chunk077 priceD6Chunk077_scores priceD6Chunk077 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk077) 146932807680000000000000 9637308592200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk077_checked : compactChargeCheck geometryD6Chunk077 priceD6Chunk077 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk077_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk077_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk077) 146932807680000000000000 9637308592200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk077_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk078 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 13976800615295458800000000⟩, ⟨0, 13976794765042501920000000⟩)
  | .score2 => (⟨0, 8282545122099381874620180⟩, ⟨0, 8282541655284234062652312⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨17082742790067664938415792, 0⟩, ⟨17082749940374169343179880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8282541655284234062652312, 0⟩, ⟨8282545122099381874620180, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2329465794173750320000000, 0⟩, ⟨2329466769215909800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk078_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk067 compactSamplesD6Chunk067_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk078_ledger : (compactLinkedCheck geometryD6Chunk078 priceD6Chunk078_scores priceD6Chunk078 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk078) 146932807680000000000000 30834987445800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk078_checked : compactChargeCheck geometryD6Chunk078 priceD6Chunk078 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk078_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk078_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk078) 146932807680000000000000 30834987445800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk078_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk079 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 338829465837237480000000⟩, ⟨0, 338829283669589160000000⟩)
  | .score2 => (⟨0, 279668689081871969384568⟩, ⟨0, 279668538721314416060856⟩)
  | .score3 => (⟨96808366762739760000000, 0⟩, ⟨96808418810639280000000, 0⟩)
  | .score4 => (⟨322694426797976849680320, 0⟩, ⟨322694600290905852480960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨279668538721314416060856, 0⟩, ⟨279668689081871969384568, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨48404183381369880000000, 0⟩, ⟨48404209405319640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk079_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk067 compactSamplesD6Chunk067_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk079_ledger : (compactLinkedCheck geometryD6Chunk079 priceD6Chunk079_scores priceD6Chunk079 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk079) 146932807680000000000000 692479368000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk079_checked : compactChargeCheck geometryD6Chunk079 priceD6Chunk079 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk079_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk079_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk079) 146932807680000000000000 692479368000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk079_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk080 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 301965616824640580000000⟩, ⟨0, 301965389239025960000000⟩)
  | .score2 => (⟨0, 249241393443961130954028⟩, ⟨0, 249241205595568614695736⟩)
  | .score3 => (⟨86275825496864560000000, 0⟩, ⟨86275890521325880000000, 0⟩)
  | .score4 => (⟨287585969955114537513920, 0⟩, ⟨287586186703232238232160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249241205595568614695736, 0⟩, ⟨249241393443961130954028, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨43137912748432280000000, 0⟩, ⟨43137945260662940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk080_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk068 compactSamplesD6Chunk068_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk068 compactSamplesD6Chunk068_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk080_ledger : (compactLinkedCheck geometryD6Chunk080 priceD6Chunk080_scores priceD6Chunk080 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk080) 146932807680000000000000 612915206400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk080_checked : compactChargeCheck geometryD6Chunk080 priceD6Chunk080 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk080_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk080_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk080) 146932807680000000000000 612915206400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk080_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk081 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1774338981957175900000000⟩, ⟨0, 1774338649340036500000000⟩)
  | .score2 => (⟨0, 1464533362954914333461940⟩, ⟨0, 1464533088413858370975900⟩)
  | .score3 => (⟨506953899811439000000000, 0⟩, ⟨506953994844907400000000, 0⟩)
  | .score4 => (⟨1689845656766263584748000, 0⟩, ⟨1689845973544364873456800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1464533088413858370975900, 0⟩, ⟨1464533362954914333461940, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨253476949905719500000000, 0⟩, ⟨253476997422453700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk081_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk069 compactSamplesD6Chunk069_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk081_ledger : (compactLinkedCheck geometryD6Chunk081 priceD6Chunk081_scores priceD6Chunk081 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk081) 146932807680000000000000 3582032025600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk081_checked : compactChargeCheck geometryD6Chunk081 priceD6Chunk081 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk081_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk081_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk081) 146932807680000000000000 3582032025600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk081_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_misc : geometryD6Chunk082Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_vertices01 : sliceAll geometryD6Chunk082Packet.geometry.vertices (geometryD6Chunk082Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_vertices02 : sliceAll geometryD6Chunk082Packet.geometry.vertices (geometryD6Chunk082Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_vertices03 : sliceAll geometryD6Chunk082Packet.geometry.vertices (geometryD6Chunk082Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_vertices_all : sliceLedger geometryD6Chunk082Packet.geometry.vertices (geometryD6Chunk082Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk082_vertices01, geometryD6Chunk082_vertices02, geometryD6Chunk082_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes01 : sliceAll geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes02 : sliceAll geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes03 : sliceAll geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes04 : sliceAll geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes05 : sliceAll geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_planes_all : sliceLedger geometryD6Chunk082Packet.geometry.planes (fun G => G.check geometryD6Chunk082Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk082_planes01, geometryD6Chunk082_planes02, geometryD6Chunk082_planes03, geometryD6Chunk082_planes04, geometryD6Chunk082_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs01 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs02 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs03 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs04 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs05 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs06 : sliceAll (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_pairs_all : sliceLedger (List.range geometryD6Chunk082Packet.geometry.faces.length) geometryD6Chunk082Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk082_pairs01, geometryD6Chunk082_pairs02, geometryD6Chunk082_pairs03, geometryD6Chunk082_pairs04, geometryD6Chunk082_pairs05, geometryD6Chunk082_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows01 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows02 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows03 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows04 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows05 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows06 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows07 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows08 : sliceAll (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_rows_all : sliceLedger (List.finRange geometryD6Chunk082Packet.masses.length) (geometryD6Chunk082Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk082_rows01, geometryD6Chunk082_rows02, geometryD6Chunk082_rows03, geometryD6Chunk082_rows04, geometryD6Chunk082_rows05, geometryD6Chunk082_rows06, geometryD6Chunk082_rows07, geometryD6Chunk082_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk083 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 89547699402154420000000⟩, ⟨0, 89547687947391660000000⟩)
  | .score2 => (⟨0, 76755150448086782364704⟩, ⟨0, 76755140629721320596192⟩)
  | .score3 => (⟨44773843973695830000000, 0⟩, ⟨44773849701077210000000, 0⟩)
  | .score4 => (⟨82440694757361002096484, 0⟩, ⟨82440705303011279186108, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨76755140629721320596192, 0⟩, ⟨76755150448086782364704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12792526849627380000000, 0⟩, ⟨12792528486022060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk083_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk070 compactSamplesD6Chunk070_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk083_ledger : (compactLinkedCheck geometryD6Chunk083 priceD6Chunk083_scores priceD6Chunk083 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk083) 146932807680000000000000 185412628800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk083_checked : compactChargeCheck geometryD6Chunk083 priceD6Chunk083 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk083_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk083_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk083) 146932807680000000000000 185412628800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk083_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk084 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 96439894543471920000000⟩, ⟨0, 96439879128626460000000⟩)
  | .score2 => (⟨0, 82662744708142892920704⟩, ⟨0, 82662731495421736313952⟩)
  | .score3 => (⟨48219939564313230000000, 0⟩, ⟨48219947271735960000000, 0⟩)
  | .score4 => (⟨88785884034781133630004, 0⟩, ⟨88785898226220336910608, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨82662731495421736313952, 0⟩, ⟨82662744708142892920704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13777125589803780000000, 0⟩, ⟨13777127791924560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk084_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk070 compactSamplesD6Chunk070_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk071 compactSamplesD6Chunk071_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk084_ledger : (compactLinkedCheck geometryD6Chunk084 priceD6Chunk084_scores priceD6Chunk084 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk084) 146932807680000000000000 199770883200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk084_checked : compactChargeCheck geometryD6Chunk084 priceD6Chunk084 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk084_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk084_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk084) 146932807680000000000000 199770883200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk084_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk085 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 188174839866321700000000⟩, ⟨0, 188174784892607660000000⟩)
  | .score2 => (⟨0, 161292676874026630555040⟩, ⟨0, 161292629753712875975392⟩)
  | .score3 => (⟨94087392446303830000000, 0⟩, ⟨94087419933160850000000, 0⟩)
  | .score4 => (⟨173240207066847045014884, 0⟩, ⟨173240257677547139389580, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨161292629753712875975392, 0⟩, ⟨161292676874026630555040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨26882112127515380000000, 0⟩, ⟨26882119980903100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk085_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk071 compactSamplesD6Chunk071_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk085_ledger : (compactLinkedCheck geometryD6Chunk085 priceD6Chunk085_scores priceD6Chunk085 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk085) 146932807680000000000000 389539886400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk085_checked : compactChargeCheck geometryD6Chunk085 priceD6Chunk085 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk085_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk085_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk085) 146932807680000000000000 389539886400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk085_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk086 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 561505551443154220000000⟩, ⟨0, 561505522720672040000000⟩)
  | .score2 => (⟨0, 481290344321434715850464⟩, ⟨0, 481290319702170840989248⟩)
  | .score3 => (⟨280752761360336020000000, 0⟩, ⟨280752775721577110000000, 0⟩)
  | .score4 => (⟨516941380221706945523896, 0⟩, ⟨516941406664616197030628, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨481290319702170840989248, 0⟩, ⟨481290344321434715850464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80215074674381720000000, 0⟩, ⟨80215078777593460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk086_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk072 compactSamplesD6Chunk072_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk086_ledger : (compactLinkedCheck geometryD6Chunk086 priceD6Chunk086_scores priceD6Chunk086 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk086) 146932807680000000000000 1147549032000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk086_checked : compactChargeCheck geometryD6Chunk086 priceD6Chunk086 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk086_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk086_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk086) 146932807680000000000000 1147549032000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk086_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk087 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 241583826670331740000000⟩, ⟨0, 241583682075081360000000⟩)
  | .score2 => (⟨0, 214741123276423937351692⟩, ⟨0, 214740994747345997838288⟩)
  | .score3 => (⟨172559772910772400000000, 0⟩, ⟨172559876193094100000000, 0⟩)
  | .score4 => (⟨214740960235391415683808, 0⟩, ⟨214741088764448698732872, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨214740994747345997838288, 0⟩, ⟨214741123276423937351692, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨34511954582154480, 0⟩, ⟨34511975238618820, 0⟩)
  | .rough => (⟨34511954582154480000000, 0⟩, ⟨34511975238618820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk087_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk072 compactSamplesD6Chunk072_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk087_ledger : (compactLinkedCheck geometryD6Chunk087 priceD6Chunk087_scores priceD6Chunk087 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk087) 146932807680000000000000 507066739200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk087_checked : compactChargeCheck geometryD6Chunk087 priceD6Chunk087 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk087_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk087_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk087) 146932807680000000000000 507066739200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk087_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk088 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 195989756830497140000000⟩, ⟨0, 195989638298368320000000⟩)
  | .score2 => (⟨0, 174213071762815716107012⟩, ⟨0, 174212966400950901013056⟩)
  | .score3 => (⟨139992598784548800000000, 0⟩, ⟨139992683450355100000000, 0⟩)
  | .score4 => (⟨174212938402431144103296, 0⟩, ⟨174213043764279026035992, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨174212966400950901013056, 0⟩, ⟨174213071762815716107012, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨27998519756909760, 0⟩, ⟨27998536690071020, 0⟩)
  | .rough => (⟨27998519756909760000000, 0⟩, ⟨27998536690071020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk088_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk073 compactSamplesD6Chunk073_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk073 compactSamplesD6Chunk073_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk088_ledger : (compactLinkedCheck geometryD6Chunk088 priceD6Chunk088_scores priceD6Chunk088 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk088) 146932807680000000000000 413144323200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk088_checked : compactChargeCheck geometryD6Chunk088 priceD6Chunk088 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk088_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk088_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk088) 146932807680000000000000 413144323200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk088_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk089 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 594329074235485120000000⟩, ⟨0, 594328597866361820000000⟩)
  | .score2 => (⟨0, 528292372698137823522496⟩, ⟨0, 528291949259027509065356⟩)
  | .score3 => (⟨424520427047401300000000, 0⟩, ⟨424520767311060800000000, 0⟩)
  | .score4 => (⟨528291864354942099585096, 0⟩, ⟨528292287793984361310336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨528291949259027509065356, 0⟩, ⟨528292372698137823522496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨84904085409480260, 0⟩, ⟨84904153462212160, 0⟩)
  | .rough => (⟨84904085409480260000000, 0⟩, ⟨84904153462212160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk089_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk074 compactSamplesD6Chunk074_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk089_ledger : (compactLinkedCheck geometryD6Chunk089 priceD6Chunk089_scores priceD6Chunk089 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk089) 146932807680000000000000 1250006385600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk089_checked : compactChargeCheck geometryD6Chunk089 priceD6Chunk089 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk089_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk089_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk089) 146932807680000000000000 1250006385600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk089_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_misc : geometryD6Chunk090Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_vertices01 : sliceAll geometryD6Chunk090Packet.geometry.vertices (geometryD6Chunk090Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_vertices02 : sliceAll geometryD6Chunk090Packet.geometry.vertices (geometryD6Chunk090Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_vertices03 : sliceAll geometryD6Chunk090Packet.geometry.vertices (geometryD6Chunk090Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_vertices_all : sliceLedger geometryD6Chunk090Packet.geometry.vertices (geometryD6Chunk090Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk090_vertices01, geometryD6Chunk090_vertices02, geometryD6Chunk090_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes01 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes02 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes03 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes04 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes05 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes06 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes07 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes08 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes09 : sliceAll geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_planes_all : sliceLedger geometryD6Chunk090Packet.geometry.planes (fun G => G.check geometryD6Chunk090Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk090_planes01, geometryD6Chunk090_planes02, geometryD6Chunk090_planes03, geometryD6Chunk090_planes04, geometryD6Chunk090_planes05, geometryD6Chunk090_planes06, geometryD6Chunk090_planes07, geometryD6Chunk090_planes08, geometryD6Chunk090_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs01 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs02 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs03 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs04 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs05 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs06 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs07 : sliceAll (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 30 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_pairs_all : sliceLedger (List.range geometryD6Chunk090Packet.geometry.faces.length) geometryD6Chunk090Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk090_pairs01, geometryD6Chunk090_pairs02, geometryD6Chunk090_pairs03, geometryD6Chunk090_pairs04, geometryD6Chunk090_pairs05, geometryD6Chunk090_pairs06, geometryD6Chunk090_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows01 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows02 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows03 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows04 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows05 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows06 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows07 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows08 : sliceAll (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_rows_all : sliceLedger (List.finRange geometryD6Chunk090Packet.masses.length) (geometryD6Chunk090Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk090_rows01, geometryD6Chunk090_rows02, geometryD6Chunk090_rows03, geometryD6Chunk090_rows04, geometryD6Chunk090_rows05, geometryD6Chunk090_rows06, geometryD6Chunk090_rows07, geometryD6Chunk090_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk091 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 42701003985999040000000⟩, ⟨0, 42700999034915680000000⟩)
  | .score2 => (⟨0, 32025744449298482800192⟩, ⟨0, 32025740735986953016864⟩)
  | .score3 => (⟨13344062198411150000000, 0⟩, ⟨13344063745624700000000, 0⟩)
  | .score4 => (⟨34398012885296283458428, 0⟩, ⟨34398016873667353516984, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨32025740735986953016864, 0⟩, ⟨32025744449298482800192, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5337624879364460000000, 0⟩, ⟨5337625498249880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk091_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk075 compactSamplesD6Chunk075_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk075 compactSamplesD6Chunk075_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk076 compactSamplesD6Chunk076_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk091_ledger : (compactLinkedCheck geometryD6Chunk091 priceD6Chunk091_scores priceD6Chunk091 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk091) 146932807680000000000000 77170060800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk091_checked : compactChargeCheck geometryD6Chunk091 priceD6Chunk091 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk091_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk091_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk091) 146932807680000000000000 77170060800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk091_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk092 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 172300537079032640000000⟩, ⟨0, 172300421940868320000000⟩)
  | .score2 => (⟨0, 132727104649128950291028⟩, ⟨0, 132727015270021262696892⟩)
  | .score3 => (⟨77480583822758820000000, 0⟩, ⟨77480640225612670000000, 0⟩)
  | .score4 => (⟨135295771889716705342416, 0⟩, ⟨135295861614359094999988, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨132727015270021262696892, 0⟩, ⟨132727104649128950291028, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨15757801310824980, 0⟩, ⟨15757814925609980, 0⟩)
  | .rough => (⟨21537552742608540000000, 0⟩, ⟨21537567134879080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk092_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk076 compactSamplesD6Chunk076_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk077 compactSamplesD6Chunk077_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk092_ledger : (compactLinkedCheck geometryD6Chunk092 priceD6Chunk092_scores priceD6Chunk092 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk092) 146932807680000000000000 314859182400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk092_checked : compactChargeCheck geometryD6Chunk092 priceD6Chunk092 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk092_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk092_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk092) 146932807680000000000000 314859182400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk092_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk093 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 82584609431457280000000⟩, ⟨0, 82584542187693600000000⟩)
  | .score2 => (⟨0, 64232457255920971954496⟩, ⟨0, 64232404955229523051020⟩)
  | .score3 => (⟨41292271093846800000000, 0⟩, ⟨41292304715728640000000, 0⟩)
  | .score4 => (⟨64232394632161749589320, 0⟩, ⟨64232446932844793022336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨64232404955229523051020, 0⟩, ⟨64232457255920971954496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨10323067773461700, 0⟩, ⟨10323076178932160, 0⟩)
  | .rough => (⟨10323067773461700000000, 0⟩, ⟨10323076178932160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk093_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk077 compactSamplesD6Chunk077_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk078 compactSamplesD6Chunk078_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk093_ledger : (compactLinkedCheck geometryD6Chunk093 priceD6Chunk093_scores priceD6Chunk093 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk093) 146932807680000000000000 153095443200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk093_checked : compactChargeCheck geometryD6Chunk093 priceD6Chunk093 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk093_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk093_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk093) 146932807680000000000000 153095443200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk093_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk094 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 59769697920587680000000⟩, ⟨0, 59769647926998720000000⟩)
  | .score2 => (⟨0, 46487530707157228325276⟩, ⟨0, 46487491823264841469704⟩)
  | .score3 => (⟨29884823963499360000000, 0⟩, ⟨29884848960293840000000, 0⟩)
  | .score4 => (⟨46487484352058850594864, 0⟩, ⟨46487523235944988251816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨46487491823264841469704, 0⟩, ⟨46487530707157228325276, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨7471205990874840, 0⟩, ⟨7471212240073460, 0⟩)
  | .rough => (⟨7471205990874840000000, 0⟩, ⟨7471212240073460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk094_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk078 compactSamplesD6Chunk078_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk094_ledger : (compactLinkedCheck geometryD6Chunk094 priceD6Chunk094_scores priceD6Chunk094 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk094) 146932807680000000000000 110776377600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk094_checked : compactChargeCheck geometryD6Chunk094 priceD6Chunk094 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk094_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk094_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk094) 146932807680000000000000 110776377600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk094_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk095 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 744632992743076000000000⟩, ⟨0, 744632492980446560000000⟩)
  | .score2 => (⟨0, 579158843360702249320700⟩, ⟨0, 579158454656536247853892⟩)
  | .score3 => (⟨372316246490223280000000, 0⟩, ⟨372316496371538000000000, 0⟩)
  | .score4 => (⟨579158361577474625298072, 0⟩, ⟨579158750281578156436200, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨579158454656536247853892, 0⟩, ⟨579158843360702249320700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨93079061622555820, 0⟩, ⟨93079124092884500, 0⟩)
  | .rough => (⟨93079061622555820000000, 0⟩, ⟨93079124092884500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk095_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk079 compactSamplesD6Chunk079_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk095_ledger : (compactLinkedCheck geometryD6Chunk095 priceD6Chunk095_scores priceD6Chunk095 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk095) 146932807680000000000000 1368746164800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk095_checked : compactChargeCheck geometryD6Chunk095 priceD6Chunk095 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk095_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk095_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk095) 146932807680000000000000 1368746164800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk095_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk096 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 275640321441364020000000⟩, ⟨0, 275640069721087800000000⟩)
  | .score2 => (⟨0, 190566098473675210815868⟩, ⟨0, 190565924444887640396520⟩)
  | .score3 => (⟨91880023240362600000000, 0⟩, ⟨91880107147121340000000, 0⟩)
  | .score4 => (⟨190565893818213226942320, 0⟩, ⟨190566067846972828442088, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨190565924444887640396520, 0⟩, ⟨190566098473675210815868, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30626674413454200, 0⟩, ⟨30626702382373780, 0⟩)
  | .rough => (⟨30626674413454200000000, 0⟩, ⟨30626702382373780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk096_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk079 compactSamplesD6Chunk079_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk080 compactSamplesD6Chunk080_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk096_ledger : (compactLinkedCheck geometryD6Chunk096 priceD6Chunk096_scores priceD6Chunk096 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk096) 146932807680000000000000 453640824000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk096_checked : compactChargeCheck geometryD6Chunk096 priceD6Chunk096 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk096_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk096_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk096) 146932807680000000000000 453640824000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk096_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk097 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 72345622114798020000000⟩, ⟨0, 72345551251284000000000⟩)
  | .score2 => (⟨0, 50016713360279089431468⟩, ⟨0, 50016664368232786805600⟩)
  | .score3 => (⟨24115183750428000000000, 0⟩, ⟨24115207371599340000000, 0⟩)
  | .score4 => (⟨50016656329838203329600, 0⟩, ⟨50016705321876632231688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨50016664368232786805600, 0⟩, ⟨50016713360279089431468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨8038394583476000, 0⟩, ⟨8038402457199780, 0⟩)
  | .rough => (⟨8038394583476000000000, 0⟩, ⟨8038402457199780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk097_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk080 compactSamplesD6Chunk080_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk097_ledger : (compactLinkedCheck geometryD6Chunk097 priceD6Chunk097_scores priceD6Chunk097 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk097) 146932807680000000000000 119489126400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk097_checked : compactChargeCheck geometryD6Chunk097 priceD6Chunk097 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk097_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk097_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk097) 146932807680000000000000 119489126400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk097_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk098 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 810878874195927420000000⟩, ⟨0, 810878551796194380000000⟩)
  | .score2 => (⟨0, 560607470569634225425428⟩, ⟨0, 560607247676049741426692⟩)
  | .score3 => (⟨270292850598731460000000, 0⟩, ⟨270292958065309140000000, 0⟩)
  | .score4 => (⟨560607157578432875182872, 0⟩, ⟨560607380471981536989048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨560607247676049741426692, 0⟩, ⟨560607470569634225425428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨90097616866243820, 0⟩, ⟨90097652688436380, 0⟩)
  | .rough => (⟨90097616866243820000000, 0⟩, ⟨90097652688436380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk098_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk081 compactSamplesD6Chunk081_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk098_ledger : (compactLinkedCheck geometryD6Chunk098 priceD6Chunk098_scores priceD6Chunk098 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk098) 146932807680000000000000 1332028152000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk098_checked : compactChargeCheck geometryD6Chunk098 priceD6Chunk098 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk098_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk098_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk098) 146932807680000000000000 1332028152000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk098_ledger).2

end Goldbach.DS6.Finite
