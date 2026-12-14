import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock20
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock21
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock4
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock22

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock26 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk206 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 496558332341368840000000⟩, ⟨0, 496557858106499980000000⟩)
  | .score2 => (⟨0, 255538713089340065329328⟩, ⟨0, 255538469038721643191816⟩)
  | .score3 => (⟨87115410218278185217544, 0⟩, ⟨87115493417374657253552, 0⟩)
  | .score4 => (⟨267153851143977269423980, 0⟩, ⟨267154106287802896960840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨255538469038721643191816, 0⟩, ⟨255538713089340065329328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52269248221736840000000, 0⟩, ⟨52269298141196720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk206_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk169 compactSamplesD6Chunk169_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk206_ledger : (compactLinkedCheck geometryD6Chunk206 priceD6Chunk206_scores priceD6Chunk206 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk206) 146932807680000000000000 792815688000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk206_checked : compactChargeCheck geometryD6Chunk206 priceD6Chunk206 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk206_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk206_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk206) 146932807680000000000000 792815688000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk206_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk207 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1937133491553223500000000⟩, ⟨0, 1937133170579873600000000⟩)
  | .score2 => (⟨0, 996838288542160430672720⟩, ⟨0, 996838123391598628763172⟩)
  | .score3 => (⟨407639411893039402526668, 0⟩, ⟨407639479361844718158180, 0⟩)
  | .score4 => (⟨996880264605782748109430, 0⟩, ⟨996880429781089262796800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨996838123391598628763172, 0⟩, ⟨996838288542160430672720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨20370904191656840, 0⟩, ⟨20370907558600900, 0⟩)
  | .rough => (⟨203898769153815780000000, 0⟩, ⟨203898802934622800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk207_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk170 compactSamplesD6Chunk170_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk170 compactSamplesD6Chunk170_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk207_ledger : (compactLinkedCheck geometryD6Chunk207 priceD6Chunk207_scores priceD6Chunk207 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk207) 146932807680000000000000 3079031659200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk207_checked : compactChargeCheck geometryD6Chunk207 priceD6Chunk207 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk207_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk207_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk207) 146932807680000000000000 3079031659200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk207_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk208 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 56337371414343600000000⟩, ⟨0, 56337363621530600000000⟩)
  | .score2 => (⟨0, 27542706525670460531064⟩, ⟨0, 27542702715851931905444⟩)
  | .score3 => (⟨4694780114003004594898, 0⟩, ⟨4694780763404061952188, 0⟩)
  | .score4 => (⟨30046584729713595150002, 0⟩, ⟨30046588885879255657212, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨27542702715851931905444, 0⟩, ⟨27542706525670460531064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5633736362153060000000, 0⟩, ⟨5633737141434360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk208_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk171 compactSamplesD6Chunk171_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk208_ledger : (compactLinkedCheck geometryD6Chunk208 priceD6Chunk208_scores priceD6Chunk208 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk208) 146932807680000000000000 86608872000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk208_checked : compactChargeCheck geometryD6Chunk208 priceD6Chunk208 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk208_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk208_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk208) 146932807680000000000000 86608872000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk208_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk209 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 163158202368528600000000⟩, ⟨0, 163158129350564600000000⟩)
  | .score2 => (⟨0, 79766207976614962907964⟩, ⟨0, 79766172278954545582604⟩)
  | .score3 => (⟨8157906467528230000000, 0⟩, ⟨8157910118426430000000, 0⟩)
  | .score4 => (⟨90643378183023363073194, 0⟩, ⟨90643418748546830099154, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨79766172278954545582604, 0⟩, ⟨79766207976614962907964, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16315812935056460000000, 0⟩, ⟨16315820236852860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk209_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk171 compactSamplesD6Chunk171_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk209_ledger : (compactLinkedCheck geometryD6Chunk209 priceD6Chunk209_scores priceD6Chunk209 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk209) 146932807680000000000000 251410219200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk209_checked : compactChargeCheck geometryD6Chunk209 priceD6Chunk209 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk209_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk209_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk209) 146932807680000000000000 251410219200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk209_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk210 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 84717327798793800000000⟩, ⟨0, 84717316442858800000000⟩)
  | .score2 => (⟨0, 41417347643719274401812⟩, ⟨0, 41417342091930520729912⟩)
  | .score3 => (⟨9883686353551417047608, 0⟩, ⟨9883687678410424674708, 0⟩)
  | .score4 => (⟨43299948088560181983860, 0⟩, ⟨43299953892702907972110, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨41417342091930520729912, 0⟩, ⟨41417347643719274401812, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8471731644285880000000, 0⟩, ⟨8471732779879380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk210_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk172 compactSamplesD6Chunk172_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk210_ledger : (compactLinkedCheck geometryD6Chunk210 priceD6Chunk210_scores priceD6Chunk210 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk210) 146932807680000000000000 129913308000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk210_checked : compactChargeCheck geometryD6Chunk210 priceD6Chunk210 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk210_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk210_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk210) 146932807680000000000000 129913308000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk210_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk211 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 409131586488244270000000⟩, ⟨0, 409131491815552900000000⟩)
  | .score2 => (⟨0, 199973596169773870243524⟩, ⟨0, 199973549903849951435756⟩)
  | .score3 => (⟨61197934555206306328406, 0⟩, ⟨61197948687406059167552, 0⟩)
  | .score4 => (⟨200015572753146167352662, 0⟩, ⟨200015619035877213686446, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨199973549903849951435756, 0⟩, ⟨199973596169773870243524, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4071457187177794, 0⟩, ⟨4071458125962892, 0⟩)
  | .rough => (⟨40903693119184940000000, 0⟩, ⟨40903702582672260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk211_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk172 compactSamplesD6Chunk172_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk173 compactSamplesD6Chunk173_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk211_ledger : (compactLinkedCheck geometryD6Chunk211 priceD6Chunk211_scores priceD6Chunk211 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk211) 146932807680000000000000 621776131200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk211_checked : compactChargeCheck geometryD6Chunk211 priceD6Chunk211 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk211_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk211_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk211) 146932807680000000000000 621776131200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk211_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk212 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 55987652924293650000000⟩, ⟨0, 55987649047370040000000⟩)
  | .score2 => (⟨0, 26068317232109750417620⟩, ⟨0, 26068315426981846827952⟩)
  | .score3 => (⟨1777385506304924928984, 0⟩, ⟨1777385629381852621290, 0⟩)
  | .score4 => (⟨28438162235506041520216, 0⟩, ⟨28438164204736478443210, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨26068315426981846827952, 0⟩, ⟨26068317232109750417620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5332157052130480000000, 0⟩, ⟨5332157421361300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk212_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk173 compactSamplesD6Chunk173_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk212_ledger : (compactLinkedCheck geometryD6Chunk212 priceD6Chunk212_scores priceD6Chunk212 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk212) 146932807680000000000000 82252497600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk212_checked : compactChargeCheck geometryD6Chunk212 priceD6Chunk212 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk212_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk212_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk212) 146932807680000000000000 82252497600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk212_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk213 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 150718516346371680000000⟩, ⟨0, 150718462858561290000000⟩)
  | .score2 => (⟨0, 70175795763092432577984⟩, ⟨0, 70175770858722692648452⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨79745194679608126004622, 0⟩, ⟨79745222980028470254624, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨70175770858722692648452, 0⟩, ⟨70175795763092432577984, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14354139319862980000000, 0⟩, ⟨14354144413940160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk213_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk174 compactSamplesD6Chunk174_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk213_ledger : (compactLinkedCheck geometryD6Chunk213 priceD6Chunk213_scores priceD6Chunk213 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk213) 146932807680000000000000 222056553600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk213_checked : compactChargeCheck geometryD6Chunk213 priceD6Chunk213 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk213_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk213_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk213) 146932807680000000000000 222056553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk213_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk214 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 453409797867261060000000⟩, ⟨0, 453409764470402880000000⟩)
  | .score2 => (⟨0, 211111375983790425594728⟩, ⟨0, 211111360433935267900544⟩)
  | .score3 => (⟨42276781394760764422734, 0⟩, ⟨42276784511557146076398, 0⟩)
  | .score4 => (⟨211714753860790743199628, 0⟩, ⟨211714769453216556349176, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨211111360433935267900544, 0⟩, ⟨211111375983790425594728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4046659220628886, 0⟩, ⟨4046659519537262, 0⟩)
  | .rough => (⟨43181882330514560000000, 0⟩, ⟨43181885511167720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk214_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk174 compactSamplesD6Chunk174_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk175 compactSamplesD6Chunk175_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk214_ledger : (compactLinkedCheck geometryD6Chunk214 priceD6Chunk214_scores priceD6Chunk214 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk214) 146932807680000000000000 660724192800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk214_checked : compactChargeCheck geometryD6Chunk214 priceD6Chunk214 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk214_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk214_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk214) 146932807680000000000000 660724192800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk214_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk215 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 332024033748353340000000⟩, ⟨0, 332023984049815560000000⟩)
  | .score2 => (⟨0, 393509838033235403597232⟩, ⟨0, 393509779131283844515488⟩)
  | .score3 => (⟨326641217261317925006148, 0⟩, ⟨326641269937654168388222, 0⟩)
  | .score4 => (⟨720948715811939310621024, 0⟩, ⟨720948824664492678409282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨393509779131283844515488, 0⟩, ⟨393509838033235403597232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110674661349938520000000, 0⟩, ⟨110674677916117780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk215_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk175 compactSamplesD6Chunk175_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk176 compactSamplesD6Chunk176_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk176 compactSamplesD6Chunk176_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk177 compactSamplesD6Chunk177_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk177 compactSamplesD6Chunk177_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk215_ledger : (compactLinkedCheck geometryD6Chunk215 priceD6Chunk215_scores priceD6Chunk215 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk215) 146932807680000000000000 1435419909900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk215_checked : compactChargeCheck geometryD6Chunk215 priceD6Chunk215 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk215_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk215_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk215) 146932807680000000000000 1435419909900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk215_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk216 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 240547347308857080000000⟩, ⟨0, 240547266621482880000000⟩)
  | .score2 => (⟨0, 285093059710778316588384⟩, ⟨0, 285092964081328862836224⟩)
  | .score3 => (⟨433397198907029759283904, 0⟩, ⟨433397326057127989704764, 0⟩)
  | .score4 => (⟨571115449971399412900932, 0⟩, ⟨571115637021899662780288, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨285092964081328862836224, 0⟩, ⟨285093059710778316588384, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80182422207160960000000, 0⟩, ⟨80182449102952360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk216_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk178 compactSamplesD6Chunk178_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk178 compactSamplesD6Chunk178_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk179 compactSamplesD6Chunk179_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk179 compactSamplesD6Chunk179_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk180 compactSamplesD6Chunk180_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk216_ledger : (compactLinkedCheck geometryD6Chunk216 priceD6Chunk216_scores priceD6Chunk216 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk216) 146932807680000000000000 1060962542100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk216_checked : compactChargeCheck geometryD6Chunk216 priceD6Chunk216 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk216_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk216_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk216) 146932807680000000000000 1060962542100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk216_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk217 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 386123279153173440000000⟩, ⟨0, 386123231645045220000000⟩)
  | .score2 => (⟨0, 184957557203900276502762⟩, ⟨0, 184957536824592788833446⟩)
  | .score3 => (⟨202028201282804071831826, 0⟩, ⟨202028229794926368227552, 0⟩)
  | .score4 => (⟨797833288798654932140754, 0⟩, ⟨797833387900236510185876, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨184957536824592788833446, 0⟩, ⟨184957557203900276502762, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128707743881681740000000, 0⟩, ⟨128707759717724480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk217_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk180 compactSamplesD6Chunk180_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk181 compactSamplesD6Chunk181_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk181 compactSamplesD6Chunk181_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk182 compactSamplesD6Chunk182_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk182 compactSamplesD6Chunk182_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk217_ledger : (compactLinkedCheck geometryD6Chunk217 priceD6Chunk217_scores priceD6Chunk217 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk217) 146932807680000000000000 1622648593800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk217_checked : compactChargeCheck geometryD6Chunk217 priceD6Chunk217 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk217_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk217_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk217) 146932807680000000000000 1622648593800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk217_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk218 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 684361357943806320000000⟩, ⟨0, 684361225473983120000000⟩)
  | .score2 => (⟨0, 608321009356768878455952⟩, ⟨0, 608320891605853191960432⟩)
  | .score3 => (⟨583965620313863463150422, 0⟩, ⟨583965733952640231404842, 0⟩)
  | .score4 => (⟨1176534130427109062613818, 0⟩, ⟨1176534358314783241485262, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨608320891605853191960432, 0⟩, ⟨608321009356768878455952, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨171090306368495780000000, 0⟩, ⟨171090339485951580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk218_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk183 compactSamplesD6Chunk183_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk183 compactSamplesD6Chunk183_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk184 compactSamplesD6Chunk184_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk184 compactSamplesD6Chunk184_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk185 compactSamplesD6Chunk185_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk218_ledger : (compactLinkedCheck geometryD6Chunk218 priceD6Chunk218_scores priceD6Chunk218 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk218) 146932807680000000000000 2246744206800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk218_checked : compactChargeCheck geometryD6Chunk218 priceD6Chunk218 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk218_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk218_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk218) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk218_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk219 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1156372269458327160000000⟩, ⟨0, 1156371689335198960000000⟩)
  | .score2 => (⟨0, 799526818851346750275822⟩, ⟨0, 799526424132959423450742⟩)
  | .score3 => (⟨758054136090368643773992, 0⟩, ⟨758054508612084624068402, 0⟩)
  | .score4 => (⟨1728135168074239723699108, 0⟩, ⟨1728136021515641922964226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨799526424132959423450742, 0⟩, ⟨799526818851346750275822, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248554285362260080000000, 0⟩, ⟨248554407759315980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk219_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk185 compactSamplesD6Chunk185_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk186 compactSamplesD6Chunk186_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk186 compactSamplesD6Chunk186_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk187 compactSamplesD6Chunk187_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk219_ledger : (compactLinkedCheck geometryD6Chunk219 priceD6Chunk219_scores priceD6Chunk219 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk219) 146932807680000000000000 3265847553600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk219_checked : compactChargeCheck geometryD6Chunk219 priceD6Chunk219 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk219_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk219_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk219) 146932807680000000000000 3265847553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk219_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk220 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 947952222372337120000000⟩, ⟨0, 947951692680926220000000⟩)
  | .score2 => (⟨0, 459248789168737687204320⟩, ⟨0, 459248510742523650486210⟩)
  | .score3 => (⟨300365693795542023572560, 0⟩, ⟨300365882936825944126470, 0⟩)
  | .score4 => (⟨1179470150144813485199948, 0⟩, ⟨1179470842355017105592298, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨459248510742523650486210, 0⟩, ⟨459248789168737687204320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨172265334164274400000000, 0⟩, ⟨172265435958735300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk220_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk187 compactSamplesD6Chunk187_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk188 compactSamplesD6Chunk188_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk188 compactSamplesD6Chunk188_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk189 compactSamplesD6Chunk189_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk189 compactSamplesD6Chunk189_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk220_ledger : (compactLinkedCheck geometryD6Chunk220 priceD6Chunk220_scores priceD6Chunk220 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk220) 146932807680000000000000 2246744206800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk220_checked : compactChargeCheck geometryD6Chunk220 priceD6Chunk220 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk220_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk220_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk220) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk220_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk221 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 220371884718752480000000⟩, ⟨0, 220371873500088100000000⟩)
  | .score2 => (⟨0, 90947086450376218134464⟩, ⟨0, 90947081820453301571080⟩)
  | .score3 => (⟨62963386132257357140340, 0⟩, ⟨62963389337589716607072, 0⟩)
  | .score4 => (⟨102502888604167357051770, 0⟩, ⟨102502893822371871840816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90947081820453301571080, 0⟩, ⟨90947086450376218134464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31481696214298300000000, 0⟩, ⟨31481697816964640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk221_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk190 compactSamplesD6Chunk190_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk221_ledger : (compactLinkedCheck geometryD6Chunk221 priceD6Chunk221_scores priceD6Chunk221 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk221) 146932807680000000000000 440492810850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk221_checked : compactChargeCheck geometryD6Chunk221 priceD6Chunk221 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk221_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk221_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk221) 146932807680000000000000 440492810850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk221_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk222 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 902272028872943540000000⟩, ⟨0, 902271816383284620000000⟩)
  | .score2 => (⟨0, 372366068005412652600872⟩, ⟨0, 372365980311306826569816⟩)
  | .score3 => (⟨257791921758886566191868, 0⟩, ⟨257791982470211615058756, 0⟩)
  | .score4 => (⟨372417242240074774040298, 0⟩, ⟨372417329946253048264566, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨372365980311306826569816, 0⟩, ⟨372366068005412652600872, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128895973769040660000000, 0⟩, ⟨128896004124706220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk222_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk190 compactSamplesD6Chunk190_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk222_ledger : (compactLinkedCheck geometryD6Chunk222 priceD6Chunk222_scores priceD6Chunk222 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk222) 146932807680000000000000 1771495143750) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk222_checked : compactChargeCheck geometryD6Chunk222 priceD6Chunk222 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk222_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk222_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk222) 146932807680000000000000 1771495143750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk222_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk223 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 562111539845006620000000⟩, ⟨0, 562111500719870920000000⟩)
  | .score2 => (⟨0, 249827245757841510935268⟩, ⟨0, 249827228368899639135288⟩)
  | .score3 => (⟨240904912819616088003688, 0⟩, ⟨240904929587530270142668, 0⟩)
  | .score4 => (⟨258759768538861783549168, 0⟩, ⟨258759786527274949636558, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249827228368899639135288, 0⟩, ⟨249827245757841510935268, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80301642959981560000000, 0⟩, ⟨80301648549286660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk223_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk191 compactSamplesD6Chunk191_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk191 compactSamplesD6Chunk191_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk223_ledger : (compactLinkedCheck geometryD6Chunk223 priceD6Chunk223_scores priceD6Chunk223 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk223) 146932807680000000000000 1123372103400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk223_checked : compactChargeCheck geometryD6Chunk223 priceD6Chunk223 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk223_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk223_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk223) 146932807680000000000000 1123372103400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk223_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk224 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 277913387865828820000000⟩, ⟨0, 277913160945952560000000⟩)
  | .score2 => (⟨0, 132339655571654130318320⟩, ⟨0, 132339547514613419818560⟩)
  | .score3 => (⟨158807512600168292972784, 0⟩, ⟨158807642268662529547748, 0⟩)
  | .score4 => (⟨137786991193499269646964, 0⟩, ⟨137787103113926912882630, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨132339547514613419818560, 0⟩, ⟨132339655571654130318320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39701880135136080000000, 0⟩, ⟨39701912552261260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk224_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk192 compactSamplesD6Chunk192_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk192 compactSamplesD6Chunk192_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk224_ledger : (compactLinkedCheck geometryD6Chunk224 priceD6Chunk224_scores priceD6Chunk224 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk224) 146932807680000000000000 561686051700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk224_checked : compactChargeCheck geometryD6Chunk224 priceD6Chunk224 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk224_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk224_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk224) 146932807680000000000000 561686051700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk224_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk225 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 684456531193635690000000⟩, ⟨0, 684456344208547330000000⟩)
  | .score2 => (⟨0, 309588460335119978913288⟩, ⟨0, 309588371074184028173284⟩)
  | .score3 => (⟨333148813333544984232828, 0⟩, ⟨333148923512391558711360, 0⟩)
  | .score4 => (⟨335255705209810093877874, 0⟩, ⟨335255799968762884555920, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨309588371074184028173284, 0⟩, ⟨309588460335119978913288, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨93885763828835860000000, 0⟩, ⟨93885789956443200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk225_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk193 compactSamplesD6Chunk193_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk193 compactSamplesD6Chunk193_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk194 compactSamplesD6Chunk194_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk225_ledger : (compactLinkedCheck geometryD6Chunk225 priceD6Chunk225_scores priceD6Chunk225 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk225) 146932807680000000000000 1331981547300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk225_checked : compactChargeCheck geometryD6Chunk225 priceD6Chunk225 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk225_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk225_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk225) 146932807680000000000000 1331981547300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk225_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk226 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 992126110409271600000000⟩, ⟨0, 992125953277202250000000⟩)
  | .score2 => (⟨0, 417549744350390910988484⟩, ⟨0, 417549678616870590841404⟩)
  | .score3 => (⟨357714515467187782607940, 0⟩, ⟨357714570332309222419424, 0⟩)
  | .score4 => (⟨431613091731113610877818, 0⟩, ⟨431613158989716743357088, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨417549678616870590841404, 0⟩, ⟨417549744350390910988484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132283460436960300000000, 0⟩, ⟨132283481387902880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk226_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk194 compactSamplesD6Chunk194_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk195 compactSamplesD6Chunk195_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk226_ledger : (compactLinkedCheck geometryD6Chunk226 priceD6Chunk226_scores priceD6Chunk226 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk226) 146932807680000000000000 1861596459000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk226_checked : compactChargeCheck geometryD6Chunk226 priceD6Chunk226 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk226_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk226_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk226) 146932807680000000000000 1861596459000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk226_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk227 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 462791038183500900000000⟩, ⟨0, 462790518169522950000000⟩)
  | .score2 => (⟨0, 207842765108652353470104⟩, ⟨0, 207842529833234585107116⟩)
  | .score3 => (⟨225679615252026405479388, 0⟩, ⟨225679876637044188439976, 0⟩)
  | .score4 => (⟨214861349773256126522946, 0⟩, ⟨214861595996710410671116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207842529833234585107116, 0⟩, ⟨207842765108652353470104, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨61705402422603060000000, 0⟩, ⟨61705471757800120000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk227_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk195 compactSamplesD6Chunk195_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk196 compactSamplesD6Chunk196_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk227_ledger : (compactLinkedCheck geometryD6Chunk227 priceD6Chunk227_scores priceD6Chunk227 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk227) 146932807680000000000000 878192355600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk227_checked : compactChargeCheck geometryD6Chunk227 priceD6Chunk227 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk227_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk227_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk227) 146932807680000000000000 878192355600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk227_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk228 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 514899217255308740000000⟩, ⟨0, 514899136894211320000000⟩)
  | .score2 => (⟨0, 244080262105691295424344⟩, ⟨0, 244080224009583379705808⟩)
  | .score3 => (⟨308861024491841015521944, 0⟩, ⟨308861072704615552588100, 0⟩)
  | .score4 => (⟨249434597602389373946908, 0⟩, ⟨249434636532603295852634, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨244080224009583379705808, 0⟩, ⟨244080262105691295424344, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68650312922390280000000, 0⟩, ⟨68650323637059500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk228_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk196 compactSamplesD6Chunk196_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk197 compactSamplesD6Chunk197_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk228_ledger : (compactLinkedCheck geometryD6Chunk228 priceD6Chunk228_scores priceD6Chunk228 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk228) 146932807680000000000000 984041832600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk228_checked : compactChargeCheck geometryD6Chunk228 priceD6Chunk228 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk228_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk228_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk228) 146932807680000000000000 984041832600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk228_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk229 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 789391939312353280000000⟩, ⟨0, 789391540679709120000000⟩)
  | .score2 => (⟨0, 328913176481490647941120⟩, ⟨0, 328913010384622020048480⟩)
  | .score3 => (⟨296021808020102403007272, 0⟩, ⟨296021957507333997191168, 0⟩)
  | .score4 => (⟨370223004458730925379940, 0⟩, ⟨370223191416618856591360, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨328913010384622020048480, 0⟩, ⟨328913176481490647941120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨98673942584963640000000, 0⟩, ⟨98673992414044160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk229_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk197 compactSamplesD6Chunk197_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk229_ledger : (compactLinkedCheck geometryD6Chunk229 priceD6Chunk229_scores priceD6Chunk229 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk229) 146932807680000000000000 1416601928700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk229_checked : compactChargeCheck geometryD6Chunk229 priceD6Chunk229 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk229_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk229_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk229) 146932807680000000000000 1416601928700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk229_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk230 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 465558204865001120000000⟩, ⟨0, 465557540695131520000000⟩)
  | .score2 => (⟨0, 193987339495474331864584⟩, ⟨0, 193987062757857497982148⟩)
  | .score3 => (⟨174605808899052742621712, 0⟩, ⟨174606057964005618374972, 0⟩)
  | .score4 => (⟨197020841207252152537192, 0⟩, ⟨197021122261217306859234, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨193987062757857497982148, 0⟩, ⟨193987339495474331864584, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58194692586891440000000, 0⟩, ⟨58194775608125140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk230_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk198 compactSamplesD6Chunk198_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk198 compactSamplesD6Chunk198_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk230_ledger : (compactLinkedCheck geometryD6Chunk230 priceD6Chunk230_scores priceD6Chunk230 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk230) 146932807680000000000000 829823413500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk230_checked : compactChargeCheck geometryD6Chunk230 priceD6Chunk230 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk230_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk230_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk230) 146932807680000000000000 829823413500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk230_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk231 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 356977957046050240000000⟩, ⟨0, 356977841303071040000000⟩)
  | .score2 => (⟨0, 158656809310312940530376⟩, ⟨0, 158656757869008463646296⟩)
  | .score3 => (⟨178488911727089487423224, 0⟩, ⟨178488969598576193848744, 0⟩)
  | .score4 => (⟨178488889415974405981284, 0⟩, ⟨178488947287453878470604, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨158656757869008463646296, 0⟩, ⟨158656809310312940530376, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44622230162883880000000, 0⟩, ⟨44622244630756280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk231_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk199 compactSamplesD6Chunk199_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk231_ledger : (compactLinkedCheck geometryD6Chunk231 priceD6Chunk231_scores priceD6Chunk231 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk231) 146932807680000000000000 647386757100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk231_checked : compactChargeCheck geometryD6Chunk231 priceD6Chunk231 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk231_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk231_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk231) 146932807680000000000000 647386757100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk231_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk232 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 945367382575582410000000⟩, ⟨0, 945367239450650930000000⟩)
  | .score2 => (⟨0, 418621556986304507206360⟩, ⟨0, 418621493546722862444972⟩)
  | .score3 => (⟨467480816370401000524668, 0⟩, ⟨467480887354135632046840, 0⟩)
  | .score4 => (⟨430322508018551525109762, 0⟩, ⟨430322573128820846154192, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨418621493546722862444972, 0⟩, ⟨418621556986304507206360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨117737339947376660000000, 0⟩, ⟨117737357789765800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk232_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk199 compactSamplesD6Chunk199_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk200 compactSamplesD6Chunk200_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk200 compactSamplesD6Chunk200_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk232_ledger : (compactLinkedCheck geometryD6Chunk232 priceD6Chunk232_scores priceD6Chunk232 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk232) 146932807680000000000000 1703307341700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk232_checked : compactChargeCheck geometryD6Chunk232 priceD6Chunk232 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk232_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk232_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk232) 146932807680000000000000 1703307341700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk232_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk233 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 299443739820010740000000⟩, ⟨0, 299443581718798470000000⟩)
  | .score2 => (⟨0, 125257464327146638900248⟩, ⟨0, 125257398193331425760244⟩)
  | .score3 => (⟨123300291309068035440036, 0⟩, ⟨123300356409563485411512, 0⟩)
  | .score4 => (⟨140914602031139609040126, 0⟩, ⟨140914676431697068940292, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨125257398193331425760244, 0⟩, ⟨125257464327146638900248, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35228656672799820000000, 0⟩, ⟨35228675272942440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk233_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk201 compactSamplesD6Chunk201_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk233_ledger : (compactLinkedCheck geometryD6Chunk233 priceD6Chunk233_scores priceD6Chunk233 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk233) 146932807680000000000000 524920613400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk233_checked : compactChargeCheck geometryD6Chunk233 priceD6Chunk233 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk233_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk233_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk233) 146932807680000000000000 524920613400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk233_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_misc : geometryD6Chunk234Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_vertices01 : sliceAll geometryD6Chunk234Packet.geometry.vertices (geometryD6Chunk234Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_vertices02 : sliceAll geometryD6Chunk234Packet.geometry.vertices (geometryD6Chunk234Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_vertices03 : sliceAll geometryD6Chunk234Packet.geometry.vertices (geometryD6Chunk234Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_vertices_all : sliceLedger geometryD6Chunk234Packet.geometry.vertices (geometryD6Chunk234Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk234_vertices01, geometryD6Chunk234_vertices02, geometryD6Chunk234_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes01 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes02 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes03 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes04 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes05 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes06 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes07 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes08 : sliceAll geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_planes_all : sliceLedger geometryD6Chunk234Packet.geometry.planes (fun G => G.check geometryD6Chunk234Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk234_planes01, geometryD6Chunk234_planes02, geometryD6Chunk234_planes03, geometryD6Chunk234_planes04, geometryD6Chunk234_planes05, geometryD6Chunk234_planes06, geometryD6Chunk234_planes07, geometryD6Chunk234_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs01 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs02 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs03 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs04 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs05 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs06 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs07 : sliceAll (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 30 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_pairs_all : sliceLedger (List.range geometryD6Chunk234Packet.geometry.faces.length) geometryD6Chunk234Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk234_pairs01, geometryD6Chunk234_pairs02, geometryD6Chunk234_pairs03, geometryD6Chunk234_pairs04, geometryD6Chunk234_pairs05, geometryD6Chunk234_pairs06, geometryD6Chunk234_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows01 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows02 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows03 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows04 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows05 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows06 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows07 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows08 : sliceAll (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_rows_all : sliceLedger (List.finRange geometryD6Chunk234Packet.masses.length) (geometryD6Chunk234Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk234_rows01, geometryD6Chunk234_rows02, geometryD6Chunk234_rows03, geometryD6Chunk234_rows04, geometryD6Chunk234_rows05, geometryD6Chunk234_rows06, geometryD6Chunk234_rows07, geometryD6Chunk234_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_misc : geometryD6Chunk235Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_vertices01 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_vertices02 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_vertices03 : sliceAll geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_vertices_all : sliceLedger geometryD6Chunk235Packet.geometry.vertices (geometryD6Chunk235Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_vertices01, geometryD6Chunk235_vertices02, geometryD6Chunk235_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes01 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes02 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes03 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes04 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes05 : sliceAll geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_planes_all : sliceLedger geometryD6Chunk235Packet.geometry.planes (fun G => G.check geometryD6Chunk235Packet.geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_planes01, geometryD6Chunk235_planes02, geometryD6Chunk235_planes03, geometryD6Chunk235_planes04, geometryD6Chunk235_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs01 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs02 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs03 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs04 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs05 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs06 : sliceAll (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_pairs_all : sliceLedger (List.range geometryD6Chunk235Packet.geometry.faces.length) geometryD6Chunk235Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_pairs01, geometryD6Chunk235_pairs02, geometryD6Chunk235_pairs03, geometryD6Chunk235_pairs04, geometryD6Chunk235_pairs05, geometryD6Chunk235_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows01 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows02 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows03 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows04 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows05 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows06 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows07 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows08 : sliceAll (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_rows_all : sliceLedger (List.finRange geometryD6Chunk235Packet.masses.length) (geometryD6Chunk235Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk235_rows01, geometryD6Chunk235_rows02, geometryD6Chunk235_rows03, geometryD6Chunk235_rows04, geometryD6Chunk235_rows05, geometryD6Chunk235_rows06, geometryD6Chunk235_rows07, geometryD6Chunk235_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk236 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1251484684296982080000000⟩, ⟨0, 1251484559120748320000000⟩)
  | .score2 => (⟨0, 486688283233280882439048⟩, ⟨0, 486688234553654935210692⟩)
  | .score3 => (⟨312871108493073101981292, 0⟩, ⟨312871139787128412575448, 0⟩)
  | .score4 => (⟨548145184025980314138658, 0⟩, ⟨548145238852665301974852, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨486688234553654935210692, 0⟩, ⟨486688283233280882439048, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨156435569890093540000000, 0⟩, ⟨156435585537122760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk236_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk202 compactSamplesD6Chunk202_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk203 compactSamplesD6Chunk203_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk203 compactSamplesD6Chunk203_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk236_ledger : (compactLinkedCheck geometryD6Chunk236 priceD6Chunk236_scores priceD6Chunk236 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk236) 146932807680000000000000 2246744206800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk236_checked : compactChargeCheck geometryD6Chunk236 priceD6Chunk236 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk236_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk236_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk236) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk236_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk237 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6722392981946220320000000⟩, ⟨0, 6722387640536887680000000⟩)
  | .score2 => (⟨0, 2614262835698013638813892⟩, ⟨0, 2614260758484148565343408⟩)
  | .score3 => (⟨1680596742074530906577808, 0⟩, ⟨1680598077426730531344492, 0⟩)
  | .score4 => (⟨2944378644915058136155992, 0⟩, ⟨2944380984430779892295458, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2614260758484148565343408, 0⟩, ⟨2614262835698013638813892, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨840298455067110960000000, 0⟩, ⟨840299122743277540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk237_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk204 compactSamplesD6Chunk204_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk237_ledger : (compactLinkedCheck geometryD6Chunk237 priceD6Chunk237_scores priceD6Chunk237 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk237) 146932807680000000000000 11980547087400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk237_checked : compactChargeCheck geometryD6Chunk237 priceD6Chunk237 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk237_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk237_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk237) 146932807680000000000000 11980547087400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk237_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk238 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1090135285184367680000000⟩, ⟨0, 1090134985123959680000000⟩)
  | .score2 => (⟨0, 438247059807284042062172⟩, ⟨0, 438246942018297684072292⟩)
  | .score3 => (⟨336909544555159511901008, 0⟩, ⟨336909624515200410390808, 0⟩)
  | .score4 => (⟨467080897934487439808184, 0⟩, ⟨467081018646539971437644, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨438246942018297684072292, 0⟩, ⟨438247059807284042062172, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨136266873140494960000000, 0⟩, ⟨136266910648045960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk238_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk204 compactSamplesD6Chunk204_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk205 compactSamplesD6Chunk205_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk205 compactSamplesD6Chunk205_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk238_ledger : (compactLinkedCheck geometryD6Chunk238 priceD6Chunk238_scores priceD6Chunk238 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk238) 146932807680000000000000 1950279041700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk238_checked : compactChargeCheck geometryD6Chunk238 priceD6Chunk238 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk238_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk238_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk238) 146932807680000000000000 1950279041700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk238_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk239 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3263596668574566880000000⟩, ⟨0, 3263595317558105760000000⟩)
  | .score2 => (⟨0, 1359831401306624770905520⟩, ⟨0, 1359830838383324473649040⟩)
  | .score3 => (⟨1223848162494406721047356, 0⟩, ⟨1223848669125545865635828, 0⟩)
  | .score4 => (⟨1530619472769409137846870, 0⟩, ⟨1530620106393342931675810, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1359830838383324473649040, 0⟩, ⟨1359831401306624770905520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨407949414694763220000000, 0⟩, ⟨407949583571820860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk239_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk206 compactSamplesD6Chunk206_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk206 compactSamplesD6Chunk206_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk239_ledger : (compactLinkedCheck geometryD6Chunk239 priceD6Chunk239_scores priceD6Chunk239 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk239) 146932807680000000000000 5896659201750) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk239_checked : compactChargeCheck geometryD6Chunk239 priceD6Chunk239 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk239_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk239_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk239) 146932807680000000000000 5896659201750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk239_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk240 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 689772816876238400000000⟩, ⟨0, 689772621254859680000000⟩)
  | .score2 => (⟨0, 298705490173387183915208⟩, ⟨0, 298705406444220471729724⟩)
  | .score3 => (⟨309515902286971668628508, 0⟩, ⟨309515985636296618094040, 0⟩)
  | .score4 => (⟨323144693384409891502242, 0⟩, ⟨323144782305938957615156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨298705406444220471729724, 0⟩, ⟨298705490173387183915208, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86221577656857460000000, 0⟩, ⟨86221602109529800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk240_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk207 compactSamplesD6Chunk207_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk207 compactSamplesD6Chunk207_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk208 compactSamplesD6Chunk208_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk240_ledger : (compactLinkedCheck geometryD6Chunk240 priceD6Chunk240_scores priceD6Chunk240 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk240) 146932807680000000000000 1255982546700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk240_checked : compactChargeCheck geometryD6Chunk240 priceD6Chunk240 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk240_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk240_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk240) 146932807680000000000000 1255982546700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk240_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk241 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2817450652690911360000000⟩, ⟨0, 2817449547131109600000000⟩)
  | .score2 => (⟨0, 1252199812683488898484464⟩, ⟨0, 1252199321323764336117540⟩)
  | .score3 => (⟨1408724703129316121722260, 0⟩, ⟨1408725255909189362727216, 0⟩)
  | .score4 => (⟨1408724527038719426027910, 0⟩, ⟨1408725079818523569545256, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1252199321323764336117540, 0⟩, ⟨1252199812683488898484464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨352181193391388700000000, 0⟩, ⟨352181331586363920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk241_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk208 compactSamplesD6Chunk208_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk209 compactSamplesD6Chunk209_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk241_ledger : (compactLinkedCheck geometryD6Chunk241 priceD6Chunk241_scores priceD6Chunk241 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk241) 146932807680000000000000 5169125226150) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk241_checked : compactChargeCheck geometryD6Chunk241 priceD6Chunk241 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk241_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk241_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk241) 146932807680000000000000 5169125226150 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk241_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk242 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1307606212117540390000000⟩, ⟨0, 1307606009952822160000000⟩)
  | .score2 => (⟨0, 569760857912029048566836⟩, ⟨0, 569760768765626081389808⟩)
  | .score3 => (⟨608926343823968059628304, 0⟩, ⟨608926442132161135325784, 0⟩)
  | .score4 => (⟨591090339466183487019208, 0⟩, ⟨591090431110752709388116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨569760768765626081389808, 0⟩, ⟨569760857912029048566836, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨161848014501858480000000, 0⟩, ⟨161848039673371080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk242_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk209 compactSamplesD6Chunk209_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk210 compactSamplesD6Chunk210_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk242_ledger : (compactLinkedCheck geometryD6Chunk242 priceD6Chunk242_scores priceD6Chunk242 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk242) 146932807680000000000000 2357973890100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk242_checked : compactChargeCheck geometryD6Chunk242 priceD6Chunk242 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk242_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk242_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk242) 146932807680000000000000 2357973890100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk242_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk243 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2728164947449495640000000⟩, ⟨0, 2728164426275173110000000⟩)
  | .score2 => (⟨0, 1069868178895496729490880⟩, ⟨0, 1069867974513491215659120⟩)
  | .score3 => (⟨802401237653535002348868, 0⟩, ⟨802401390940088189423632, 0⟩)
  | .score4 => (⟨1204238577961343055101610, 0⟩, ⟨1204238808012808791129640, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1069867974513491215659120, 0⟩, ⟨1069868178895496729490880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨320960520738255660000000, 0⟩, ⟨320960582052881840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk243_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk210 compactSamplesD6Chunk210_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk211 compactSamplesD6Chunk211_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk243_ledger : (compactLinkedCheck geometryD6Chunk243 priceD6Chunk243_scores priceD6Chunk243 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk243) 146932807680000000000000 4679441639100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk243_checked : compactChargeCheck geometryD6Chunk243 priceD6Chunk243 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk243_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk243_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk243) 146932807680000000000000 4679441639100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk243_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk244 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4277348366985323470000000⟩, ⟨0, 4277347461400503030000000⟩)
  | .score2 => (⟨0, 1677390845508226147400240⟩, ⟨0, 1677390490377066066587760⟩)
  | .score3 => (⟨1258043270356678269988164, 0⟩, ⟨1258043536705133562110036, 0⟩)
  | .score4 => (⟨1888063188110773442383530, 0⟩, ⟨1888063587844809223717970, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1677390490377066066587760, 0⟩, ⟨1677390845508226147400240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨503217348400059180000000, 0⟩, ⟨503217454939449820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk244_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk211 compactSamplesD6Chunk211_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk244_ledger : (compactLinkedCheck geometryD6Chunk244 priceD6Chunk244_scores priceD6Chunk244 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk244) 146932807680000000000000 7285746771000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk244_checked : compactChargeCheck geometryD6Chunk244 priceD6Chunk244 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk244_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk244_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk244) 146932807680000000000000 7285746771000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk244_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk245 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2207711931530974210000000⟩, ⟨0, 2207711254963865470000000⟩)
  | .score2 => (⟨0, 922047250195457725997732⟩, ⟨0, 922046967299998647240424⟩)
  | .score3 => (⟨902578686137179094379636, 0⟩, ⟨902578964215584015153548, 0⟩)
  | .score4 => (⟨1034940334323310487388486, 0⟩, ⟨1034940652395495926735498, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨922046967299998647240424, 0⟩, ⟨922047250195457725997732, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨259730735878101820000000, 0⟩, ⟨259730815474232260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk245_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk212 compactSamplesD6Chunk212_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk212 compactSamplesD6Chunk212_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk213 compactSamplesD6Chunk213_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk245_ledger : (compactLinkedCheck geometryD6Chunk245 priceD6Chunk245_scores priceD6Chunk245 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk245) 146932807680000000000000 3837286828800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk245_checked : compactChargeCheck geometryD6Chunk245 priceD6Chunk245 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk245_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk245_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk245) 146932807680000000000000 3837286828800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk245_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk246 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 107369947281207920000000⟩, ⟨0, 107369934805441040000000⟩)
  | .score2 => (⟨0, 44912902001114988356384⟩, ⟨0, 44912896782495537955808⟩)
  | .score3 => (⟨44211147099418432813152, 0⟩, ⟨44211152236498619265696, 0⟩)
  | .score4 => (⟨50527019301507034846032, 0⟩, ⟨50527025172455127429936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨44912896782495537955808, 0⟩, ⟨44912902001114988356384, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12631757035934240000000, 0⟩, ⟨12631758503671520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk246_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk213 compactSamplesD6Chunk213_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk246_ledger : (compactLinkedCheck geometryD6Chunk246 priceD6Chunk246_scores priceD6Chunk246 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk246) 146932807680000000000000 187228683900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk246_checked : compactChargeCheck geometryD6Chunk246 priceD6Chunk246 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk246_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk246_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk246) 146932807680000000000000 187228683900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk246_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk247 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4547986952850251130000000⟩, ⟨0, 4547985559733467430000000⟩)
  | .score2 => (⟨0, 1902425189617872044273676⟩, ⟨0, 1902424606876433058976436⟩)
  | .score3 => (⟨1872699829349414595094884, 0⟩, ⟨1872700402985704515876444, 0⟩)
  | .score4 => (⟨2140228124158115047832094, 0⟩, ⟨2140228779742369120567554, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1902424606876433058976436, 0⟩, ⟨1902425189617872044273676, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨535057124674525580000000, 0⟩, ⟨535057288570617780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk247_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk214 compactSamplesD6Chunk214_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk247_ledger : (compactLinkedCheck geometryD6Chunk247 priceD6Chunk247_scores priceD6Chunk247 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk247) 146932807680000000000000 7872844150800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk247_checked : compactChargeCheck geometryD6Chunk247 priceD6Chunk247 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk247_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk247_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk247) 146932807680000000000000 7872844150800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk247_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk248 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1188811738846007030000000⟩, ⟨0, 1188811423200429270000000⟩)
  | .score2 => (⟨0, 493240917451011817325260⟩, ⟨0, 493240785890071539397308⟩)
  | .score3 => (⟨475876836096166825976652, 0⟩, ⟨475876964468924385670940, 0⟩)
  | .score4 => (⟨511112492341833474001134, 0⟩, ⟨511112627611259323355046, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨493240785890071539397308, 0⟩, ⟨493240917451011817325260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨138724023920116740000000, 0⟩, ⟨138724060921645300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk248_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk214 compactSamplesD6Chunk214_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk215 compactSamplesD6Chunk215_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk248_ledger : (compactLinkedCheck geometryD6Chunk248 priceD6Chunk248_scores priceD6Chunk248 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk248) 146932807680000000000000 2043632482650) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk248_checked : compactChargeCheck geometryD6Chunk248 priceD6Chunk248 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk248_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk248_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk248) 146932807680000000000000 2043632482650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk248_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_misc : geometryD6Chunk249Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_vertices01 : sliceAll geometryD6Chunk249Packet.geometry.vertices (geometryD6Chunk249Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_vertices02 : sliceAll geometryD6Chunk249Packet.geometry.vertices (geometryD6Chunk249Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_vertices03 : sliceAll geometryD6Chunk249Packet.geometry.vertices (geometryD6Chunk249Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_vertices_all : sliceLedger geometryD6Chunk249Packet.geometry.vertices (geometryD6Chunk249Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk249_vertices01, geometryD6Chunk249_vertices02, geometryD6Chunk249_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes01 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes02 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes03 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes04 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes05 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes06 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes07 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes08 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes09 : sliceAll geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_planes_all : sliceLedger geometryD6Chunk249Packet.geometry.planes (fun G => G.check geometryD6Chunk249Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk249_planes01, geometryD6Chunk249_planes02, geometryD6Chunk249_planes03, geometryD6Chunk249_planes04, geometryD6Chunk249_planes05, geometryD6Chunk249_planes06, geometryD6Chunk249_planes07, geometryD6Chunk249_planes08, geometryD6Chunk249_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs01 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs02 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs03 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs04 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs05 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs06 : sliceAll (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_pairs_all : sliceLedger (List.range geometryD6Chunk249Packet.geometry.faces.length) geometryD6Chunk249Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk249_pairs01, geometryD6Chunk249_pairs02, geometryD6Chunk249_pairs03, geometryD6Chunk249_pairs04, geometryD6Chunk249_pairs05, geometryD6Chunk249_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows01 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows02 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows03 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows04 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows05 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows06 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows07 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows08 : sliceAll (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_rows_all : sliceLedger (List.finRange geometryD6Chunk249Packet.masses.length) (geometryD6Chunk249Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk249_rows01, geometryD6Chunk249_rows02, geometryD6Chunk249_rows03, geometryD6Chunk249_rows04, geometryD6Chunk249_rows05, geometryD6Chunk249_rows06, geometryD6Chunk249_rows07, geometryD6Chunk249_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_misc : geometryD6Chunk250Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_vertices01 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_vertices02 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_vertices03 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_vertices_all : sliceLedger geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_vertices01, geometryD6Chunk250_vertices02, geometryD6Chunk250_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes01 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes02 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes03 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes04 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes05 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes06 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes07 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes08 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_planes_all : sliceLedger geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_planes01, geometryD6Chunk250_planes02, geometryD6Chunk250_planes03, geometryD6Chunk250_planes04, geometryD6Chunk250_planes05, geometryD6Chunk250_planes06, geometryD6Chunk250_planes07, geometryD6Chunk250_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs01 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs02 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs03 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs04 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs05 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs06 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_pairs_all : sliceLedger (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_pairs01, geometryD6Chunk250_pairs02, geometryD6Chunk250_pairs03, geometryD6Chunk250_pairs04, geometryD6Chunk250_pairs05, geometryD6Chunk250_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows01 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows02 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows03 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows04 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows05 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows06 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows07 : sliceAll (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_rows_all : sliceLedger (List.finRange geometryD6Chunk250Packet.masses.length) (geometryD6Chunk250Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_rows01, geometryD6Chunk250_rows02, geometryD6Chunk250_rows03, geometryD6Chunk250_rows04, geometryD6Chunk250_rows05, geometryD6Chunk250_rows06, geometryD6Chunk250_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk252 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3787091987648658660000000⟩, ⟨0, 3787091024986934640000000⟩)
  | .score2 => (⟨0, 1496134535830059602547708⟩, ⟨0, 1496134155519400044930832⟩)
  | .score3 => (⟨1262363590838066546957008, 0⟩, ⟨1262363911725286494474252, 0⟩)
  | .score4 => (⟨1528862406551282966697192, 0⟩, ⟨1528862795181318624501798, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1496134155519400044930832, 0⟩, ⟨1496134535830059602547708, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨420787891665214960000000, 0⟩, ⟨420787998627628740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk252_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk217 compactSamplesD6Chunk217_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk252_ledger : (compactLinkedCheck geometryD6Chunk252 priceD6Chunk252_scores priceD6Chunk252 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk252) 146932807680000000000000 6260742622800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk252_checked : compactChargeCheck geometryD6Chunk252 priceD6Chunk252 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk252_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk252_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk252) 146932807680000000000000 6260742622800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk252_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk253 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2270713599536403420000000⟩, ⟨0, 2270713455464219820000000⟩)
  | .score2 => (⟨0, 841004700463319853866160⟩, ⟨0, 841004647103273197893360⟩)
  | .score3 => (⟨504602939642860949684004, 0⟩, ⟨504602971658898548079924, 0⟩)
  | .score4 => (⟨946631046458859733890330, 0⟩, ⟨946631106520688142353730, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨841004647103273197893360, 0⟩, ⟨841004700463319853866160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨252301495051579980000000, 0⟩, ⟨252301511059600380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk253_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk217 compactSamplesD6Chunk217_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk253_ledger : (compactLinkedCheck geometryD6Chunk253 priceD6Chunk253_scores priceD6Chunk253 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk253) 146932807680000000000000 3689548825500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk253_checked : compactChargeCheck geometryD6Chunk253 priceD6Chunk253 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk253_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk253_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk253) 146932807680000000000000 3689548825500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk253_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk254 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5301694119625897500000000⟩, ⟨0, 5301693538601402880000000⟩)
  | .score2 => (⟨0, 1963589629240092462830000⟩, ⟨0, 1963589414045921273866240⟩)
  | .score3 => (⟨1178154001873788671079936, 0⟩, ⟨1178154130990330119424500, 0⟩)
  | .score4 => (⟨2210207408765452964734720, 0⟩, ⟨2210207650987043732521250, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1963589414045921273866240, 0⟩, ⟨1963589629240092462830000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨589077059844600320000000, 0⟩, ⟨589077124402877500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk254_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk218 compactSamplesD6Chunk218_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk254_ledger : (compactLinkedCheck geometryD6Chunk254 priceD6Chunk254_scores priceD6Chunk254 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk254) 146932807680000000000000 8601304885200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk254_checked : compactChargeCheck geometryD6Chunk254 priceD6Chunk254 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk254_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk254_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk254) 146932807680000000000000 8601304885200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk254_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk255 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3194682642986329260000000⟩, ⟨0, 3194682111414054720000000⟩)
  | .score2 => (⟨0, 1183215320412322987210480⟩, ⟨0, 1183215123533781538658560⟩)
  | .score3 => (⟨709929287099076350798784, 0⟩, ⟨709929405226236658081572, 0⟩)
  | .score4 => (⟨1331711198548776445552504, 0⟩, ⟨1331711420107237908073222, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1183215123533781538658560, 0⟩, ⟨1183215320412322987210480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨354964679046006080000000, 0⟩, ⟨354964738109592140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk255_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk218 compactSamplesD6Chunk218_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk219 compactSamplesD6Chunk219_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk255_ledger : (compactLinkedCheck geometryD6Chunk255 priceD6Chunk255_scores priceD6Chunk255 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk255) 146932807680000000000000 5149928998350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk255_checked : compactChargeCheck geometryD6Chunk255 priceD6Chunk255 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk255_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk255_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk255) 146932807680000000000000 5149928998350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk255_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_misc : geometryD6Chunk251Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_vertices01 : sliceAll geometryD6Chunk251Packet.geometry.vertices (geometryD6Chunk251Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_vertices02 : sliceAll geometryD6Chunk251Packet.geometry.vertices (geometryD6Chunk251Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_vertices03 : sliceAll geometryD6Chunk251Packet.geometry.vertices (geometryD6Chunk251Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_vertices04 : sliceAll geometryD6Chunk251Packet.geometry.vertices (geometryD6Chunk251Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_vertices_all : sliceLedger geometryD6Chunk251Packet.geometry.vertices (geometryD6Chunk251Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk251_vertices01, geometryD6Chunk251_vertices02, geometryD6Chunk251_vertices03, geometryD6Chunk251_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes01 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes02 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes03 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes04 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes05 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes06 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes07 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes08 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes09 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes10 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes11 : sliceAll geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 40 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_planes_all : sliceLedger geometryD6Chunk251Packet.geometry.planes (fun G => G.check geometryD6Chunk251Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk251_planes01, geometryD6Chunk251_planes02, geometryD6Chunk251_planes03, geometryD6Chunk251_planes04, geometryD6Chunk251_planes05, geometryD6Chunk251_planes06, geometryD6Chunk251_planes07, geometryD6Chunk251_planes08, geometryD6Chunk251_planes09, geometryD6Chunk251_planes10, geometryD6Chunk251_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs01 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs02 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs03 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs04 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs05 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs06 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs07 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs08 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs09 : sliceAll (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 40 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_pairs_all : sliceLedger (List.range geometryD6Chunk251Packet.geometry.faces.length) geometryD6Chunk251Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk251_pairs01, geometryD6Chunk251_pairs02, geometryD6Chunk251_pairs03, geometryD6Chunk251_pairs04, geometryD6Chunk251_pairs05, geometryD6Chunk251_pairs06, geometryD6Chunk251_pairs07, geometryD6Chunk251_pairs08, geometryD6Chunk251_pairs09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows01 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows02 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows03 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows04 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows05 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows06 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows07 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows08 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows09 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows10 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows11 : sliceAll (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 40 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_rows_all : sliceLedger (List.finRange geometryD6Chunk251Packet.masses.length) (geometryD6Chunk251Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk251_rows01, geometryD6Chunk251_rows02, geometryD6Chunk251_rows03, geometryD6Chunk251_rows04, geometryD6Chunk251_rows05, geometryD6Chunk251_rows06, geometryD6Chunk251_rows07, geometryD6Chunk251_rows08, geometryD6Chunk251_rows09, geometryD6Chunk251_rows10, geometryD6Chunk251_rows11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk256 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2908925116189084800000000⟩, ⟨0, 2908924080497625960000000⟩)
  | .score2 => (⟨0, 1149204546039065383866240⟩, ⟨0, 1149204136877163563567448⟩)
  | .score3 => (⟨969641295523117975608312, 0⟩, ⟨969641640753581240242560, 0⟩)
  | .score4 => (⟨1292854920638183054629092, 0⟩, ⟨1292855380945417540848960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1149204136877163563567448, 0⟩, ⟨1149204546039065383866240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨323213786721958440000000, 0⟩, ⟨323213901798787200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk256_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk219 compactSamplesD6Chunk219_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk256_ledger : (compactLinkedCheck geometryD6Chunk256 priceD6Chunk256_scores priceD6Chunk256 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk256) 146932807680000000000000 4812602064300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk256_checked : compactChargeCheck geometryD6Chunk256 priceD6Chunk256 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk256_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk256_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk256) 146932807680000000000000 4812602064300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk256_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk257 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4325891143979288340000000⟩, ⟨0, 4325889463499980080000000⟩)
  | .score2 => (⟨0, 1708993380635373707810892⟩, ⟨0, 1708992716742566763706704⟩)
  | .score3 => (⟨1441963058369116393333776, 0⟩, ⟨1441963618528848469349148, 0⟩)
  | .score4 => (⟨1922617202875255096668216, 0⟩, ⟨1922617949754816952722018, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1708992716742566763706704, 0⟩, ⟨1708993380635373707810892, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨480654384833331120000000, 0⟩, ⟨480654571553254260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk257_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk220 compactSamplesD6Chunk220_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk257_ledger : (compactLinkedCheck geometryD6Chunk257 priceD6Chunk257_scores priceD6Chunk257 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk257) 146932807680000000000000 7184439169200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk257_checked : compactChargeCheck geometryD6Chunk257 priceD6Chunk257 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk257_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk257_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk257) 146932807680000000000000 7184439169200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk257_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk258 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5476130070411603600000000⟩, ⟨0, 5476127936019249780000000⟩)
  | .score2 => (⟨0, 2163408585733141434301680⟩, ⟨0, 2163407742516730537347564⟩)
  | .score3 => (⟨1825375856981351348461116, 0⟩, ⟨1825376568445421857519920, 0⟩)
  | .score4 => (⟨2433834212309715989613906, 0⟩, ⟨2433835160928373901319720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2163407742516730537347564, 0⟩, ⟨2163408585733141434301680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨608458659557694420000000, 0⟩, ⟨608458896712400400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk258_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk220 compactSamplesD6Chunk220_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk258_ledger : (compactLinkedCheck geometryD6Chunk258 priceD6Chunk258_scores priceD6Chunk258 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk258) 146932807680000000000000 9035319259350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk258_checked : compactChargeCheck geometryD6Chunk258 priceD6Chunk258 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk258_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk258_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk258) 146932807680000000000000 9035319259350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk258_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk259 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1320421451359874720000000⟩, ⟨0, 1320420451102995870000000⟩)
  | .score2 => (⟨0, 505878670321836156183432⟩, ⟨0, 505878293929627940211968⟩)
  | .score3 => (⟨386919413377167727736192, 0⟩, ⟨386919683444454745666408, 0⟩)
  | .score4 => (⟨546215872956940838681340, 0⟩, ⟨546216292426210152628548, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨505878293929627940211968, 0⟩, ⟨505878670321836156183432, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨142278324411319040000000, 0⟩, ⟨142278430271667960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk259_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk221 compactSamplesD6Chunk221_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk221 compactSamplesD6Chunk221_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk259_ledger : (compactLinkedCheck geometryD6Chunk259 priceD6Chunk259_scores priceD6Chunk259 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk259) 146932807680000000000000 2133235242000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk259_checked : compactChargeCheck geometryD6Chunk259 priceD6Chunk259 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk259_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk259_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk259) 146932807680000000000000 2133235242000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk259_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_misc : geometryD6Chunk260Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_vertices01 : sliceAll geometryD6Chunk260Packet.geometry.vertices (geometryD6Chunk260Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_vertices02 : sliceAll geometryD6Chunk260Packet.geometry.vertices (geometryD6Chunk260Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_vertices03 : sliceAll geometryD6Chunk260Packet.geometry.vertices (geometryD6Chunk260Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_vertices_all : sliceLedger geometryD6Chunk260Packet.geometry.vertices (geometryD6Chunk260Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk260_vertices01, geometryD6Chunk260_vertices02, geometryD6Chunk260_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes01 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes02 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes03 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes04 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes05 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes06 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes07 : sliceAll geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_planes_all : sliceLedger geometryD6Chunk260Packet.geometry.planes (fun G => G.check geometryD6Chunk260Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk260_planes01, geometryD6Chunk260_planes02, geometryD6Chunk260_planes03, geometryD6Chunk260_planes04, geometryD6Chunk260_planes05, geometryD6Chunk260_planes06, geometryD6Chunk260_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs01 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs02 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs03 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs04 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs05 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs06 : sliceAll (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 25 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_pairs_all : sliceLedger (List.range geometryD6Chunk260Packet.geometry.faces.length) geometryD6Chunk260Packet.pairTests 0 [5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk260_pairs01, geometryD6Chunk260_pairs02, geometryD6Chunk260_pairs03, geometryD6Chunk260_pairs04, geometryD6Chunk260_pairs05, geometryD6Chunk260_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows01 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows02 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows03 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows04 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows05 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows06 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows07 : sliceAll (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_rows_all : sliceLedger (List.finRange geometryD6Chunk260Packet.masses.length) (geometryD6Chunk260Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk260_rows01, geometryD6Chunk260_rows02, geometryD6Chunk260_rows03, geometryD6Chunk260_rows04, geometryD6Chunk260_rows05, geometryD6Chunk260_rows06, geometryD6Chunk260_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_misc : geometryD6Chunk261Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_vertices01 : sliceAll geometryD6Chunk261Packet.geometry.vertices (geometryD6Chunk261Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_vertices02 : sliceAll geometryD6Chunk261Packet.geometry.vertices (geometryD6Chunk261Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_vertices03 : sliceAll geometryD6Chunk261Packet.geometry.vertices (geometryD6Chunk261Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_vertices04 : sliceAll geometryD6Chunk261Packet.geometry.vertices (geometryD6Chunk261Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_vertices_all : sliceLedger geometryD6Chunk261Packet.geometry.vertices (geometryD6Chunk261Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk261_vertices01, geometryD6Chunk261_vertices02, geometryD6Chunk261_vertices03, geometryD6Chunk261_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes01 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes02 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes03 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes04 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes05 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes06 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes07 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes08 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes09 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes10 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes11 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes12 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes13 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes14 : sliceAll geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 52 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_planes_all : sliceLedger geometryD6Chunk261Packet.geometry.planes (fun G => G.check geometryD6Chunk261Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk261_planes01, geometryD6Chunk261_planes02, geometryD6Chunk261_planes03, geometryD6Chunk261_planes04, geometryD6Chunk261_planes05, geometryD6Chunk261_planes06, geometryD6Chunk261_planes07, geometryD6Chunk261_planes08, geometryD6Chunk261_planes09, geometryD6Chunk261_planes10, geometryD6Chunk261_planes11, geometryD6Chunk261_planes12, geometryD6Chunk261_planes13, geometryD6Chunk261_planes14] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs01 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs02 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs03 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs04 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs05 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs06 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs07 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs08 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs09 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs10 : sliceAll (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 45 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_pairs_all : sliceLedger (List.range geometryD6Chunk261Packet.geometry.faces.length) geometryD6Chunk261Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk261_pairs01, geometryD6Chunk261_pairs02, geometryD6Chunk261_pairs03, geometryD6Chunk261_pairs04, geometryD6Chunk261_pairs05, geometryD6Chunk261_pairs06, geometryD6Chunk261_pairs07, geometryD6Chunk261_pairs08, geometryD6Chunk261_pairs09, geometryD6Chunk261_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows01 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows02 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows03 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows04 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows05 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows06 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows07 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows08 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows09 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows10 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows11 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows12 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows13 : sliceAll (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 48 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_rows_all : sliceLedger (List.finRange geometryD6Chunk261Packet.masses.length) (geometryD6Chunk261Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk261_rows01, geometryD6Chunk261_rows02, geometryD6Chunk261_rows03, geometryD6Chunk261_rows04, geometryD6Chunk261_rows05, geometryD6Chunk261_rows06, geometryD6Chunk261_rows07, geometryD6Chunk261_rows08, geometryD6Chunk261_rows09, geometryD6Chunk261_rows10, geometryD6Chunk261_rows11, geometryD6Chunk261_rows12, geometryD6Chunk261_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk262 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3416570035927339850000000⟩, ⟨0, 3416566965700579380000000⟩)
  | .score2 => (⟨0, 1278715783245853062999460⟩, ⟨0, 1278714634155573784946568⟩)
  | .score3 => (⟨899096497993479506303592, 0⟩, ⟨899097305947825519950740, 0⟩)
  | .score4 => (⟨1438554260126888582062572, 0⟩, ⟨1438555552853719394827590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1278714634155573784946568, 0⟩, ⟨1278715783245853062999460, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨359638627968482040000000, 0⟩, ⟨359638951150246300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk262_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk223 compactSamplesD6Chunk223_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk262_ledger : (compactLinkedCheck geometryD6Chunk262 priceD6Chunk262_scores priceD6Chunk262 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk262) 146932807680000000000000 5433772921200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk262_checked : compactChargeCheck geometryD6Chunk262 priceD6Chunk262 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk262_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk262_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk262) 146932807680000000000000 5433772921200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk262_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk263 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7757864570692292200000000⟩, ⟨0, 7757858291497391920000000⟩)
  | .score2 => (⟨0, 2903527153405913309403920⟩, ⟨0, 2903524803298776434758112⟩)
  | .score3 => (⟨2041541492333875947423328, 0⟩, ⟨2041543144753454353846480, 0⟩)
  | .score4 => (⟨3266466077419869855981648, 0⟩, ⟨3266468721290944138462680, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2903524803298776434758112, 0⟩, ⟨2903527153405913309403920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨816616662262883360000000, 0⟩, ⟨816617323230767600000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk263_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk223 compactSamplesD6Chunk223_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk263_ledger : (compactLinkedCheck geometryD6Chunk263 priceD6Chunk263_scores priceD6Chunk263 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk263) 146932807680000000000000 12266096238900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk263_checked : compactChargeCheck geometryD6Chunk263 priceD6Chunk263 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk263_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk263_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk263) 146932807680000000000000 12266096238900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk263_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk264 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2002169021064304320000000⟩, ⟨0, 2002168719418410590000000⟩)
  | .score2 => (⟨0, 749349523363692178426752⟩, ⟨0, 749349410467026455852524⟩)
  | .score3 => (⟨526886462959187641191356, 0⟩, ⟨526886542339679640751488, 0⟩)
  | .score4 => (⟨765741587282109071439294, 0⟩, ⟨765741702648413230379712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨749349410467026455852524, 0⟩, ⟨749349523363692178426752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210754602044043220000000, 0⟩, ⟨210754633796242560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk264_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk224 compactSamplesD6Chunk224_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk264_ledger : (compactLinkedCheck geometryD6Chunk264 priceD6Chunk264_scores priceD6Chunk264 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk264) 146932807680000000000000 3178291429800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk264_checked : compactChargeCheck geometryD6Chunk264 priceD6Chunk264 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk264_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk264_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk264) 146932807680000000000000 3178291429800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk264_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk265 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 817226476454089800000000⟩, ⟨0, 817225966077288800000000⟩)
  | .score2 => (⟨0, 290569303070754009556716⟩, ⟨0, 290569121603516171745296⟩)
  | .score3 => (⟨163445176870938438454224, 0⟩, ⟨163445278946288430918204, 0⟩)
  | .score4 => (⟨326890329225097894589784, 0⟩, ⟨326890533375782568213714, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨290569121603516171745296, 0⟩, ⟨290569303070754009556716, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81722596607728880000000, 0⟩, ⟨81722647645408980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk265_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk224 compactSamplesD6Chunk224_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk265_ledger : (compactLinkedCheck geometryD6Chunk265 priceD6Chunk265_scores priceD6Chunk265 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk265) 146932807680000000000000 1243096024050) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk265_checked : compactChargeCheck geometryD6Chunk265 priceD6Chunk265 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk265_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk265_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk265) 146932807680000000000000 1243096024050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk265_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_misc : geometryD6Chunk267Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_vertices01 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_vertices02 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_vertices03 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_vertices_all : sliceLedger geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_vertices01, geometryD6Chunk267_vertices02, geometryD6Chunk267_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes01 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes02 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes03 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes04 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes05 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes06 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes07 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes08 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes09 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_planes_all : sliceLedger geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_planes01, geometryD6Chunk267_planes02, geometryD6Chunk267_planes03, geometryD6Chunk267_planes04, geometryD6Chunk267_planes05, geometryD6Chunk267_planes06, geometryD6Chunk267_planes07, geometryD6Chunk267_planes08, geometryD6Chunk267_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs01 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs02 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs03 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs04 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs05 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs06 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 25 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_pairs_all : sliceLedger (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 0 [5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_pairs01, geometryD6Chunk267_pairs02, geometryD6Chunk267_pairs03, geometryD6Chunk267_pairs04, geometryD6Chunk267_pairs05, geometryD6Chunk267_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows01 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows02 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows03 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows04 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows05 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows06 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows07 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows08 : sliceAll (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_rows_all : sliceLedger (List.finRange geometryD6Chunk267Packet.masses.length) (geometryD6Chunk267Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_rows01, geometryD6Chunk267_rows02, geometryD6Chunk267_rows03, geometryD6Chunk267_rows04, geometryD6Chunk267_rows05, geometryD6Chunk267_rows06, geometryD6Chunk267_rows07, geometryD6Chunk267_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_misc : geometryD6Chunk268Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_vertices01 : sliceAll geometryD6Chunk268Packet.geometry.vertices (geometryD6Chunk268Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_vertices02 : sliceAll geometryD6Chunk268Packet.geometry.vertices (geometryD6Chunk268Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_vertices03 : sliceAll geometryD6Chunk268Packet.geometry.vertices (geometryD6Chunk268Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_vertices_all : sliceLedger geometryD6Chunk268Packet.geometry.vertices (geometryD6Chunk268Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk268_vertices01, geometryD6Chunk268_vertices02, geometryD6Chunk268_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes01 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes02 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes03 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes04 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes05 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes06 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes07 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes08 : sliceAll geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_planes_all : sliceLedger geometryD6Chunk268Packet.geometry.planes (fun G => G.check geometryD6Chunk268Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk268_planes01, geometryD6Chunk268_planes02, geometryD6Chunk268_planes03, geometryD6Chunk268_planes04, geometryD6Chunk268_planes05, geometryD6Chunk268_planes06, geometryD6Chunk268_planes07, geometryD6Chunk268_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs01 : sliceAll (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs02 : sliceAll (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs03 : sliceAll (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs04 : sliceAll (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs05 : sliceAll (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_pairs_all : sliceLedger (List.range geometryD6Chunk268Packet.geometry.faces.length) geometryD6Chunk268Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk268_pairs01, geometryD6Chunk268_pairs02, geometryD6Chunk268_pairs03, geometryD6Chunk268_pairs04, geometryD6Chunk268_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows01 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows02 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows03 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows04 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows05 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows06 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows07 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_rows_all : sliceLedger (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk268_rows01, geometryD6Chunk268_rows02, geometryD6Chunk268_rows03, geometryD6Chunk268_rows04, geometryD6Chunk268_rows05, geometryD6Chunk268_rows06, geometryD6Chunk268_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_misc : geometryD6Chunk266Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_vertices01 : sliceAll geometryD6Chunk266Packet.geometry.vertices (geometryD6Chunk266Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_vertices02 : sliceAll geometryD6Chunk266Packet.geometry.vertices (geometryD6Chunk266Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_vertices03 : sliceAll geometryD6Chunk266Packet.geometry.vertices (geometryD6Chunk266Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_vertices_all : sliceLedger geometryD6Chunk266Packet.geometry.vertices (geometryD6Chunk266Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk266_vertices01, geometryD6Chunk266_vertices02, geometryD6Chunk266_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes01 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes02 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes03 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes04 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes05 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes06 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes07 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes08 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes09 : sliceAll geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_planes_all : sliceLedger geometryD6Chunk266Packet.geometry.planes (fun G => G.check geometryD6Chunk266Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk266_planes01, geometryD6Chunk266_planes02, geometryD6Chunk266_planes03, geometryD6Chunk266_planes04, geometryD6Chunk266_planes05, geometryD6Chunk266_planes06, geometryD6Chunk266_planes07, geometryD6Chunk266_planes08, geometryD6Chunk266_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs01 : sliceAll (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs02 : sliceAll (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs03 : sliceAll (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs04 : sliceAll (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs05 : sliceAll (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_pairs_all : sliceLedger (List.range geometryD6Chunk266Packet.geometry.faces.length) geometryD6Chunk266Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk266_pairs01, geometryD6Chunk266_pairs02, geometryD6Chunk266_pairs03, geometryD6Chunk266_pairs04, geometryD6Chunk266_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows01 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows02 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows03 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows04 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows05 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows06 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows07 : sliceAll (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_rows_all : sliceLedger (List.finRange geometryD6Chunk266Packet.masses.length) (geometryD6Chunk266Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk266_rows01, geometryD6Chunk266_rows02, geometryD6Chunk266_rows03, geometryD6Chunk266_rows04, geometryD6Chunk266_rows05, geometryD6Chunk266_rows06, geometryD6Chunk266_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_misc : geometryD6Chunk269Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_vertices01 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_vertices02 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_vertices03 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_vertices04 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_vertices_all : sliceLedger geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_vertices01, geometryD6Chunk269_vertices02, geometryD6Chunk269_vertices03, geometryD6Chunk269_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes01 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes02 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes03 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes04 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes05 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes06 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes07 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes08 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes09 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes10 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes11 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 40 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_planes_all : sliceLedger geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_planes01, geometryD6Chunk269_planes02, geometryD6Chunk269_planes03, geometryD6Chunk269_planes04, geometryD6Chunk269_planes05, geometryD6Chunk269_planes06, geometryD6Chunk269_planes07, geometryD6Chunk269_planes08, geometryD6Chunk269_planes09, geometryD6Chunk269_planes10, geometryD6Chunk269_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs01 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs02 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs03 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs04 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs05 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs06 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs07 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs08 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 35 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_pairs_all : sliceLedger (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_pairs01, geometryD6Chunk269_pairs02, geometryD6Chunk269_pairs03, geometryD6Chunk269_pairs04, geometryD6Chunk269_pairs05, geometryD6Chunk269_pairs06, geometryD6Chunk269_pairs07, geometryD6Chunk269_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows01 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows02 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows03 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows04 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows05 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows06 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows07 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows08 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows09 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows10 : sliceAll (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_rows_all : sliceLedger (List.finRange geometryD6Chunk269Packet.masses.length) (geometryD6Chunk269Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_rows01, geometryD6Chunk269_rows02, geometryD6Chunk269_rows03, geometryD6Chunk269_rows04, geometryD6Chunk269_rows05, geometryD6Chunk269_rows06, geometryD6Chunk269_rows07, geometryD6Chunk269_rows08, geometryD6Chunk269_rows09, geometryD6Chunk269_rows10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk270 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2318092202945298000000000⟩, ⟨0, 2318091905909592800000000⟩)
  | .score2 => (⟨0, 824210246816940667415160⟩, ⟨0, 824210141204285750032976⟩)
  | .score3 => (⟨463618334820080441808144, 0⟩, ⟨463618394227215541094040, 0⟩)
  | .score4 => (⟨842291110640723754446784, 0⟩, ⟨842291218578160670885544, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨824210141204285750032976, 0⟩, ⟨824210246816940667415160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨231809190590959280000000, 0⟩, ⟨231809220294529800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk270_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk227 compactSamplesD6Chunk227_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk227 compactSamplesD6Chunk227_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk270_ledger : (compactLinkedCheck geometryD6Chunk270 priceD6Chunk270_scores priceD6Chunk270 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk270) 146932807680000000000000 3525017324400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk270_checked : compactChargeCheck geometryD6Chunk270 priceD6Chunk270 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk270_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk270_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk270) 146932807680000000000000 3525017324400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk270_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk271 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 398677477492346600000000⟩, ⟨0, 398677216327010600000000⟩)
  | .score2 => (⟨0, 141751937954331842148572⟩, ⟨0, 141751845095581111227452⟩)
  | .score3 => (⟨79735435291857793459788, 0⟩, ⟨79735487524919770153068, 0⟩)
  | .score4 => (⟨159470858623399097109258, 0⟩, ⟨159470963089515215535738, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨141751845095581111227452, 0⟩, ⟨141751937954331842148572, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39867721632701060000000, 0⟩, ⟨39867747749234660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk271_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk228 compactSamplesD6Chunk228_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk228 compactSamplesD6Chunk228_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk271_ledger : (compactLinkedCheck geometryD6Chunk271 priceD6Chunk271_scores priceD6Chunk271 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk271) 146932807680000000000000 618871881600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk271_checked : compactChargeCheck geometryD6Chunk271 priceD6Chunk271 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk271_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk271_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk271) 146932807680000000000000 618871881600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk271_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk272 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 401775669731764200000000⟩, ⟨0, 401775395650904600000000⟩)
  | .score2 => (⟨0, 142853516997258707471964⟩, ⟨0, 142853419546323558432932⟩)
  | .score3 => (⟨80355071094673006981908, 0⟩, ⟨80355125910839445364716, 0⟩)
  | .score4 => (⟨160710130136084144436678, 0⟩, ⟨160710239768408798776506, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨142853419546323558432932, 0⟩, ⟨142853516997258707471964, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40177539565090460000000, 0⟩, ⟨40177566973176420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk272_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk229 compactSamplesD6Chunk229_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk272_ledger : (compactLinkedCheck geometryD6Chunk272 priceD6Chunk272_scores priceD6Chunk272 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk272) 146932807680000000000000 624567132000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk272_checked : compactChargeCheck geometryD6Chunk272 priceD6Chunk272 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk272_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk272_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk272) 146932807680000000000000 624567132000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk272_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk273 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 651697526876343000000000⟩, ⟨0, 651696873702006000000000⟩)
  | .score2 => (⟨0, 231714587881479423429060⟩, ⟨0, 231714355641803698172520⟩)
  | .score3 => (⟨130339361706463725959880, 0⟩, ⟨130339492341318062473140, 0⟩)
  | .score4 => (⟨260678703862021240859580, 0⟩, ⟨260678965131710318655990, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨231714355641803698172520, 0⟩, ⟨231714587881479423429060, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨65169687370200600000000, 0⟩, ⟨65169752687634300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk273_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk229 compactSamplesD6Chunk229_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk273_ledger : (compactLinkedCheck geometryD6Chunk273 priceD6Chunk273_scores priceD6Chunk273 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk273) 146932807680000000000000 1011425032800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk273_checked : compactChargeCheck geometryD6Chunk273 priceD6Chunk273 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk273_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk273_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk273) 146932807680000000000000 1011425032800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk273_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk274 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 934216190471096520000000⟩, ⟨0, 934216143782153740000000⟩)
  | .score2 => (⟨0, 331069536795800913785052⟩, ⟨0, 331069520926509285164674⟩)
  | .score3 => (⟨188813177364751428726228, 0⟩, ⟨188813187472018591332744, 0⟩)
  | .score4 => (⟨347464525067841007079236, 0⟩, ⟨347464542115622952510428, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨331069520926509285164674, 0⟩, ⟨331069536795800913785052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94208101818182020000000, 0⟩, ⟨94208106521514360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk274_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk230 compactSamplesD6Chunk230_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk230 compactSamplesD6Chunk230_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk231 compactSamplesD6Chunk231_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk274_ledger : (compactLinkedCheck geometryD6Chunk274 priceD6Chunk274_scores priceD6Chunk274 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk274) 146932807680000000000000 1443264284520) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk274_checked : compactChargeCheck geometryD6Chunk274 priceD6Chunk274 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk274_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk274_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk274) 146932807680000000000000 1443264284520 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk274_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk275 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 841687594910953600000000⟩, ⟨0, 841687299029430800000000⟩)
  | .score2 => (⟨0, 187041584885061421994560⟩, ⟨0, 187041519133648074180680⟩)
  | .score3 => (⟨271387431618098084315604, 0⟩, ⟨271387527949919431132506, 0⟩)
  | .score4 => (⟨257882440504119649401832, 0⟩, ⟨257882531561497225875128, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187041519133648074180680, 0⟩, ⟨187041584885061421994560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨84168729902943080000000, 0⟩, ⟨84168759491095360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk275_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk231 compactSamplesD6Chunk231_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk232 compactSamplesD6Chunk232_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk275_ledger : (compactLinkedCheck geometryD6Chunk275 priceD6Chunk275_scores priceD6Chunk275 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk275) 146932807680000000000000 1272762001800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk275_checked : compactChargeCheck geometryD6Chunk275 priceD6Chunk275 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk275_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk275_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk275) 146932807680000000000000 1272762001800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk275_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk276 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 513169022411213600000000⟩, ⟨0, 513168860636325400000000⟩)
  | .score2 => (⟨0, 114037497815166949740560⟩, ⟨0, 114037461865211566671340⟩)
  | .score3 => (⟨136845015818517156364656, 0⟩, ⟨136845058958483029034304, 0⟩)
  | .score4 => (⟨144827655083654367030388, 0⟩, ⟨144827700740122455086192, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨114037461865211566671340, 0⟩, ⟨114037497815166949740560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51316886063632540000000, 0⟩, ⟨51316902241121360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk276_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk232 compactSamplesD6Chunk232_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk276_ledger : (compactLinkedCheck geometryD6Chunk276 priceD6Chunk276_scores priceD6Chunk276 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk276) 146932807680000000000000 769534036200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk276_checked : compactChargeCheck geometryD6Chunk276 priceD6Chunk276 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk276_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk276_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk276) 146932807680000000000000 769534036200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk276_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk277 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 404246484419005800000000⟩, ⟨0, 404246401359845000000000⟩)
  | .score2 => (⟨0, 89832502685208748788180⟩, ⟨0, 89832484227627611574500⟩)
  | .score3 => (⟨94324150884881134936950, 0⟩, ⟨94324170265350050223198, 0⟩)
  | .score4 => (⟨108248203929128275244100, 0⟩, ⟨108248226170525962931124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨89832484227627611574500, 0⟩, ⟨89832502685208748788180, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40424640135984500000000, 0⟩, ⟨40424648441900580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk277_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk233 compactSamplesD6Chunk233_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk277_ledger : (compactLinkedCheck geometryD6Chunk277 priceD6Chunk277_scores priceD6Chunk277 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk277) 146932807680000000000000 605403477000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk277_checked : compactChargeCheck geometryD6Chunk277 priceD6Chunk277 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk277_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk277_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk277) 146932807680000000000000 605403477000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk277_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk278 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1228437878412643400000000⟩, ⟨0, 1228437378879290000000000⟩)
  | .score2 => (⟨0, 272986045060402282899140⟩, ⟨0, 272985934053051470309000⟩)
  | .score3 => (⟨245687451207110422414200, 0⟩, ⟨245687551113771111747132, 0⟩)
  | .score4 => (⟨311204144172335992528600, 0⟩, ⟨311204270720788850750956, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨272985934053051470309000, 0⟩, ⟨272986045060402282899140, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122843737887929000000000, 0⟩, ⟨122843787841264340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk278_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk233 compactSamplesD6Chunk233_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk278_ledger : (compactLinkedCheck geometryD6Chunk278 priceD6Chunk278_scores priceD6Chunk278 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk278) 146932807680000000000000 1823139657000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk278_checked : compactChargeCheck geometryD6Chunk278 priceD6Chunk278 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk278_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk278_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk278) 146932807680000000000000 1823139657000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk278_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_misc : geometryD6Chunk279Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_vertices01 : sliceAll geometryD6Chunk279Packet.geometry.vertices (geometryD6Chunk279Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_vertices02 : sliceAll geometryD6Chunk279Packet.geometry.vertices (geometryD6Chunk279Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_vertices03 : sliceAll geometryD6Chunk279Packet.geometry.vertices (geometryD6Chunk279Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_vertices_all : sliceLedger geometryD6Chunk279Packet.geometry.vertices (geometryD6Chunk279Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk279_vertices01, geometryD6Chunk279_vertices02, geometryD6Chunk279_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes01 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes02 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes03 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes04 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes05 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes06 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes07 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes08 : sliceAll geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_planes_all : sliceLedger geometryD6Chunk279Packet.geometry.planes (fun G => G.check geometryD6Chunk279Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk279_planes01, geometryD6Chunk279_planes02, geometryD6Chunk279_planes03, geometryD6Chunk279_planes04, geometryD6Chunk279_planes05, geometryD6Chunk279_planes06, geometryD6Chunk279_planes07, geometryD6Chunk279_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs01 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs02 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs03 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs04 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs05 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs06 : sliceAll (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_pairs_all : sliceLedger (List.range geometryD6Chunk279Packet.geometry.faces.length) geometryD6Chunk279Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk279_pairs01, geometryD6Chunk279_pairs02, geometryD6Chunk279_pairs03, geometryD6Chunk279_pairs04, geometryD6Chunk279_pairs05, geometryD6Chunk279_pairs06] <;> decide

end Goldbach.DS6.Finite
