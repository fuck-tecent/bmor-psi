import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock5
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock8
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225GeometryD5Part10B

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactDataBlock9 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨92737526523349918400000000, 0⟩, ⟨92737615019511362100000000, 0⟩)
  | .score2 => (⟨142094161380312457139556494, 0⟩, ⟨142094247459585669370736000, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨90571322346452267973681300, 0⟩, ⟨90571379530628466777526968, 0⟩)
  | .residual1 => (⟨99149854016549448200000000, 0⟩, ⟨99149936551880848660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨99149854016549448200000000, 0⟩, ⟨99149936551880848660000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132218316089194398420000000, 0⟩, ⟨132218405712506932900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk031_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk031_ledger : (compactLinkedCheck geometryD5Chunk031 priceD5Chunk031_scores priceD5Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk031) 18139852800000000 3204000870) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk031_checked : compactChargeCheck geometryD5Chunk031 priceD5Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk031_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk031) 18139852800000000 3204000870 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk031_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk032 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨214382477841912517540000000, 0⟩, ⟨214382698573676270400000000, 0⟩)
  | .score2 => (⟨121629915851033570040887530, 0⟩, ⟨121630044145270362302926410, 0⟩)
  | .score3 => (⟨4998757848244242087992310, 0⟩, ⟨4998761068718556020528712, 0⟩)
  | .score4 => (⟨65480451867106422368975758, 0⟩, ⟨65480519019986604965672340, 0⟩)
  | .residual1 => (⟨214382477841912517540000000, 0⟩, ⟨214382698573676270400000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨209383719993668275452007690, 0⟩, ⟨209383937504957714379471288, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57991391685879944040000000, 0⟩, ⟨57991452728155536500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk032_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk032_ledger : (compactLinkedCheck geometryD5Chunk032 priceD5Chunk032_scores priceD5Chunk032 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk032) 18139852800000000 1543504743) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk032_checked : compactChargeCheck geometryD5Chunk032 priceD5Chunk032 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk032_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk032_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk032) 18139852800000000 1543504743 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk032_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨343461775981787580440000000, 0⟩, ⟨343462210503544792180000000, 0⟩)
  | .score2 => (⟨300946816127611038884632320, 0⟩, ⟨300947200152238694365977760, 0⟩)
  | .score3 => (⟨1632216556400291224470348, 0⟩, ⟨1632217387768575680966922, 0⟩)
  | .score4 => (⟨151996776424532878803637188, 0⟩, ⟨151996969212747285820597870, 0⟩)
  | .residual1 => (⟨343461775981787580440000000, 0⟩, ⟨343462210503544792180000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨341829559425387289215529652, 0⟩, ⟨341829993115776216499033078, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨169282562911460845440000000, 0⟩, ⟨169282778925286899920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk033_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk033_ledger : (compactLinkedCheck geometryD5Chunk033 priceD5Chunk033_scores priceD5Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk033) 18139852800000000 4518605682) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk033_checked : compactChargeCheck geometryD5Chunk033 priceD5Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk033_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk033) 18139852800000000 4518605682 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk033_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨28748996511485369280000000, 0⟩, ⟨28749014256465425020000000, 0⟩)
  | .score2 => (⟨307826181802801193262560126, 0⟩, ⟨307826447758269219924996850, 0⟩)
  | .score3 => (⟨9582997878861906043821024, 0⟩, ⟨9583003793854666457819166, 0⟩)
  | .score4 => (⟨148527537941724071762437704, 0⟩, ⟨148527667256263341792631938, 0⟩)
  | .residual1 => (⟨28748996511485369280000000, 0⟩, ⟨28749014256465425020000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨19165998632623463236178976, 0⟩, ⟨19166010462610758562180834, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨235168501839933852380000000, 0⟩, ⟨235168704061656997060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk034_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk034_ledger : (compactLinkedCheck geometryD5Chunk034 priceD5Chunk034_scores priceD5Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk034) 18139852800000000 6138417714) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk034_checked : compactChargeCheck geometryD5Chunk034 priceD5Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk034_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk034) 18139852800000000 6138417714 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk034_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk035 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨132640740928144246760000000, 0⟩, ⟨132640774373699909960000000, 0⟩)
  | .score2 => (⟨144722189826506531198090620, 0⟩, ⟨144722240187041075396374190, 0⟩)
  | .score3 => (⟨18339086152765923612527772, 0⟩, ⟨18339090732546020261138976, 0⟩)
  | .score4 => (⟨74076930839682208095439314, 0⟩, ⟨74076949625258480058406878, 0⟩)
  | .residual1 => (⟨138402144934583761400000000, 0⟩, ⟨138402177436478472040000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨121983526277363923054853492, 0⟩, ⟨121983554514032156444210536, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨121931358453583317460000000, 0⟩, ⟨121931403586891531900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk035_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk035_ledger : (compactLinkedCheck geometryD5Chunk035 priceD5Chunk035_scores priceD5Chunk035 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk035) 18139852800000000 3038481810) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk035_checked : compactChargeCheck geometryD5Chunk035 priceD5Chunk035 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk035_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk035_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk035) 18139852800000000 3038481810 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk035_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk036 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨91950678218396671820000000, 0⟩, ⟨91950796018312582240000000, 0⟩)
  | .score2 => (⟨160061601328226318733789698, 0⟩, ⟨160061712056032584772345868, 0⟩)
  | .score3 => (⟨52851296645304568056523890, 0⟩, ⟨52851335628128568953733972, 0⟩)
  | .score4 => (⟨56766364066714613195954078, 0⟩, ⟨56766409831079940950326638, 0⟩)
  | .residual1 => (⟨125592793074522078980000000, 0⟩, ⟨125592867993017679520000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨83984832773668270071692174, 0⟩, ⟨83984882722754115292917400, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨157287893863176949780000000, 0⟩, ⟨157288010466455145180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk036_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk036_ledger : (compactLinkedCheck geometryD5Chunk036 priceD5Chunk036_scores priceD5Chunk036 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk036) 18139852800000000 3826690992) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk036_checked : compactChargeCheck geometryD5Chunk036 priceD5Chunk036 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk036_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk036_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk036) 18139852800000000 3826690992 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk036_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk037 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨150065036519843011860000000, 0⟩, ⟨150065146545177047420000000, 0⟩)
  | .score2 => (⟨87167099611815247904078964, 0⟩, ⟨87167169901898067492861462, 0⟩)
  | .score3 => (⟨2759200038981295329867318, 0⟩, ⟨2759200694727328395257454, 0⟩)
  | .score4 => (⟨41817765977065276277500452, 0⟩, ⟨41817797943414626361995582, 0⟩)
  | .residual1 => (⟨150065036519843011860000000, 0⟩, ⟨150065146545177047420000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨147305836480861716530132682, 0⟩, ⟨147305945850449719024742546, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62616116842865535240000000, 0⟩, ⟨62616168904675109140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk037_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk037_ledger : (compactLinkedCheck geometryD5Chunk037 priceD5Chunk037_scores priceD5Chunk037 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk037) 18139852800000000 1627643214) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk037_checked : compactChargeCheck geometryD5Chunk037 priceD5Chunk037 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk037_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk037_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk037) 18139852800000000 1627643214 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk037_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨90409193332307488680000000, 0⟩, ⟨90409239841968372360000000, 0⟩)
  | .score2 => (⟨43530357033069185854462376, 0⟩, ⟨43530379426612022942063752, 0⟩)
  | .score3 => (⟨10045464921265350605472348, 0⟩, ⟨10045470089004932018129196, 0⟩)
  | .score4 => (⟨22207653163262016751162932, 0⟩, ⟨22207664587657916947811364, 0⟩)
  | .residual1 => (⟨90409193332307488680000000, 0⟩, ⟨90409239841968372360000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨80363728411042138074527652, 0⟩, ⟨80363769752963440341870804, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30136397777435829560000000, 0⟩, ⟨30136413280656124120000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk038_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk038_ledger : (compactLinkedCheck geometryD5Chunk038 priceD5Chunk038_scores priceD5Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk038) 18139852800000000 766287972) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk038_checked : compactChargeCheck geometryD5Chunk038 priceD5Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk038_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk038) 18139852800000000 766287972 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk038_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk039 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨248012909610344136674427024, 0⟩, ⟨248012985110638382470256172, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨41335484935057356112404504, 0⟩, ⟨41335497518439730411709362, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248012860007772135120000000, 0⟩, ⟨248012935508051280860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk039_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk039_ledger : (compactLinkedCheck geometryD5Chunk039 priceD5Chunk039_scores priceD5Chunk039 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk039) 18139852800000000 6395718618) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk039_checked : compactChargeCheck geometryD5Chunk039 priceD5Chunk039 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk039_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk039_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk039) 18139852800000000 6395718618 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk039_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk040 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36966338417033979120000000⟩, ⟨0, 36966117837530644360000000⟩)
  | .score2 => (⟨130598068546974106356311416, 0⟩, ⟨130598179195714602425634012, 0⟩)
  | .score3 => (⟨28879114204133250662170680, 0⟩, ⟨28879133954781406223824284, 0⟩)
  | .score4 => (⟨50987867927892730088274440, 0⟩, ⟨50987917731087561853322468, 0⟩)
  | .residual1 => (⟨86637351276134879600000000, 0⟩, ⟨86637410528085271480000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨57758237072001628937829320, 0⟩, ⟨57758276573303865256175716, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨148439115458942837520000000, 0⟩, ⟨148439255374669700840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk040_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk040_ledger : (compactLinkedCheck geometryD5Chunk040 priceD5Chunk040_scores priceD5Chunk040 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk040) 18139852800000000 3731409234) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk040_checked : compactChargeCheck geometryD5Chunk040 priceD5Chunk040 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk040_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk040_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk040) 18139852800000000 3731409234 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk040_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk041 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 88641842246948952180000000⟩, ⟨0, 88641718521315847540000000⟩)
  | .score2 => (⟨57087891417624312086047410, 0⟩, ⟨57087955118274697351025282, 0⟩)
  | .score3 => (⟨43977008580811559968714218, 0⟩, ⟨43977051709008110888627844, 0⟩)
  | .score4 => (⟨52033453284011963432411486, 0⟩, ⟨52033509361496671299748682, 0⟩)
  | .residual1 => (⟨11105735850238298000000000, 0⟩, ⟨11105744112135308940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨4425556235980767647555858, 0⟩, ⟨4425559992357589939619778, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨112499160643357085680000000, 0⟩, ⟨112499280814766108540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk041_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk041_ledger : (compactLinkedCheck geometryD5Chunk041 priceD5Chunk041_scores priceD5Chunk041 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk041) 18139852800000000 2679019596) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk041_checked : compactChargeCheck geometryD5Chunk041 priceD5Chunk041 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk041_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk041_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk041) 18139852800000000 2679019596 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk041_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk042 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7319155584242045280000000⟩, ⟨0, 7319115200567858560000000⟩)
  | .score2 => (⟨28187104821963456836966258, 0⟩, ⟨28187121094509147345993762, 0⟩)
  | .score3 => (⟨78254516318422066105885284, 0⟩, ⟨78254558202562831284723258, 0⟩)
  | .score4 => (⟨47980782963556218406805820, 0⟩, ⟨47980809368906868827036254, 0⟩)
  | .residual1 => (⟨35566819922024301280000000, 0⟩, ⟨35566835309625836620000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3866979914615934199268482, 0⟩, ⟨3866983645226728878459118, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122974839882212225920000000, 0⟩, ⟨122974909377970028820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk042_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk042_ledger : (compactLinkedCheck geometryD5Chunk042 priceD5Chunk042_scores priceD5Chunk042 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk042) 18139852800000000 2799824040) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk042_checked : compactChargeCheck geometryD5Chunk042 priceD5Chunk042 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk042_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk042_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk042) 18139852800000000 2799824040 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk042_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk043 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 63425242437479777240000000⟩, ⟨0, 63425173020354907940000000⟩)
  | .score2 => (⟨23052374340378399272540492, 0⟩, ⟨23052388858114667374557666, 0⟩)
  | .score3 => (⟨46096702895180734554851496, 0⟩, ⟨46096725016357742996929440, 0⟩)
  | .score4 => (⟨34811854918201449357822420, 0⟩, ⟨34811874680515213984900108, 0⟩)
  | .residual1 => (⟨24837679529436304140000000, 0⟩, ⟨24837685623713910700000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨1918606141512261523161060, 0⟩, ⟨1918608497299305752254678, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101816952739395831580000000, 0⟩, ⟨101817015713342825700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk043_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk043_ledger : (compactLinkedCheck geometryD5Chunk043 priceD5Chunk043_scores priceD5Chunk043 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk043) 18139852800000000 2393170272) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk043_checked : compactChargeCheck geometryD5Chunk043 priceD5Chunk043 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk043_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk043_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk043) 18139852800000000 2393170272 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk043_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk044 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨50894177820906801540000000, 0⟩, ⟨50894199273261744500000000, 0⟩)
  | .score2 => (⟨21899560269382056671012206, 0⟩, ⟨21899571169330629551111292, 0⟩)
  | .score3 => (⟨41139058926948871234482468, 0⟩, ⟨41139087041649040277517750, 0⟩)
  | .score4 => (⟨33819450855341845125884266, 0⟩, ⟨33819467550793837152019210, 0⟩)
  | .residual1 => (⟨50894177820906801540000000, 0⟩, ⟨50894199273261744500000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨24313271950541904878908284, 0⟩, ⟨24313280841924988196219858, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56043593759202363280000000, 0⟩, ⟨56043630654846158780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk044_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk044_ledger : (compactLinkedCheck geometryD5Chunk044 priceD5Chunk044_scores priceD5Chunk044 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk044) 18139852800000000 1289449332) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk044_checked : compactChargeCheck geometryD5Chunk044 priceD5Chunk044 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk044_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk044_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk044) 18139852800000000 1289449332 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk044_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨703616123511469649240000000, 0⟩, ⟨703616297474765319960000000, 0⟩)
  | .score2 => (⟨360887088609800924071226858, 0⟩, ⟨360887174830390521892673142, 0⟩)
  | .score3 => (⟨3617865540243267957014184, 0⟩, ⟨3617868395877197940259296, 0⟩)
  | .score4 => (⟨39212013140446812365138380, 0⟩, ⟨39212029694099561566034508, 0⟩)
  | .residual1 => (⟨703616123511469649240000000, 0⟩, ⟨703616297474765319960000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨699998257971226381282985816, 0⟩, ⟨699998429078888122019740704, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨161467348391326588320000000, 0⟩, ⟨161467390542760205760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk045_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk045_ledger : (compactLinkedCheck geometryD5Chunk045 priceD5Chunk045_scores priceD5Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk045) 18139852800000000 4474761495) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk045_checked : compactChargeCheck geometryD5Chunk045 priceD5Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk045_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk045) 18139852800000000 4474761495 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk045_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk046 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨229804585308746117540000000, 0⟩, ⟨229804733836985776520000000, 0⟩)
  | .score2 => (⟨234055924837503887466839710, 0⟩, ⟨234056078623608915732009780, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨66712405866677460950206978, 0⟩, ⟨66712449927208182179397556, 0⟩)
  | .residual1 => (⟨230513041580839710540000000, 0⟩, ⟨230513190036046573440000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨230513041580839710540000000, 0⟩, ⟨230513190036046573440000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137563507579955724380000000, 0⟩, ⟨137563598249718590480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk046_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk046_ledger : (compactLinkedCheck geometryD5Chunk046 priceD5Chunk046_scores priceD5Chunk046 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk046) 18139852800000000 3778475604) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk046_checked : compactChargeCheck geometryD5Chunk046 priceD5Chunk046 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk046_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk046_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk046) 18139852800000000 3778475604 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk046_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk047 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .score2 => (⟨49951187879280114805412688, 0⟩, ⟨49951228525248221443126408, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨10463097080251623708604378, 0⟩, ⟨10463105795418716669388084, 0⟩)
  | .residual1 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35663703730389368220000000, 0⟩, ⟨35663733299072176680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk047_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk047_ledger : (compactLinkedCheck geometryD5Chunk047 priceD5Chunk047_scores priceD5Chunk047 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk047) 18139852800000000 944866068) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk047_checked : compactChargeCheck geometryD5Chunk047 priceD5Chunk047 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk047_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk047_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk047) 18139852800000000 944866068 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk047_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 181324447788041496440000000⟩, ⟨0, 181324304695098268500000000⟩)
  | .score2 => (⟨110110126440527819867572916, 0⟩, ⟨110110206169255891398897400, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨46267008797223852906993692, 0⟩, ⟨46267042558934475691194488, 0⟩)
  | .residual1 => (⟨1578365704277412700000000, 0⟩, ⟨1578367745685483900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨1578365704277412700000000, 0⟩, ⟨1578367745685483900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨141193768228197079000000000, 0⟩, ⟨141193871302366971760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk048_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk048_ledger : (compactLinkedCheck geometryD5Chunk048 priceD5Chunk048_scores priceD5Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk048) 18139852800000000 3704258400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk048_checked : compactChargeCheck geometryD5Chunk048 priceD5Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk048_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk048) 18139852800000000 3704258400 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk048_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk049 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 23692134231584980140000000⟩, ⟨0, 23692099239637097120000000⟩)
  | .score2 => (⟨10104324118668174864317524, 0⟩, ⟨10104335802188115109301442, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨3874499557667241140689220, 0⟩, ⟨3874504117937213856737630, 0⟩)
  | .residual1 => (⟨3346755574331282760000000, 0⟩, ⟨3346758502975074560000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3346755574331282760000000, 0⟩, ⟨3346758502975074560000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22634234556912741880000000, 0⟩, ⟨22634260779896739340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk049_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk079 compactSamplesD5Chunk079_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk079 compactSamplesD5Chunk079_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk049_ledger : (compactLinkedCheck geometryD5Chunk049 priceD5Chunk049_scores priceD5Chunk049 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk049) 18139852800000000 544870854) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk049_checked : compactChargeCheck geometryD5Chunk049 priceD5Chunk049 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk049_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk049_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk049) 18139852800000000 544870854 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk049_ledger).2

end Goldbach.DS6.Finite
