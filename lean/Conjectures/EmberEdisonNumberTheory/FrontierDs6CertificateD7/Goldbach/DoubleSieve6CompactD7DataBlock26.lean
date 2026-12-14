import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock25
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock20
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock16

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock26 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk170 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 69843613858750000000⟩, ⟨0, 69843597115400000000⟩)
  | .score2 => (⟨0, 1396871620645029727750⟩, ⟨0, 1396871285778187115240⟩)
  | .score3 => (⟨1327028345192600000000, 0⟩, ⟨1327028663316250000000, 0⟩)
  | .score4 => (⟨6186700308425532182280, 0⟩, ⟨6186701791540561866750, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1396871285778187115240, 0⟩, ⟨1396871620645029727750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨139687194230800000000, 0⟩, ⟨139687227717500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk170_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk189 compactSamplesD7Chunk189_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk170_ledger : (compactLinkedCheck geometryD7Chunk170 priceD7Chunk170_scores priceD7Chunk170 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk170) 9330821018910720000000000000000 7783456106314980) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk170_checked : compactChargeCheck geometryD7Chunk170 priceD7Chunk170 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk170_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk170_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk170) 9330821018910720000000000000000 7783456106314980 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk170_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk172 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 144627061138180000000⟩, ⟨0, 144627022215410000000⟩)
  | .score2 => (⟨0, 2763982488446581846724⟩, ⟨0, 2763981744589562038738⟩)
  | .score3 => (⟨2603286399877380000000, 0⟩, ⟨2603287100487240000000, 0⟩)
  | .score4 => (⟨12818428263068368594514, 0⟩, ⟨12818431712829882053572, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2763981744589562038738, 0⟩, ⟨2763982488446581846724, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨289254044430820000000, 0⟩, ⟨289254122276360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk172_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk191 compactSamplesD7Chunk191_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk172_ledger : (compactLinkedCheck geometryD7Chunk172 priceD7Chunk172_scores priceD7Chunk172 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk172) 9330821018910720000000000000000 16124356008237960) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk172_checked : compactChargeCheck geometryD7Chunk172 priceD7Chunk172 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk172_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk172_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk172) 9330821018910720000000000000000 16124356008237960 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk172_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk171 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 515278484306200000000⟩, ⟨0, 515278281076550000000⟩)
  | .score2 => (⟨0, 2290125646513906724120⟩, ⟨0, 2290124743271392681030⟩)
  | .score3 => (⟨1545834843229650000000, 0⟩, ⟨1545835452918600000000, 0⟩)
  | .score4 => (⟨9088116699330529377210, 0⟩, ⟨9088120283752469508840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2290124743271392681030, 0⟩, ⟨2290125646513906724120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨206111312430620000000, 0⟩, ⟨206111393722480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk171_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk190 compactSamplesD7Chunk190_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk171_ledger : (compactLinkedCheck geometryD7Chunk171 priceD7Chunk171_scores priceD7Chunk171 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk171) 9330821018910720000000000000000 11505172503249180) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk171_checked : compactChargeCheck geometryD7Chunk171 priceD7Chunk171 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk171_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk171_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk171) 9330821018910720000000000000000 11505172503249180 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk171_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk173 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨296830636665810000000, 0⟩, ⟨296830739139840000000, 0⟩)
  | .score2 => (⟨0, 1583096345342830695168⟩, ⟨0, 1583095798814991780462⟩)
  | .score3 => (⟨2077814456660670000000, 0⟩, ⟨2077815173978880000000, 0⟩)
  | .score4 => (⟨8813433899094277141546, 0⟩, ⟨8813436941731991103744, 0⟩)
  | .residual1 => (⟨296830636665810000000, 0⟩, ⟨296830739139840000000, 0⟩)
  | .residual2 => (⟨1583095798814991780462, 0⟩, ⟨1583096345342830695168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨197887091110540000000, 0⟩, ⟨197887159426560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk173_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk192 compactSamplesD7Chunk192_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk173_ledger : (compactLinkedCheck geometryD7Chunk173 priceD7Chunk173_scores priceD7Chunk173 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk173) 9330821018910720000000000000000 11019843142077420) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk173_checked : compactChargeCheck geometryD7Chunk173 priceD7Chunk173 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk173_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk173_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk173) 9330821018910720000000000000000 11019843142077420 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk173_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk175 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 124184829427160000000⟩, ⟨0, 124184761652370000000⟩)
  | .score2 => (⟨0, 2262922413190377505080⟩, ⟨0, 2262921178183718094810⟩)
  | .score3 => (⟨2111140948090290000000, 0⟩, ⟨2111142100261720000000, 0⟩)
  | .score4 => (⟨11013017931811915868562, 0⟩, ⟨11013023942251261753816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2262921178183718094810, 0⟩, ⟨2262922413190377505080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248369523304740000000, 0⟩, ⟨248369658854320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk175_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk194 compactSamplesD7Chunk194_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk175_ledger : (compactLinkedCheck geometryD7Chunk175 priceD7Chunk175_scores priceD7Chunk175 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk175) 9330821018910720000000000000000 13856083654901040) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk175_checked : compactChargeCheck geometryD7Chunk175 priceD7Chunk175 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk175_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk175_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk175) 9330821018910720000000000000000 13856083654901040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk175_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk179 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨339863626449180000000, 0⟩, ⟨339863827464480000000, 0⟩)
  | .score2 => (⟨0, 1611205248398361498080⟩, ⟨0, 1611204295437557211780⟩)
  | .score3 => (⟨2152469634178140000000, 0⟩, ⟨2152470907275040000000, 0⟩)
  | .score4 => (⟨10102848943968917391852, 0⟩, ⟨10102854919386859418272, 0⟩)
  | .residual1 => (⟨339863626449180000000, 0⟩, ⟨339863827464480000000, 0⟩)
  | .residual2 => (⟨1611204295437557211780, 0⟩, ⟨1611205248398361498080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨226575750966120000000, 0⟩, ⟨226575884976320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk179_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk198 compactSamplesD7Chunk198_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk179_ledger : (compactLinkedCheck geometryD7Chunk179 priceD7Chunk179_scores priceD7Chunk179 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk179) 9330821018910720000000000000000 12635141370967500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk179_checked : compactChargeCheck geometryD7Chunk179 priceD7Chunk179 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk179_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk179_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk179) 9330821018910720000000000000000 12635141370967500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk179_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk180 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨541374315922020000000, 0⟩, ⟨541374569112090000000, 0⟩)
  | .score2 => (⟨0, 859323992762223942966⟩, ⟨0, 859323590873560725948⟩)
  | .score3 => (⟨1701462135754920000000, 0⟩, ⟨1701462931495140000000, 0⟩)
  | .score4 => (⟨6931369936850736595596, 0⟩, ⟨6931373178515492187582, 0⟩)
  | .residual1 => (⟨541374315922020000000, 0⟩, ⟨541374569112090000000, 0⟩)
  | .residual2 => (⟨859323590873560725948, 0⟩, ⟨859323992762223942966, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨154678375977720000000, 0⟩, ⟨154678448317740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk180_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk199 compactSamplesD7Chunk199_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk180_ledger : (compactLinkedCheck geometryD7Chunk180 priceD7Chunk180_scores priceD7Chunk180 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk180) 9330821018910720000000000000000 8614612065945900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk180_checked : compactChargeCheck geometryD7Chunk180 priceD7Chunk180 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk180_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk180_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk180) 9330821018910720000000000000000 8614612065945900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk180_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk176 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨408160905697350000000, 0⟩, ⟨408161080336830000000, 0⟩)
  | .score2 => (⟨0, 2055921211922605473098⟩, ⟨0, 2055920332257618613410⟩)
  | .score3 => (⟨2721072704649000000000, 0⟩, ⟨2721073868912200000000, 0⟩)
  | .score4 => (⟨12126047857592608479150, 0⟩, ⟨12126053045954998764870, 0⟩)
  | .residual1 => (⟨408160905697350000000, 0⟩, ⟨408161080336830000000, 0⟩)
  | .residual2 => (⟨2055920332257618613410, 0⟩, ⟨2055921211922605473098, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨272107270464900000000, 0⟩, ⟨272107386891220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk176_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk195 compactSamplesD7Chunk195_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk176_ledger : (compactLinkedCheck geometryD7Chunk176 priceD7Chunk176_scores priceD7Chunk176 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk176) 9330821018910720000000000000000 15159195928863000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk176_checked : compactChargeCheck geometryD7Chunk176 priceD7Chunk176 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk176_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk176_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk176) 9330821018910720000000000000000 15159195928863000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk176_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk184 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 578110735242600000000⟩, ⟨0, 578110035980540000000⟩)
  | .score2 => (⟨0, 1082810202651290276700⟩, ⟨0, 1082808892922813123930⟩)
  | .score3 => (⟨330348591988880000000, 0⟩, ⟨330348991567200000000, 0⟩)
  | .score4 => (⟨3621052474206005861434, 0⟩, ⟨3621056854106811746460, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1082808892922813123930, 0⟩, ⟨1082810202651290276700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨82587147997220000000, 0⟩, ⟨82587247891800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk184_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk203 compactSamplesD7Chunk203_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk184_ledger : (compactLinkedCheck geometryD7Chunk184 priceD7Chunk184_scores priceD7Chunk184 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk184) 9330821018910720000000000000000 4587449167559160) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk184_checked : compactChargeCheck geometryD7Chunk184 priceD7Chunk184 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk184_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk184_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk184) 9330821018910720000000000000000 4587449167559160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk184_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk185 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1162399735907000000000⟩, ⟨0, 1162399398684800000000⟩)
  | .score2 => (⟨0, 2686433862883979233260⟩, ⟨0, 2686433083526319891264⟩)
  | .score3 => (⟨1278639338553280000000, 0⟩, ⟨1278639709497700000000, 0⟩)
  | .score4 => (⟨10244795918026269452224, 0⟩, ⟨10244798890130885074660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2686433083526319891264, 0⟩, ⟨2686433862883979233260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨232479879736960000000, 0⟩, ⟨232479947181400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk185_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk204 compactSamplesD7Chunk204_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk185_ledger : (compactLinkedCheck geometryD7Chunk185 priceD7Chunk185_scores priceD7Chunk185 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk185) 9330821018910720000000000000000 12904161705802080) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk185_checked : compactChargeCheck geometryD7Chunk185 priceD7Chunk185 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk185_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk185_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk185) 9330821018910720000000000000000 12904161705802080 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk185_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk188 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1690376570943240000000⟩, ⟨0, 1690376439718140000000⟩)
  | .score2 => (⟨0, 5384159787938530276972⟩, ⟨0, 5384159369962489474442⟩)
  | .score3 => (⟨3662482286055970000000, 0⟩, ⟨3662482570377020000000, 0⟩)
  | .score4 => (⟨24969940838390076758026, 0⟩, ⟨24969942776823970251116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5384159369962489474442, 0⟩, ⟨5384159787938530276972, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨563458813239380000000, 0⟩, ⟨563458856981080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk188_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk207 compactSamplesD7Chunk207_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk188_ledger : (compactLinkedCheck geometryD7Chunk188 priceD7Chunk188_scores priceD7Chunk188 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk188) 9330821018910720000000000000000 31253958376038720) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk188_checked : compactChargeCheck geometryD7Chunk188 priceD7Chunk188 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk188_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk188_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk188) 9330821018910720000000000000000 31253958376038720 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk188_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk186 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1250965020265980000000⟩, ⟨0, 1250964867504420000000⟩)
  | .score2 => (⟨0, 4169881441041401583298⟩, ⟨0, 4169880931836440909742⟩)
  | .score3 => (⟨2918918024176980000000, 0⟩, ⟨2918918380620620000000, 0⟩)
  | .score4 => (⟨18468275430773480703174, 0⟩, ⟨18468277686026716505706, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4169880931836440909742, 0⟩, ⟨4169881441041401583298, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨416988289168140000000, 0⟩, ⟨416988340088660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk186_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk205 compactSamplesD7Chunk205_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk186_ledger : (compactLinkedCheck geometryD7Chunk186 priceD7Chunk186_scores priceD7Chunk186 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk186) 9330821018910720000000000000000 23131316137653360) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk186_checked : compactChargeCheck geometryD7Chunk186 priceD7Chunk186 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk186_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk186_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk186) 9330821018910720000000000000000 23131316137653360 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk186_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk189 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1048341105297220000000⟩, ⟨0, 1048340976040760000000⟩)
  | .score2 => (⟨0, 8386723915174565103066⟩, ⟨0, 8386722881123492608428⟩)
  | .score3 => (⟨8386727808326080000000, 0⟩, ⟨8386728842377760000000, 0⟩)
  | .score4 => (⟨46690685300366698640324, 0⟩, ⟨46690691057150831692078, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8386722881123492608428, 0⟩, ⟨8386723915174565103066, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1048340976040760000000, 0⟩, ⟨1048341105297220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk189_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk208 compactSamplesD7Chunk208_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk189_ledger : (compactLinkedCheck geometryD7Chunk189 priceD7Chunk189_scores priceD7Chunk189 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk189) 9330821018910720000000000000000 58114537884375840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk189_checked : compactChargeCheck geometryD7Chunk189 priceD7Chunk189 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk189_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk189_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk189) 9330821018910720000000000000000 58114537884375840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk189_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk190 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 596884709152820000000⟩, ⟨0, 596884663782860000000⟩)
  | .score2 => (⟨0, 5040356934293026574954⟩, ⟨0, 5040356551169135163542⟩)
  | .score3 => (⟨5073519642154310000000, 0⟩, ⟨5073520027798970000000, 0⟩)
  | .score4 => (⟨26568468257363030037418, 0⟩, ⟨26568470276865984692566, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5040356551169135163542, 0⟩, ⟨5040356934293026574954, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨596884663782860000000, 0⟩, ⟨596884709152820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk190_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk209 compactSamplesD7Chunk209_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk190_ledger : (compactLinkedCheck geometryD7Chunk190 priceD7Chunk190_scores priceD7Chunk190 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk190) 9330821018910720000000000000000 33089144925765600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk190_checked : compactChargeCheck geometryD7Chunk190 priceD7Chunk190 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk190_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk190_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk190) 9330821018910720000000000000000 33089144925765600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk190_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk192 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 957989877589540000000⟩, ⟨0, 957989723621840000000⟩)
  | .score2 => (⟨0, 7238141281812538777586⟩, ⟨0, 7238140118501744471656⟩)
  | .score3 => (⟨7184922927163800000000, 0⟩, ⟨7184924081921550000000, 0⟩)
  | .score4 => (⟨42691359241791427079640, 0⟩, ⟨42691366103128485562590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7238140118501744471656, 0⟩, ⟨7238141281812538777586, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨957989723621840000000, 0⟩, ⟨957989877589540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk192_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk211 compactSamplesD7Chunk211_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk192_ledger : (compactLinkedCheck geometryD7Chunk192 priceD7Chunk192_scores priceD7Chunk192 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk192) 9330821018910720000000000000000 53114657817362400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk192_checked : compactChargeCheck geometryD7Chunk192 priceD7Chunk192 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk192_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk192_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk192) 9330821018910720000000000000000 53114657817362400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk192_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk194 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)
  | .score2 => (⟨0, 2057170604775264955074⟩, ⟨0, 2057170405714758889884⟩)
  | .score3 => (⟨2986217180972400000000, 0⟩, ⟨2986217469931400000000, 0⟩)
  | .score4 => (⟨13358579324035528682940, 0⟩, ⟨13358580616668143447090, 0⟩)
  | .residual1 => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)
  | .residual2 => (⟨2057170405714758889884, 0⟩, ⟨2057170604775264955074, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk194_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk213 compactSamplesD7Chunk213_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk194_ledger : (compactLinkedCheck geometryD7Chunk194 priceD7Chunk194_scores priceD7Chunk194 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk194) 9330821018910720000000000000000 16544150605017000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk194_checked : compactChargeCheck geometryD7Chunk194 priceD7Chunk194 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk194_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk194_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk194) 9330821018910720000000000000000 16544150605017000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk194_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk195 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 402773150913260000000⟩, ⟨0, 402773052064460000000⟩)
  | .score2 => (⟨0, 2864162771484764122190⟩, ⟨0, 2864162068560419924990⟩)
  | .score3 => (⟨2819411364451220000000, 0⟩, ⟨2819412056392820000000, 0⟩)
  | .score4 => (⟨17959359226914934001866, 0⟩, ⟨17959363634511468204346, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2864162068560419924990, 0⟩, ⟨2864162771484764122190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨402773052064460000000, 0⟩, ⟨402773150913260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk195_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk214 compactSamplesD7Chunk214_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk195_ledger : (compactLinkedCheck geometryD7Chunk195 priceD7Chunk195_scores priceD7Chunk195 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk195) 9330821018910720000000000000000 22344540932695800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk195_checked : compactChargeCheck geometryD7Chunk195 priceD7Chunk195 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk195_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk195_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk195) 9330821018910720000000000000000 22344540932695800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk195_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk200 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 489848862557400000000⟩, ⟨0, 489848205326760000000⟩)
  | .score2 => (⟨0, 3374512040674758197340⟩, ⟨0, 3374507513089052268516⟩)
  | .score3 => (⟨3918785642614080000000, 0⟩, ⟨3918790900459200000000, 0⟩)
  | .score4 => (⟨21912927664099613061060, 0⟩, ⟨21912957064732944651900, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3374507513089052268516, 0⟩, ⟨3374512040674758197340, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨489848205326760000000, 0⟩, ⟨489848862557400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk200_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk219 compactSamplesD7Chunk219_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk200_ledger : (compactLinkedCheck geometryD7Chunk200 priceD7Chunk200_scores priceD7Chunk200 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk200) 9330821018910720000000000000000 27046368428184000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk200_checked : compactChargeCheck geometryD7Chunk200 priceD7Chunk200 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk200_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk200_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk200) 9330821018910720000000000000000 27046368428184000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk200_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk196 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)
  | .score2 => (⟨0, 3006848092984297647468⟩, ⟨0, 3006847592430606000702⟩)
  | .score3 => (⟨4600480671621630000000, 0⟩, ⟨4600481437469420000000, 0⟩)
  | .score4 => (⟨24253463105416023836454, 0⟩, ⟨24253467142920459776636, 0⟩)
  | .residual1 => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)
  | .residual2 => (⟨3006847592430606000702, 0⟩, ⟨3006848092984297647468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk196_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk215 compactSamplesD7Chunk215_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk196_ledger : (compactLinkedCheck geometryD7Chunk196 priceD7Chunk196_scores priceD7Chunk196 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk196) 9330821018910720000000000000000 30000583674927600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk196_checked : compactChargeCheck geometryD7Chunk196 priceD7Chunk196 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk196_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk196_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk196) 9330821018910720000000000000000 30000583674927600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk196_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk202 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2195668987193520000000⟩, ⟨0, 2195668582915350000000⟩)
  | .score2 => (⟨0, 8132100545270032340112⟩, ⟨0, 8132099047944731544210⟩)
  | .score3 => (⟨8782674331661400000000, 0⟩, ⟨8782675948774080000000, 0⟩)
  | .score4 => (⟨65594134110895465656170, 0⟩, ⟨65594146188436086963024, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8132099047944731544210, 0⟩, ⟨8132100545270032340112, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1463779055276900000000, 0⟩, ⟨1463779324795680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk202_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk221 compactSamplesD7Chunk221_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk202_ledger : (compactLinkedCheck geometryD7Chunk202 priceD7Chunk202_scores priceD7Chunk202 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk202) 9330821018910720000000000000000 80799986587831000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk202_checked : compactChargeCheck geometryD7Chunk202 priceD7Chunk202 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk202_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk202_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk202) 9330821018910720000000000000000 80799986587831000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk202_ledger).2

end Goldbach.DS6.Finite
