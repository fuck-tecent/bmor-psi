import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock15
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock17
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock9
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock16
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock18
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock10
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock11
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock19
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock12
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock13
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock20
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock14
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock21

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock24 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk219 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 400699921951020000000⟩, ⟨0, 400699822697580000000⟩)
  | .score2 => (⟨0, 979488105957053116826⟩, ⟨0, 979487863337679791354⟩)
  | .score3 => (⟨1024010635743825405690, 0⟩, ⟨1024010889391499891610, 0⟩)
  | .score4 => (⟨4849209055816083226898, 0⟩, ⟨4849210256966302931762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨979487863337679791354, 0⟩, ⟨979488105957053116826, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨133566607565860000000, 0⟩, ⟨133566640650340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk219_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk247 compactSamplesD7Chunk247_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk248 compactSamplesD7Chunk248_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk219_ledger : (compactLinkedCheck geometryD7Chunk219 priceD7Chunk219_scores priceD7Chunk219 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk219) 9330821018910720000000000000000 7354654751398500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk219_checked : compactChargeCheck geometryD7Chunk219 priceD7Chunk219 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk219_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk219_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk219) 9330821018910720000000000000000 7354654751398500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk219_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk220 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 143624274841460000000⟩, ⟨0, 143624232584700000000⟩)
  | .score2 => (⟨0, 214296447926795138078⟩, ⟨0, 214296384877052475210⟩)
  | .score3 => (⟨116267232482275414650, 0⟩, ⟨116267266690127741870, 0⟩)
  | .score4 => (⟨734730642698675914170, 0⟩, ⟨734730858869275223406, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨214296384877052475210, 0⟩, ⟨214296447926795138078, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20517747512100000000, 0⟩, ⟨20517753548780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk220_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk249 compactSamplesD7Chunk249_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk220_ledger : (compactLinkedCheck geometryD7Chunk220 priceD7Chunk220_scores priceD7Chunk220 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk220) 9330821018910720000000000000000 1131485346369000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk220_checked : compactChargeCheck geometryD7Chunk220 priceD7Chunk220 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk220_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk220_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk220) 9330821018910720000000000000000 1131485346369000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk220_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk221 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 246057260803700000000⟩, ⟨0, 246057199769000000000⟩)
  | .score2 => (⟨0, 437434914334093294530⟩, ⟨0, 437434805828013536100⟩)
  | .score3 => (⟨328076258156760007700, 0⟩, ⟨328076339536357973210, 0⟩)
  | .score4 => (⟨1774443144717381952300, 0⟩, ⟨1774443584869529934790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨437434805828013536100, 0⟩, ⟨437434914334093294530, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨49211439953800000000, 0⟩, ⟨49211452160740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk221_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk250 compactSamplesD7Chunk250_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk221_ledger : (compactLinkedCheck geometryD7Chunk221 priceD7Chunk221_scores priceD7Chunk221 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk221) 9330821018910720000000000000000 2715564831285600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk221_checked : compactChargeCheck geometryD7Chunk221 priceD7Chunk221 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk221_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk221_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk221) 9330821018910720000000000000000 2715564831285600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk221_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk222 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 221321338429560000000⟩, ⟨0, 221321274460860000000⟩)
  | .score2 => (⟨0, 541007389097390987428⟩, ⟨0, 541007232729552185618⟩)
  | .score3 => (⟨565598800215460307730, 0⟩, ⟨565598963691023420580, 0⟩)
  | .score4 => (⟨2678396813692527883466, 0⟩, ⟨2678397587832125052436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨541007232729552185618, 0⟩, ⟨541007389097390987428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨73773758153620000000, 0⟩, ⟨73773779476520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk222_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk251 compactSamplesD7Chunk251_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk222_ledger : (compactLinkedCheck geometryD7Chunk222 priceD7Chunk222_scores priceD7Chunk222 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk222) 9330821018910720000000000000000 4073347246928400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk222_checked : compactChargeCheck geometryD7Chunk222 priceD7Chunk222 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk222_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk222_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk222) 9330821018910720000000000000000 4073347246928400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk222_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk223 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 123350198910300000000⟩, ⟨0, 123350138968500000000⟩)
  | .score2 => (⟨0, 219289134233136512070⟩, ⟨0, 219289027669989127650⟩)
  | .score3 => (⟨164466847846328701050, 0⟩, ⟨164466927768726702990, 0⟩)
  | .score4 => (⟨889540353617268838950, 0⟩, ⟨889540785887961149010, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨219289027669989127650, 0⟩, ⟨219289134233136512070, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24670027793700000000, 0⟩, ⟨24670039782060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk223_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk252 compactSamplesD7Chunk252_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk223_ledger : (compactLinkedCheck geometryD7Chunk223 priceD7Chunk223_scores priceD7Chunk223 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk223) 9330821018910720000000000000000 1357782415642800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk223_checked : compactChargeCheck geometryD7Chunk223 priceD7Chunk223 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk223_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk223_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk223) 9330821018910720000000000000000 1357782415642800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk223_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk224 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 197213312284960000000⟩, ⟨0, 197213258906320000000⟩)
  | .score2 => (⟨0, 646355187469363679528⟩, ⟨0, 646355014087961171656⟩)
  | .score3 => (⟨805166853159861229480, 0⟩, ⟨805167068222670167320, 0⟩)
  | .score4 => (⟨3591713287368856247832, 0⟩, ⟨3591714248045648822656, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨646355014087961171656, 0⟩, ⟨646355187469363679528, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨98593472623120000000, 0⟩, ⟨98593498996080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk224_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk253 compactSamplesD7Chunk253_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk254 compactSamplesD7Chunk254_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk224_ledger : (compactLinkedCheck geometryD7Chunk224 priceD7Chunk224_scores priceD7Chunk224 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk224) 9330821018910720000000000000000 5431129662571200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk224_checked : compactChargeCheck geometryD7Chunk224 priceD7Chunk224 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk224_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk224_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk224) 9330821018910720000000000000000 5431129662571200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk224_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk225 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 156015756047080000000⟩, ⟨0, 156015678877740000000⟩)
  | .score2 => (⟨0, 654441570789821413124⟩, ⟨0, 654441301201310531762⟩)
  | .score3 => (⟨899335266883571683170, 0⟩, ⟨899335612507078030900, 0⟩)
  | .score4 => (⟨3891188144743733827394, 0⟩, ⟨3891189672463983273868, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨654441301201310531762, 0⟩, ⟨654441570789821413124, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨106619249900980000000, 0⟩, ⟨106619291814600000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk225_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk255 compactSamplesD7Chunk255_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk256 compactSamplesD7Chunk256_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk225_ledger : (compactLinkedCheck geometryD7Chunk225 priceD7Chunk225_scores priceD7Chunk225 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk225) 9330821018910720000000000000000 5883723801118800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk225_checked : compactChargeCheck geometryD7Chunk225 priceD7Chunk225 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk225_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk225_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk225) 9330821018910720000000000000000 5883723801118800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk225_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 516994146103280000000⟩, ⟨0, 516994004835440000000⟩)
  | .score2 => (⟨0, 2527526283081767563910⟩, ⟨0, 2527525592439172777430⟩)
  | .score3 => (⟨1550982014506320000000, 0⟩, ⟨1550982438309840000000, 0⟩)
  | .score4 => (⟨6663476984880186733130, 0⟩, ⟨6663478805665324934810, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2527525592439172777430, 0⟩, ⟨2527526283081767563910, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨129248501208860000000, 0⟩, ⟨129248536525820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk016_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk024 compactSamplesD7Chunk024_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk016_ledger : (compactLinkedCheck geometryD7Chunk016 priceD7Chunk016_scores priceD7Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk016) 9330821018910720000000000000000 7262137305208800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk016_checked : compactChargeCheck geometryD7Chunk016 priceD7Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk016_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk016) 9330821018910720000000000000000 7262137305208800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk016_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 388369951368000000000⟩, ⟨0, 388369923090600000000⟩)
  | .score2 => (⟨0, 3409024146961734042000⟩, ⟨0, 3409023898749072187650⟩)
  | .score3 => (⟨2621496980861550000000, 0⟩, ⟨2621497171734000000000, 0⟩)
  | .score4 => (⟨10054463829725976426810, 0⟩, ⟨10054464561796300606800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3409023898749072187650, 0⟩, ⟨3409024146961734042000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨194184961545300000000, 0⟩, ⟨194184975684000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk017_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk025 compactSamplesD7Chunk025_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk017_ledger : (compactLinkedCheck geometryD7Chunk017 priceD7Chunk017_scores priceD7Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk017) 9330821018910720000000000000000 10893205957813200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk017_checked : compactChargeCheck geometryD7Chunk017 priceD7Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk017_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk017) 9330821018910720000000000000000 10893205957813200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk017_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 4032463370163689878830⟩, ⟨0, 4032463069851965257950⟩)
  | .score3 => (⟨3888447795388500000000, 0⟩, ⟨3888448084974900000000, 0⟩)
  | .score4 => (⟨13479949739125284438410, 0⟩, ⟨13479950743024609450234, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4032463069851965257950, 0⟩, ⟨4032463370163689878830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨259229853025900000000, 0⟩, ⟨259229872331660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk018_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk026 compactSamplesD7Chunk026_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk018_ledger : (compactLinkedCheck geometryD7Chunk018 priceD7Chunk018_scores priceD7Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk018) 9330821018910720000000000000000 14524274610417600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk018_checked : compactChargeCheck geometryD7Chunk018 priceD7Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk018_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk018) 9330821018910720000000000000000 14524274610417600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk018_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk226 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 57639138808400000000⟩, ⟨0, 57639091621820000000⟩)
  | .score2 => (⟨0, 333025877242167335720⟩, ⟨0, 333025604608805293406⟩)
  | .score3 => (⟨499538784449258063030, 0⟩, ⟨499539193399610198600, 0⟩)
  | .score4 => (⟨2106914287903061950482, 0⟩, ⟨2106916012740785826840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨333025604608805293406, 0⟩, ⟨333025877242167335720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57639091621820000000, 0⟩, ⟨57639138808400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk226_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk257 compactSamplesD7Chunk257_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk258 compactSamplesD7Chunk258_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk226_ledger : (compactLinkedCheck geometryD7Chunk226 priceD7Chunk226_scores priceD7Chunk226 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk226) 9330821018910720000000000000000 3168158969833200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk226_checked : compactChargeCheck geometryD7Chunk226 priceD7Chunk226 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk226_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk226_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk226) 9330821018910720000000000000000 3168158969833200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk226_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk227 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨42845355707100000000, 0⟩, ⟨42845404192140000000, 0⟩)
  | .score2 => (⟨0, 366336601457977384348⟩, ⟨0, 366336349655826410220⟩)
  | .score3 => (⟨754134328560636686780, 0⟩, ⟨754134766978648605940, 0⟩)
  | .score4 => (⟨2937031528912686914980, 0⟩, ⟨2937033305731197037656, 0⟩)
  | .residual1 => (⟨61388782928560000000, 0⟩, ⟨61388801142900000000, 0⟩)
  | .residual2 => (⟨366336349655826410220, 0⟩, ⟨366336601457977384348, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨79932179879320000000, 0⟩, ⟨79932228364360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk227_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk259 compactSamplesD7Chunk259_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk260 compactSamplesD7Chunk260_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk227_ledger : (compactLinkedCheck geometryD7Chunk227 priceD7Chunk227_scores priceD7Chunk227 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk227) 9330821018910720000000000000000 4412792850839100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk227_checked : compactChargeCheck geometryD7Chunk227 priceD7Chunk227 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk227_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk227_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk227) 9330821018910720000000000000000 4412792850839100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk227_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk228 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)
  | .score2 => (⟨0, 130488720159976523838⟩, ⟨0, 130488632362421670852⟩)
  | .score3 => (⟨298750604709140749540, 0⟩, ⟨298750805719543950510, 0⟩)
  | .score4 => (⟨1137361524588374313284, 0⟩, ⟨1137362289847071832446, 0⟩)
  | .residual1 => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)
  | .residual2 => (⟨130488632362421670852, 0⟩, ⟨130488720159976523838, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk228_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk261 compactSamplesD7Chunk261_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk262 compactSamplesD7Chunk262_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk228_ledger : (compactLinkedCheck geometryD7Chunk228 priceD7Chunk228_scores priceD7Chunk228 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk228) 9330821018910720000000000000000 1697228019553500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk228_checked : compactChargeCheck geometryD7Chunk228 priceD7Chunk228 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk228_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk228_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk228) 9330821018910720000000000000000 1697228019553500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk228_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk229 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨45443484173140000000, 0⟩, ⟨45443532960280000000, 0⟩)
  | .score2 => (⟨0, 26616689676181055596⟩, ⟨0, 26616657362898706098⟩)
  | .score3 => (⟨136318091521498457570, 0⟩, ⟨136318244723049448940, 0⟩)
  | .score4 => (⟨460155911915887862146, 0⟩, ⟨460156433351065370492, 0⟩)
  | .residual1 => (⟨45443484173140000000, 0⟩, ⟨45443532960280000000, 0⟩)
  | .residual2 => (⟨26616657362898706098, 0⟩, ⟨26616689676181055596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12392329254580000000, 0⟩, ⟨12392343306360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk229_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk263 compactSamplesD7Chunk263_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk264 compactSamplesD7Chunk264_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk229_ledger : (compactLinkedCheck geometryD7Chunk229 priceD7Chunk229_scores priceD7Chunk229 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk229) 9330821018910720000000000000000 678891207821400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk229_checked : compactChargeCheck geometryD7Chunk229 priceD7Chunk229 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk229_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk229_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk229) 9330821018910720000000000000000 678891207821400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk229_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk230 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 457723456455760000000⟩, ⟨0, 457723373632020000000⟩)
  | .score2 => (⟨0, 569051308836010426360⟩, ⟨0, 569051204205017196050⟩)
  | .score3 => (⟨276259718841713007490, 0⟩, ⟨276259772772571061720, 0⟩)
  | .score4 => (⟨2227145506068799466370, 0⟩, ⟨2227145926890218915080, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨569051204205017196050, 0⟩, ⟨569051308836010426360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨61851601955060000000, 0⟩, ⟨61851613629680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk230_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk265 compactSamplesD7Chunk265_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk266 compactSamplesD7Chunk266_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk230_ledger : (compactLinkedCheck geometryD7Chunk230 priceD7Chunk230_scores priceD7Chunk230 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk230) 9330821018910720000000000000000 3394456039107000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk230_checked : compactChargeCheck geometryD7Chunk230 priceD7Chunk230 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk230_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk230_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk230) 9330821018910720000000000000000 3394456039107000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk230_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk231 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 791338759832580000000⟩, ⟨0, 791338580915300000000⟩)
  | .score2 => (⟨0, 1126477041662049759174⟩, ⟨0, 1126476781244445768038⟩)
  | .score3 => (⟨815875936606933364830, 0⟩, ⟨815876134651540830750, 0⟩)
  | .score4 => (⟨5379870431353739797706, 0⟩, ⟨5379871709112736029018, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1126476781244445768038, 0⟩, ⟨1126477041662049759174, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨148352479811020000000, 0⟩, ⟨148352515015500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk231_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk267 compactSamplesD7Chunk267_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk268 compactSamplesD7Chunk268_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk231_ledger : (compactLinkedCheck geometryD7Chunk231 priceD7Chunk231_scores priceD7Chunk231 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk231) 9330821018910720000000000000000 8146694493856800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk231_checked : compactChargeCheck geometryD7Chunk231 priceD7Chunk231 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk231_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk231_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk231) 9330821018910720000000000000000 8146694493856800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk231_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk232 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1237432414950060000000⟩, ⟨0, 1237432099794240000000⟩)
  | .score2 => (⟨0, 2155760182464005991442⟩, ⟨0, 2155759634604851740624⟩)
  | .score3 => (⟨2210592875248467015920, 0⟩, ⟨2210593435453412367290, 0⟩)
  | .score4 => (⟨12639271103938416023328, 0⟩, ⟨12639274310312331792414, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2155759634604851740624, 0⟩, ⟨2155760182464005991442, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨346445997904480000000, 0⟩, ⟨346446085796260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk232_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk269 compactSamplesD7Chunk269_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk270 compactSamplesD7Chunk270_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk232_ledger : (compactLinkedCheck geometryD7Chunk232 priceD7Chunk232_scores priceD7Chunk232 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk232) 9330821018910720000000000000000 19008953818999200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk232_checked : compactChargeCheck geometryD7Chunk232 priceD7Chunk232 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk232_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk232_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk232) 9330821018910720000000000000000 19008953818999200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk232_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk233 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 926846289348180000000⟩, ⟨0, 926846075950200000000⟩)
  | .score2 => (⟨0, 1699595946443620400822⟩, ⟨0, 1699595540440856783700⟩)
  | .score3 => (⟨1857082235379548556900, 0⟩, ⟨1857082697776510276030, 0⟩)
  | .score4 => (⟨10377230125414878377100, 0⟩, ⟨10377232672119622170594, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1699595540440856783700, 0⟩, ⟨1699595946443620400822, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨284143508658600000000, 0⟩, ⟨284143578343820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk233_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk271 compactSamplesD7Chunk271_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk272 compactSamplesD7Chunk272_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk233_ledger : (compactLinkedCheck geometryD7Chunk233 priceD7Chunk233_scores priceD7Chunk233 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk233) 9330821018910720000000000000000 15614497779892200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk233_checked : compactChargeCheck geometryD7Chunk233 priceD7Chunk233 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk233_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk233_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk233) 9330821018910720000000000000000 15614497779892200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk233_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk234 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 632267122296480000000⟩, ⟨0, 632266995609720000000⟩)
  | .score2 => (⟨0, 1217698699224145609328⟩, ⟨0, 1217698455235019145492⟩)
  | .score3 => (⟨1405037732895655799460, 0⟩, ⟨1405038014421782094640, 0⟩)
  | .score4 => (⟨7703870928200438070924, 0⟩, ⟨7703872471818014393616, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1217698455235019145492, 0⟩, ⟨1217698699224145609328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210755665203240000000, 0⟩, ⟨210755707432160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk234_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk273 compactSamplesD7Chunk273_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk274 compactSamplesD7Chunk274_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk234_ledger : (compactLinkedCheck geometryD7Chunk234 priceD7Chunk234_scores priceD7Chunk234 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk234) 9330821018910720000000000000000 11541150532963800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk234_checked : compactChargeCheck geometryD7Chunk234 priceD7Chunk234 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk234_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk234_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk234) 9330821018910720000000000000000 11541150532963800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk234_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk235 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 296770388897940000000⟩, ⟨0, 296770333087340000000⟩)
  | .score2 => (⟨0, 996451518091732682642⟩, ⟨0, 996451294330684947618⟩)
  | .score3 => (⟨1666901028204115541610, 0⟩, ⟨1666901427910046814850, 0⟩)
  | .score4 => (⟨8171016046400489550206, 0⟩, ⟨8171017972924042144194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨996451294330684947618, 0⟩, ⟨996451518091732682642, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨222279946750340000000, 0⟩, ⟨222279999110900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk235_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk275 compactSamplesD7Chunk275_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk276 compactSamplesD7Chunk276_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk235_ledger : (compactLinkedCheck geometryD7Chunk235 priceD7Chunk235_scores priceD7Chunk235 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk235) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk235_checked : compactChargeCheck geometryD7Chunk235 priceD7Chunk235 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk235_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk235_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk235) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk235_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 327081927769680000000⟩, ⟨0, 327081794267880000000⟩)
  | .score2 => (⟨0, 1175071835279448268140⟩, ⟨0, 1175071355661982977990⟩)
  | .score3 => (⟨572393139968790000000, 0⟩, ⟨572393373596940000000, 0⟩)
  | .score4 => (⟨2798365915116195140934, 0⟩, ⟨2798367057298038562924, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1175071355661982977990, 0⟩, ⟨1175071835279448268140, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨54513632377980000000, 0⟩, ⟨54513654628280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk019_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk027 compactSamplesD7Chunk027_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk019_ledger : (compactLinkedCheck geometryD7Chunk019 priceD7Chunk019_scores priceD7Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk019) 9330821018910720000000000000000 3071990848289580) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk019_checked : compactChargeCheck geometryD7Chunk019 priceD7Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk019_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk019) 9330821018910720000000000000000 3071990848289580 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk019_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 437125356740880000000⟩, ⟨0, 437125317832320000000⟩)
  | .score2 => (⟨0, 2137056747144198563610⟩, ⟨0, 2137056556924621073040⟩)
  | .score3 => (⟨1311375953496960000000, 0⟩, ⟨1311376070222640000000, 0⟩)
  | .score4 => (⟨5634058553176533782640, 0⟩, ⟨5634059054664542637510, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2137056556924621073040, 0⟩, ⟨2137056747144198563610, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨109281329458080000000, 0⟩, ⟨109281339185220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk020_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk028 compactSamplesD7Chunk028_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk020_ledger : (compactLinkedCheck geometryD7Chunk020 priceD7Chunk020_scores priceD7Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk020) 9330821018910720000000000000000 6143981696579160) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk020_checked : compactChargeCheck geometryD7Chunk020 priceD7Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk020_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk020) 9330821018910720000000000000000 6143981696579160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk020_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk236 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 111668851235180000000⟩, ⟨0, 111668831646460000000⟩)
  | .score2 => (⟨0, 471490200223843858686⟩, ⟨0, 471490117516003554342⟩)
  | .score3 => (⟨856127690678054725590, 0⟩, ⟨856127840858238127470, 0⟩)
  | .score4 => (⟨4109589541845677888614, 0⟩, ⟨4109590262741541696062, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨471490117516003554342, 0⟩, ⟨471490200223843858686, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨111668831646460000000, 0⟩, ⟨111668851235180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk236_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk277 compactSamplesD7Chunk277_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk278 compactSamplesD7Chunk278_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk236_ledger : (compactLinkedCheck geometryD7Chunk236 priceD7Chunk236_scores priceD7Chunk236 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk236) 9330821018910720000000000000000 6110020870392600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk236_checked : compactChargeCheck geometryD7Chunk236 priceD7Chunk236 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk236_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk236_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk236) 9330821018910720000000000000000 6110020870392600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk236_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk237 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨62208941890140000000, 0⟩, ⟨62208944164580000000, 0⟩)
  | .score2 => (⟨0, 80150397542634135474⟩, ⟨0, 80150394081467753150⟩)
  | .score3 => (⟨335857509103523448070, 0⟩, ⟨335857522641336528330, 0⟩)
  | .score4 => (⟨1385655494397664450410, 0⟩, ⟨1385655550749004035958, 0⟩)
  | .residual1 => (⟨62208941890140000000, 0⟩, ⟨62208944164580000000, 0⟩)
  | .residual2 => (⟨80150394081467753150, 0⟩, ⟨80150397542634135474, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨37316699311580000000, 0⟩, ⟨37316700830020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk237_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk279 compactSamplesD7Chunk279_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk280 compactSamplesD7Chunk280_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk237_ledger : (compactLinkedCheck geometryD7Chunk237 priceD7Chunk237_scores priceD7Chunk237 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk237) 9330821018910720000000000000000 2036673623464200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk237_checked : compactChargeCheck geometryD7Chunk237 priceD7Chunk237 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk237_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk237_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk237) 9330821018910720000000000000000 2036673623464200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk237_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk238 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2160630463245720000000⟩, ⟨0, 2160628737641580000000⟩)
  | .score2 => (⟨0, 3040884061691759477748⟩, ⟨0, 3040881633066311777322⟩)
  | .score3 => (⟨4081187495510276797690, 0⟩, ⟨4081190754984667597460, 0⟩)
  | .score4 => (⟨26504851094393827191274, 0⟩, ⟨26504872262713947052916, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3040881633066311777322, 0⟩, ⟨3040884061691759477748, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨720209579213860000000, 0⟩, ⟨720210154415240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk238_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk281 compactSamplesD7Chunk281_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk238_ledger : (compactLinkedCheck geometryD7Chunk238 priceD7Chunk238_scores priceD7Chunk238 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk238) 9330821018910720000000000000000 39558363582402000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk238_checked : compactChargeCheck geometryD7Chunk238 priceD7Chunk238 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk238_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk238_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk238) 9330821018910720000000000000000 39558363582402000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk238_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk239 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 746416405660620000000⟩, ⟨0, 746416268841520000000⟩)
  | .score2 => (⟨0, 1003459899034475900082⟩, ⟨0, 1003459708321997653784⟩)
  | .score3 => (⟨1231380077254447542840, 0⟩, ⟨1231380328680753438130, 0⟩)
  | .score4 => (⟨8230461153017785345608, 0⟩, ⟨8230462795044427300714, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1003459708321997653784, 0⟩, ⟨1003459899034475900082, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨223896034742960000000, 0⟩, ⟨223896079371220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk239_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk282 compactSamplesD7Chunk282_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk283 compactSamplesD7Chunk283_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk239_ledger : (compactLinkedCheck geometryD7Chunk239 priceD7Chunk239_scores priceD7Chunk239 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk239) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk239_checked : compactChargeCheck geometryD7Chunk239 priceD7Chunk239 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk239_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk239_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk239) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk239_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk240 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 274208021811940000000⟩, ⟨0, 274208009979900000000⟩)
  | .score2 => (⟨0, 448732967382066439094⟩, ⟨0, 448732948020570856122⟩)
  | .score3 => (⟨756261257545283178810, 0⟩, ⟨756261290173028949110, 0⟩)
  | .score4 => (⟨4599894804032201327634, 0⟩, ⟨4599895002492015154238, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨448732948020570856122, 0⟩, ⟨448732967382066439094, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨124655620927140000000, 0⟩, ⟨124655626305340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk240_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk284 compactSamplesD7Chunk284_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk285 compactSamplesD7Chunk285_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk240_ledger : (compactLinkedCheck geometryD7Chunk240 priceD7Chunk240_scores priceD7Chunk240 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk240) 9330821018910720000000000000000 6788912078214000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk240_checked : compactChargeCheck geometryD7Chunk240 priceD7Chunk240 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk240_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk240_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk240) 9330821018910720000000000000000 6788912078214000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk240_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk241 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 224983038690040000000⟩, ⟨0, 224983027582820000000⟩)
  | .score2 => (⟨0, 249906170079239115552⟩, ⟨0, 249906160030076248746⟩)
  | .score3 => (⟨580168278502149369570, 0⟩, ⟨580168300622735331120, 0⟩)
  | .score4 => (⟨4017754437959964986782, 0⟩, ⟨4017754594902231386024, 0⟩)
  | .residual1 => (⟨24960870743120000000, 0⟩, ⟨24960871535560000000, 0⟩)
  | .residual2 => (⟨249906160030076248746, 0⟩, ⟨249906170079239115552, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨108275503782580000000, 0⟩, ⟨108275508013280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk241_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk286 compactSamplesD7Chunk286_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk287 compactSamplesD7Chunk287_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk241_ledger : (compactLinkedCheck geometryD7Chunk241 priceD7Chunk241_scores priceD7Chunk241 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk241) 9330821018910720000000000000000 5883723801118800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk241_checked : compactChargeCheck geometryD7Chunk241 priceD7Chunk241 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk241_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk241_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk241) 9330821018910720000000000000000 5883723801118800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk241_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk242 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 229640092161780000000⟩, ⟨0, 229640085400800000000⟩)
  | .score2 => (⟨0, 115934239378976558190⟩, ⟨0, 115934235964346284520⟩)
  | .score3 => (⟨465968199769525769320, 0⟩, ⟨465968213496411923790, 0⟩)
  | .score4 => (⟨3891679338102829509000, 0⟩, ⟨3891679452725106291750, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨115934235964346284520, 0⟩, ⟨115934239378976558190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨104341245384080000000, 0⟩, ⟨104341248457260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk242_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk288 compactSamplesD7Chunk288_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk289 compactSamplesD7Chunk289_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk242_ledger : (compactLinkedCheck geometryD7Chunk242 priceD7Chunk242_scores priceD7Chunk242 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk242) 9330821018910720000000000000000 5657426731845000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk242_checked : compactChargeCheck geometryD7Chunk242 priceD7Chunk242 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk242_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk242_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk242) 9330821018910720000000000000000 5657426731845000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk242_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk243 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 996940779704860000000⟩, ⟨0, 996940689298340000000⟩)
  | .score2 => (⟨0, 221541491821882022754⟩, ⟨0, 221541471731626689806⟩)
  | .score3 => (⟨344232357075574183452, 0⟩, ⟨344232387915677766108, 0⟩)
  | .score4 => (⟨7270291992256974132406, 0⟩, ⟨7270292656808888267194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨221541471731626689806, 0⟩, ⟨221541491821882022754, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨196527619043820000000, 0⟩, ⟨196527636956020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk243_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk290 compactSamplesD7Chunk290_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk291 compactSamplesD7Chunk291_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk243_ledger : (compactLinkedCheck geometryD7Chunk243 priceD7Chunk243_scores priceD7Chunk243 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk243) 9330821018910720000000000000000 10575071079615000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk243_checked : compactChargeCheck geometryD7Chunk243 priceD7Chunk243 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk243_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk243_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk243) 9330821018910720000000000000000 10575071079615000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk243_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 328353135505960000000⟩, ⟨0, 328353117225680000000⟩)
  | .score2 => (⟨0, 2882210026104111915490⟩, ⟨0, 2882209865643922568420⟩)
  | .score3 => (⟨2216383541273340000000, 0⟩, ⟨2216383664665230000000, 0⟩)
  | .score4 => (⟨8500695713641063757268, 0⟩, ⟨8500696186897109422746, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2882209865643922568420, 0⟩, ⟨2882210026104111915490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨164176558612840000000, 0⟩, ⟨164176567752980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk021_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk029 compactSamplesD7Chunk029_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk021_ledger : (compactLinkedCheck geometryD7Chunk021 priceD7Chunk021_scores priceD7Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk021) 9330821018910720000000000000000 9215972544868740) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk021_checked : compactChargeCheck geometryD7Chunk021 priceD7Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk021_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk021) 9330821018910720000000000000000 9215972544868740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk021_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 3409072777027342938240⟩, ⟨0, 3409072551792927250560⟩)
  | .score3 => (⟨3287321029036800000000, 0⟩, ⟨3287321246227200000000, 0⟩)
  | .score4 => (⟨11396044020531413781888, 0⟩, ⟨11396044773457987540352, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3409072551792927250560, 0⟩, ⟨3409072777027342938240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨219154735269120000000, 0⟩, ⟨219154749748480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk025_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk033 compactSamplesD7Chunk033_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk025_ledger : (compactLinkedCheck geometryD7Chunk025 priceD7Chunk025_scores priceD7Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk025) 9330821018910720000000000000000 12287963393158320) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk025_checked : compactChargeCheck geometryD7Chunk025 priceD7Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk025_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk025) 9330821018910720000000000000000 12287963393158320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk025_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 538592115044160000000⟩, ⟨0, 538591335116040000000⟩)
  | .score2 => (⟨0, 1934941589122700101680⟩, ⟨0, 1934938787159370596670⟩)
  | .score3 => (⟨942534836453070000000, 0⟩, ⟨942536201327280000000, 0⟩)
  | .score4 => (⟨4607947188681720722622, 0⟩, ⟨4607953861398776509488, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1934938787159370596670, 0⟩, ⟨1934941589122700101680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨89765222519340000000, 0⟩, ⟨89765352507360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk031_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk039 compactSamplesD7Chunk039_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk031_ledger : (compactLinkedCheck geometryD7Chunk031 priceD7Chunk031_scores priceD7Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk031) 9330821018910720000000000000000 5046911413125120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk031_checked : compactChargeCheck geometryD7Chunk031 priceD7Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk031_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk031) 9330821018910720000000000000000 5046911413125120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk031_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 416548694562720000000⟩, ⟨0, 416548152336000000000⟩)
  | .score2 => (⟨0, 2036459758057586594340⟩, ⟨0, 2036457107172085242000⟩)
  | .score3 => (⟨1249644457008000000000, 0⟩, ⟨1249646083688160000000, 0⟩)
  | .score4 => (⟨5368841805174894822000, 0⟩, ⟨5368848793873478390940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2036457107172085242000, 0⟩, ⟨2036459758057586594340, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨104137038084000000000, 0⟩, ⟨104137173640680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk033_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk041 compactSamplesD7Chunk041_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk033_ledger : (compactLinkedCheck geometryD7Chunk033 priceD7Chunk033_scores priceD7Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk033) 9330821018910720000000000000000 5851491493478400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk033_checked : compactChargeCheck geometryD7Chunk033 priceD7Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk033_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk033) 9330821018910720000000000000000 5851491493478400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk033_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 247643352539080000000⟩, ⟨0, 247643054984040000000⟩)
  | .score2 => (⟨0, 2173757690744561081770⟩, ⟨0, 2173755078873295457010⟩)
  | .score3 => (⟨1671590621142270000000, 0⟩, ⟨1671592629638790000000, 0⟩)
  | .score4 => (⟨6411202286740975163754, 0⟩, ⟨6411209990108844705858, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2173755078873295457010, 0⟩, ⟨2173757690744561081770, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨123821527492020000000, 0⟩, ⟨123821676269540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk034_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk042 compactSamplesD7Chunk042_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk034_ledger : (compactLinkedCheck geometryD7Chunk034 priceD7Chunk034_scores priceD7Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk034) 9330821018910720000000000000000 6948646148505600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk034_checked : compactChargeCheck geometryD7Chunk034 priceD7Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk034_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk034) 9330821018910720000000000000000 6948646148505600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk034_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨193209866236360000000, 0⟩, ⟨193210001610600000000, 0⟩)
  | .score2 => (⟨0, 1309533966968784817650⟩, ⟨0, 1309533049432611458090⟩)
  | .score3 => (⟨1593981396449970000000, 0⟩, ⟨1593982513287450000000, 0⟩)
  | .score4 => (⟨5044923307203910325978, 0⟩, ⟨5044926841975047404130, 0⟩)
  | .residual1 => (⟨193209866236360000000, 0⟩, ⟨193210001610600000000, 0⟩)
  | .residual2 => (⟨1309533049432611458090, 0⟩, ⟨1309533966968784817650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨96604933118180000000, 0⟩, ⟨96605000805300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk038_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk046 compactSamplesD7Chunk046_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk038_ledger : (compactLinkedCheck geometryD7Chunk038 priceD7Chunk038_scores priceD7Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk038) 9330821018910720000000000000000 5407432682677200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk038_checked : compactChargeCheck geometryD7Chunk038 priceD7Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk038_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk038) 9330821018910720000000000000000 5407432682677200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk038_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨219349229121160000000, 0⟩, ⟨219349522811680000000, 0⟩)
  | .score2 => (⟨0, 1486701766812315114920⟩, ⟨0, 1486699776243977499290⟩)
  | .score3 => (⟨1809631140249570000000, 0⟩, ⟨1809633563196360000000, 0⟩)
  | .score4 => (⟨5727450983568357059018, 0⟩, ⟨5727458652152670658664, 0⟩)
  | .residual1 => (⟨219349229121160000000, 0⟩, ⟨219349522811680000000, 0⟩)
  | .residual2 => (⟨1486699776243977499290, 0⟩, ⟨1486701766812315114920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨109674614560580000000, 0⟩, ⟨109674761405840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk045_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk053 compactSamplesD7Chunk053_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk045_ledger : (compactLinkedCheck geometryD7Chunk045 priceD7Chunk045_scores priceD7Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk045) 9330821018910720000000000000000 6143841077290560) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk045_checked : compactChargeCheck geometryD7Chunk045 priceD7Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk045_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk045) 9330821018910720000000000000000 6143841077290560 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk045_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨31443288450160000000, 0⟩, ⟨31443289848440000000, 0⟩)
  | .score2 => (⟨0, 213115551713332883110⟩, ⟨0, 213115542236105306540⟩)
  | .score3 => (⟨259407129713820000000, 0⟩, ⟨259407141249630000000, 0⟩)
  | .score4 => (⟨821019039282867899468, 0⟩, ⟨821019075793505267062, 0⟩)
  | .residual1 => (⟨31443288450160000000, 0⟩, ⟨31443289848440000000, 0⟩)
  | .residual2 => (⟨213115542236105306540, 0⟩, ⟨213115551713332883110, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨15721644225080000000, 0⟩, ⟨15721644924220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk048_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk056 compactSamplesD7Chunk056_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk048_ledger : (compactLinkedCheck geometryD7Chunk048 priceD7Chunk048_scores priceD7Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk048) 9330821018910720000000000000000 883734110784000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk048_checked : compactChargeCheck geometryD7Chunk048 priceD7Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk048_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk048) 9330821018910720000000000000000 883734110784000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk048_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk055 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨250766387823440000000, 0⟩, ⟨250766600710560000000, 0⟩)
  | .score2 => (⟨0, 724436529556052990820⟩, ⟨0, 724435914549086500930⟩)
  | .score3 => (⟨1128448745205480000000, 0⟩, ⟨1128449703197520000000, 0⟩)
  | .score4 => (⟨3287825337713679769998, 0⟩, ⟨3287828128899824309052, 0⟩)
  | .residual1 => (⟨250766387823440000000, 0⟩, ⟨250766600710560000000, 0⟩)
  | .residual2 => (⟨724435914549086500930, 0⟩, ⟨724436529556052990820, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62691596955860000000, 0⟩, ⟨62691650177640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk055_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk063 compactSamplesD7Chunk063_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk055_ledger : (compactLinkedCheck geometryD7Chunk055 priceD7Chunk055_scores priceD7Chunk055 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk055) 9330821018910720000000000000000 3510444914363520) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk055_checked : compactChargeCheck geometryD7Chunk055 priceD7Chunk055 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk055_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk055_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk055) 9330821018910720000000000000000 3510444914363520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk055_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk058 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨241537847476560000000, 0⟩, ⟨241538096682080000000, 0⟩)
  | .score2 => (⟨0, 392926846371590936620⟩, ⟨0, 392926449394565390460⟩)
  | .score3 => (⟨792958442141220000000, 0⟩, ⟨792959252150160000000, 0⟩)
  | .score4 => (⟨2147761319959854739724, 0⟩, ⟨2147763507745574635764, 0⟩)
  | .residual1 => (⟨241537847476560000000, 0⟩, ⟨241538096682080000000, 0⟩)
  | .residual2 => (⟨392926449394565390460, 0⟩, ⟨392926846371590936620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40787003768920000000, 0⟩, ⟨40787045309240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk058_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk066 compactSamplesD7Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk067 compactSamplesD7Chunk067_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk058_ledger : (compactLinkedCheck geometryD7Chunk058 priceD7Chunk058_scores priceD7Chunk058 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk058) 9330821018910720000000000000000 2283963495206400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk058_checked : compactChargeCheck geometryD7Chunk058 priceD7Chunk058 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk058_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk058_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk058) 9330821018910720000000000000000 2283963495206400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk058_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk061 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨5304798845160000000, 0⟩, ⟨5304802321200000000, 0⟩)
  | .score2 => (⟨0, 7073167746802864920⟩, ⟨0, 7073163112178834220⟩)
  | .score3 => (⟨15914494900470000000, 0⟩, ⟨15914505328500000000, 0⟩)
  | .score4 => (⟨41967185989007974432, 0⟩, ⟨41967213488029336336, 0⟩)
  | .residual1 => (⟨5304798845160000000, 0⟩, ⟨5304802321200000000, 0⟩)
  | .residual2 => (⟨7073163112178834220, 0⟩, ⟨7073167746802864920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨795726384440000000, 0⟩, ⟨795726905840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk061_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk070 compactSamplesD7Chunk070_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk071 compactSamplesD7Chunk071_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk061_ledger : (compactLinkedCheck geometryD7Chunk061 priceD7Chunk061_scores priceD7Chunk061 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk061) 9330821018910720000000000000000 44827092576000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk061_checked : compactChargeCheck geometryD7Chunk061 priceD7Chunk061 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk061_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk061_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk061) 9330821018910720000000000000000 44827092576000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk061_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk062 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨883922094600000000, 0⟩, ⟨883922228000000000, 0⟩)
  | .score2 => (⟨0, 491067457572651400⟩, ⟨0, 491067383461607730⟩)
  | .score3 => (⟨1988824712850000000, 0⟩, ⟨1988825013000000000, 0⟩)
  | .score4 => (⟨4694607555403994514, 0⟩, ⟨4694608263906080520, 0⟩)
  | .residual1 => (⟨883922094600000000, 0⟩, ⟨883922228000000000, 0⟩)
  | .residual2 => (⟨491067383461607730, 0⟩, ⟨491067457572651400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88392209460000000, 0⟩, ⟨88392222800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk062_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk072 compactSamplesD7Chunk072_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk062_ledger : (compactLinkedCheck geometryD7Chunk062 priceD7Chunk062_scores priceD7Chunk062 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk062) 9330821018910720000000000000000 4980788064000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk062_checked : compactChargeCheck geometryD7Chunk062 priceD7Chunk062 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk062_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk062_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk062) 9330821018910720000000000000000 4980788064000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk062_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk065 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 489294906331540000000⟩, ⟨0, 489294598682200000000⟩)
  | .score2 => (⟨0, 1240826007390856495620⟩, ⟨0, 1240825227208399476600⟩)
  | .score3 => (⟨460512563465600000000, 0⟩, ⟨460512853017920000000, 0⟩)
  | .score4 => (⟨2954955038011426653560, 0⟩, ⟨2954956895971783506692, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1240825227208399476600, 0⟩, ⟨1240826007390856495620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57564070433200000000, 0⟩, ⟨57564106627240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk065_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk075 compactSamplesD7Chunk075_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk065_ledger : (compactLinkedCheck geometryD7Chunk065 priceD7Chunk065_scores priceD7Chunk065 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk065) 9330821018910720000000000000000 3222802582398000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk065_checked : compactChargeCheck geometryD7Chunk065 priceD7Chunk065 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk065_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk065_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk065) 9330821018910720000000000000000 3222802582398000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk065_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk067 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 455150451730650000000⟩, ⟨0, 455150164316770000000⟩)
  | .score2 => (⟨0, 1369341175987159765050⟩, ⟨0, 1369340311289214420290⟩)
  | .score3 => (⟨665219470924510000000, 0⟩, ⟨665219890990950000000, 0⟩)
  | .score4 => (⟨3610079231656263407390, 0⟩, ⟨3610081511314627664550, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1369340311289214420290, 0⟩, ⟨1369341175987159765050, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨70023102202580000000, 0⟩, ⟨70023146420100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk067_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk077 compactSamplesD7Chunk077_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk067_ledger : (compactLinkedCheck geometryD7Chunk067 priceD7Chunk067_scores priceD7Chunk067 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk067) 9330821018910720000000000000000 3919908327741000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk067_checked : compactChargeCheck geometryD7Chunk067 priceD7Chunk067 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk067_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk067_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk067) 9330821018910720000000000000000 3919908327741000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk067_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk068 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 620432514042120000000⟩, ⟨0, 620431996007160000000⟩)
  | .score2 => (⟨0, 2420452073801865952680⟩, ⟨0, 2420450052826554609240⟩)
  | .score3 => (⟨1516611545795280000000, 0⟩, ⟨1516612812102960000000, 0⟩)
  | .score4 => (⟨7138796391756901781496, 0⟩, ⟨7138802352355528305672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2420450052826554609240, 0⟩, ⟨2420452073801865952680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137873776890480000000, 0⟩, ⟨137873892009360000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk068_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk078 compactSamplesD7Chunk078_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk068_ledger : (compactLinkedCheck geometryD7Chunk068 priceD7Chunk068_scores priceD7Chunk068 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk068) 9330821018910720000000000000000 7708453583323500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk068_checked : compactChargeCheck geometryD7Chunk068 priceD7Chunk068 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk068_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk068_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk068) 9330821018910720000000000000000 7708453583323500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk068_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk080 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 15993616787200000000⟩, ⟨0, 15993615947350000000⟩)
  | .score2 => (⟨0, 99515805444374941440⟩, ⟨0, 99515800218643306470⟩)
  | .score3 => (⟨79968079736750000000, 0⟩, ⟨79968083936000000000, 0⟩)
  | .score4 => (⟨332667147090671572706, 0⟩, ⟨332667164559548179712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨99515800218643306470, 0⟩, ⟨99515805444374941440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6397446378940000000, 0⟩, ⟨6397446714880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk080_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk090 compactSamplesD7Chunk090_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk080_ledger : (compactLinkedCheck geometryD7Chunk080 priceD7Chunk080_scores priceD7Chunk080 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk080) 9330821018910720000000000000000 358599021858000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk080_checked : compactChargeCheck geometryD7Chunk080 priceD7Chunk080 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk080_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk080_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk080) 9330821018910720000000000000000 358599021858000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk080_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk082 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1600144940890000000⟩, ⟨0, 1600144927850000000⟩)
  | .score2 => (⟨0, 43381691107107819890⟩, ⟨0, 43381690753579062850⟩)
  | .score3 => (⟨44804057979800000000, 0⟩, ⟨44804058344920000000, 0⟩)
  | .score4 => (⟨167126215625843793970, 0⟩, ⟨167126216987799085538, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43381690753579062850, 0⟩, ⟨43381691107107819890, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3200289855700000000, 0⟩, ⟨3200289881780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk082_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk092 compactSamplesD7Chunk092_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk082_ledger : (compactLinkedCheck geometryD7Chunk082 priceD7Chunk082_scores priceD7Chunk082 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk082) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk082_checked : compactChargeCheck geometryD7Chunk082 priceD7Chunk082 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk082_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk082_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk082) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk082_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk086 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 460266181900000000⟩, ⟨0, 460266099400000000⟩)
  | .score2 => (⟨0, 2863877534395054380⟩, ⟨0, 2863877021061887880⟩)
  | .score3 => (⟨2301330497000000000, 0⟩, ⟨2301330909500000000, 0⟩)
  | .score4 => (⟨9573533008044958424, 0⟩, ⟨9573534724044625124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2863877021061887880, 0⟩, ⟨2863877534395054380, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨184106439760000000, 0⟩, ⟨184106472760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk086_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk096 compactSamplesD7Chunk096_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk086_ledger : (compactLinkedCheck geometryD7Chunk086 priceD7Chunk086_scores priceD7Chunk086 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk086) 9330821018910720000000000000000 10326366760500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk086_checked : compactChargeCheck geometryD7Chunk086 priceD7Chunk086 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk086_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk086_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk086) 9330821018910720000000000000000 10326366760500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk086_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk090 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 105252740000000⟩, ⟨0, 105252730000000⟩)
  | .score2 => (⟨0, 2853517664666740⟩, ⟨0, 2853517393555730⟩)
  | .score3 => (⟨2947076440000000, 0⟩, ⟨2947076720000000, 0⟩)
  | .score4 => (⟨10993060780328066, 0⟩, ⟨10993061824772308, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2853517393555730, 0⟩, ⟨2853517664666740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210505460000000, 0⟩, ⟨210505480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk090_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk100 compactSamplesD7Chunk100_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk090_ledger : (compactLinkedCheck geometryD7Chunk090 priceD7Chunk090_scores priceD7Chunk090 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk090) 9330821018910720000000000000000 11812500000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk090_checked : compactChargeCheck geometryD7Chunk090 priceD7Chunk090 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk090_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk090_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk090) 9330821018910720000000000000000 11812500000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk090_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk091 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨9655215664260000000, 0⟩, ⟨9655216432980000000, 0⟩)
  | .score2 => (⟨0, 74380894053153503660⟩, ⟨0, 74380888131164983420⟩)
  | .score3 => (⟨99770561864020000000, 0⟩, ⟨99770569807460000000, 0⟩)
  | .score4 => (⟨337574882371076285412, 0⟩, ⟨337574909247799975476, 0⟩)
  | .residual1 => (⟨9655215664260000000, 0⟩, ⟨9655216432980000000, 0⟩)
  | .residual2 => (⟨74380888131164983420, 0⟩, ⟨74380894053153503660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6436810442840000000, 0⟩, ⟨6436810955320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk091_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk101 compactSamplesD7Chunk101_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk091_ledger : (compactLinkedCheck geometryD7Chunk091 priceD7Chunk091_scores priceD7Chunk091 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk091) 9330821018910720000000000000000 358604928108000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk091_checked : compactChargeCheck geometryD7Chunk091 priceD7Chunk091 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk091_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk091_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk091) 9330821018910720000000000000000 358604928108000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk091_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk092 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨404324054411410000000, 0⟩, ⟨404324334734320000000, 0⟩)
  | .score2 => (⟨0, 1103869028266485383760⟩, ⟨0, 1103868262940850294630⟩)
  | .score3 => (⟨1963859692855420000000, 0⟩, ⟨1963861054423840000000, 0⟩)
  | .score4 => (⟨6084113168106582900190, 0⟩, ⟨6084117386298128628880, 0⟩)
  | .residual1 => (⟨404324054411410000000, 0⟩, ⟨404324334734320000000, 0⟩)
  | .residual2 => (⟨1103868262940850294630, 0⟩, ⟨1103869028266485383760, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨115521158403260000000, 0⟩, ⟨115521238495520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk092_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk102 compactSamplesD7Chunk102_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk092_ledger : (compactLinkedCheck geometryD7Chunk092 priceD7Chunk092_scores priceD7Chunk092 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk092) 9330821018910720000000000000000 6445605164796000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk092_checked : compactChargeCheck geometryD7Chunk092 priceD7Chunk092 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk092_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk092_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk092) 9330821018910720000000000000000 6445605164796000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk092_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk093 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨52625700000000, 0⟩, ⟨52625790000000, 0⟩)
  | .score2 => (⟨0, 405413315964930⟩, ⟨0, 405412622631900⟩)
  | .score3 => (⟨543798900000000, 0⟩, ⟨543799830000000, 0⟩)
  | .score4 => (⟨1839950044094340, 0⟩, ⟨1839953190760398, 0⟩)
  | .residual1 => (⟨52625700000000, 0⟩, ⟨52625790000000, 0⟩)
  | .residual2 => (⟨405412622631900, 0⟩, ⟨405413315964930, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35083800000000, 0⟩, ⟨35083860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk093_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk103 compactSamplesD7Chunk103_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk093_ledger : (compactLinkedCheck geometryD7Chunk093 priceD7Chunk093_scores priceD7Chunk093 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk093) 9330821018910720000000000000000 1968750000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk093_checked : compactChargeCheck geometryD7Chunk093 priceD7Chunk093 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk093_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk093_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk093) 9330821018910720000000000000000 1968750000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk093_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk094 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨7515775301370000000, 0⟩, ⟨7515775817130000000, 0⟩)
  | .score2 => (⟨0, 20519250104932708590⟩, ⟨0, 20519248696826786910⟩)
  | .score3 => (⟨36505194320940000000, 0⟩, ⟨36505196826060000000, 0⟩)
  | .score4 => (⟨113094501750982219830, 0⟩, ⟨113094509511940721670, 0⟩)
  | .residual1 => (⟨7515775301370000000, 0⟩, ⟨7515775817130000000, 0⟩)
  | .residual2 => (⟨20519248696826786910, 0⟩, ⟨20519250104932708590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2147364371820000000, 0⟩, ⟨2147364519180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk094_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk104 compactSamplesD7Chunk104_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk094_ledger : (compactLinkedCheck geometryD7Chunk094 priceD7Chunk094_scores priceD7Chunk094 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk094) 9330821018910720000000000000000 119536944786000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk094_checked : compactChargeCheck geometryD7Chunk094 priceD7Chunk094 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk094_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk094_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk094) 9330821018910720000000000000000 119536944786000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk094_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk095 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 246158780000000⟩, ⟨0, 246158500000000⟩)
  | .score2 => (⟨0, 617350413329770⟩, ⟨0, 617349711107750⟩)
  | .score3 => (⟨298906750000000, 0⟩, ⟨298907090000000, 0⟩)
  | .score4 => (⟨1820791090054350, 0⟩, ⟨1820793161165058, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨617349711107750, 0⟩, ⟨617350413329770, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35165500000000, 0⟩, ⟨35165540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk095_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk105 compactSamplesD7Chunk105_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk095_ledger : (compactLinkedCheck geometryD7Chunk095 priceD7Chunk095_scores priceD7Chunk095 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk095) 9330821018910720000000000000000 1968750000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk095_checked : compactChargeCheck geometryD7Chunk095 priceD7Chunk095 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk095_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk095_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk095) 9330821018910720000000000000000 1968750000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk095_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk096 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 16098051319700000000⟩, ⟨0, 16098048789100000000⟩)
  | .score2 => (⟨0, 50082810051036998970⟩, ⟨0, 50082802178061779910⟩)
  | .score3 => (⟨32196097578200000000, 0⟩, ⟨32196102639400000000, 0⟩)
  | .score4 => (⟨167419674888581446018, 0⟩, ⟨167419701206816334206, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨50082802178061779910, 0⟩, ⟨50082810051036998970, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3219609757820000000, 0⟩, ⟨3219610263940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk096_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk106 compactSamplesD7Chunk106_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk096_ledger : (compactLinkedCheck geometryD7Chunk096 priceD7Chunk096_scores priceD7Chunk096 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk096) 9330821018910720000000000000000 179300495304000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk096_checked : compactChargeCheck geometryD7Chunk096 priceD7Chunk096 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk096_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk096_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk096) 9330821018910720000000000000000 179300495304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk096_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk098 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9675231309900000000⟩, ⟨0, 9675231022260000000⟩)
  | .score2 => (⟨0, 43717695540176866650⟩, ⟨0, 43717694240470684710⟩)
  | .score3 => (⟨37088385585330000000, 0⟩, ⟨37088386687950000000, 0⟩)
  | .score4 => (⟨168420655520320513782, 0⟩, ⟨168420660527386209930, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43717694240470684710, 0⟩, ⟨43717695540176866650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3225077007420000000, 0⟩, ⟨3225077103300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk098_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk108 compactSamplesD7Chunk108_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk098_ledger : (compactLinkedCheck geometryD7Chunk098 priceD7Chunk098_scores priceD7Chunk098 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk098) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk098_checked : compactChargeCheck geometryD7Chunk098 priceD7Chunk098 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk098_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk098_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk098) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk098_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk099 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36596524986720000000⟩, ⟨0, 36596514139740000000⟩)
  | .score2 => (⟨0, 422892992608554789360⟩, ⟨0, 422892867265729626870⟩)
  | .score3 => (⟨475754683816620000000, 0⟩, ⟨475754824827360000000, 0⟩)
  | .score4 => (⟨1919283481410615449082, 0⟩, ⟨1919284050274345412496, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨422892867265729626870, 0⟩, ⟨422892992608554789360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨36596514139740000000, 0⟩, ⟨36596524986720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk099_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk109 compactSamplesD7Chunk109_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk099_ledger : (compactLinkedCheck geometryD7Chunk099 priceD7Chunk099_scores priceD7Chunk099 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk099) 9330821018910720000000000000000 2036430777024000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk099_checked : compactChargeCheck geometryD7Chunk099 priceD7Chunk099 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk099_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk099_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk099) 9330821018910720000000000000000 2036430777024000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk099_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk101 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3228073447820000000⟩, ⟨0, 3228073351940000000⟩)
  | .score2 => (⟨0, 37302165743993124910⟩, ⟨0, 37302164636046942970⟩)
  | .score3 => (⟨41964953575220000000, 0⟩, ⟨41964954821660000000, 0⟩)
  | .score4 => (⟨169294480821398107542, 0⟩, ⟨169294485849770468226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37302164636046942970, 0⟩, ⟨37302165743993124910, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3228073351940000000, 0⟩, ⟨3228073447820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk101_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk111 compactSamplesD7Chunk111_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk101_ledger : (compactLinkedCheck geometryD7Chunk101 priceD7Chunk101_scores priceD7Chunk101 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk101) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk101_checked : compactChargeCheck geometryD7Chunk101 priceD7Chunk101 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk101_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk101_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk101) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk101_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk103 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)
  | .score2 => (⟨0, 10291420131095641650⟩, ⟨0, 10291402638322674330⟩)
  | .score3 => (⟨15616613428570000000, 0⟩, ⟨15616639972850000000, 0⟩)
  | .score4 => (⟨56722401043847136290, 0⟩, ⟨56722497457535191450, 0⟩)
  | .residual1 => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)
  | .residual2 => (⟨10291402638322674330, 0⟩, ⟨10291420131095641650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk103_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk113 compactSamplesD7Chunk113_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk103_ledger : (compactLinkedCheck geometryD7Chunk103 priceD7Chunk103_scores priceD7Chunk103 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk103) 9330821018910720000000000000000 59769456768000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk103_checked : compactChargeCheck geometryD7Chunk103 priceD7Chunk103 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk103_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk103_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk103) 9330821018910720000000000000000 59769456768000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk103_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk105 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2322655615620000000⟩, ⟨0, 2322654131490000000⟩)
  | .score2 => (⟨0, 9843974857597109670⟩, ⟨0, 9843967826431522320⟩)
  | .score3 => (⟨9563631676680000000, 0⟩, ⟨9563639137080000000, 0⟩)
  | .score4 => (⟨44580705661738895444, 0⟩, ⟨44580739680297577618, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨9843967826431522320, 0⟩, ⟨9843974857597109670, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨874707249280000000, 0⟩, ⟨874707909020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk105_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk115 compactSamplesD7Chunk115_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk116 compactSamplesD7Chunk116_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk105_ledger : (compactLinkedCheck geometryD7Chunk105 priceD7Chunk105_scores priceD7Chunk105 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk105) 9330821018910720000000000000000 48550814785200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk105_checked : compactChargeCheck geometryD7Chunk105 priceD7Chunk105 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk105_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk105_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk105) 9330821018910720000000000000000 48550814785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk105_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk106 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3738634307360000000⟩, ⟨0, 3738630006720000000⟩)
  | .score2 => (⟨0, 12947723424960685006⟩, ⟨0, 12947708696555930094⟩)
  | .score3 => (⟨6543510361920000000, 0⟩, ⟨6543517734840000000, 0⟩)
  | .score4 => (⟨33850966367760520146, 0⟩, ⟨33851004741942474562, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨12947708696555930094, 0⟩, ⟨12947723424960685006, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨778956905580000000, 0⟩, ⟨778957788780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk106_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk117 compactSamplesD7Chunk117_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk118 compactSamplesD7Chunk118_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk106_ledger : (compactLinkedCheck geometryD7Chunk106 priceD7Chunk106_scores priceD7Chunk106 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk106) 9330821018910720000000000000000 43522551366000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk106_checked : compactChargeCheck geometryD7Chunk106 priceD7Chunk106 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk106_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk106_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk106) 9330821018910720000000000000000 43522551366000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk106_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk107 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1247731928560000000⟩, ⟨0, 1247730682320000000⟩)
  | .score2 => (⟨0, 19068506864225913152⟩, ⟨0, 19068486831495190734⟩)
  | .score3 => (⟨15914097882420000000, 0⟩, ⟨15914114696460000000, 0⟩)
  | .score4 => (⟨61630373139025047146, 0⟩, ⟨61630438064508511048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨19068486831495190734, 0⟩, ⟨19068506864225913152, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1404157991180000000, 0⟩, ⟨1404159470240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk107_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk119 compactSamplesD7Chunk119_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk120 compactSamplesD7Chunk120_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk107_ledger : (compactLinkedCheck geometryD7Chunk107 priceD7Chunk107_scores priceD7Chunk107 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk107) 9330821018910720000000000000000 78340592458800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk107_checked : compactChargeCheck geometryD7Chunk107 priceD7Chunk107 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk107_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk107_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk107) 9330821018910720000000000000000 78340592458800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk107_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk108 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6534606770640000000⟩, ⟨0, 6534604647400000000⟩)
  | .score2 => (⟨0, 22510476592757562660⟩, ⟨0, 22510470508639205448⟩)
  | .score3 => (⟨11204392016210000000, 0⟩, ⟨11204394520080000000, 0⟩)
  | .score4 => (⟨60916603198451123588, 0⟩, ⟨60916618640986597764, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨22510470508639205448, 0⟩, ⟨22510476592757562660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1400464826240000000, 0⟩, ⟨1400465182440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk108_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk121 compactSamplesD7Chunk121_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk122 compactSamplesD7Chunk122_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk108_ledger : (compactLinkedCheck geometryD7Chunk108 priceD7Chunk108_scores priceD7Chunk108 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk108) 9330821018910720000000000000000 78340592458800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk108_checked : compactChargeCheck geometryD7Chunk108 priceD7Chunk108 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk108_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk108_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk108) 9330821018910720000000000000000 78340592458800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk108_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk109 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2804996719720000000⟩, ⟨0, 2804991591640000000⟩)
  | .score2 => (⟨0, 42923091191307178546⟩, ⟨0, 42923015178863412614⟩)
  | .score3 => (⟨35545647815760000000, 0⟩, ⟨35545710527560000000, 0⟩)
  | .score4 => (⟨143790118883026529318, 0⟩, ⟨143790373061219091938, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨42923015178863412614, 0⟩, ⟨42923091191307178546, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3273860131260000000, 0⟩, ⟨3273865918900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk109_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk123 compactSamplesD7Chunk123_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk124 compactSamplesD7Chunk124_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk109_ledger : (compactLinkedCheck geometryD7Chunk109 priceD7Chunk109_scores priceD7Chunk109 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk109) 9330821018910720000000000000000 182794715737200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk109_checked : compactChargeCheck geometryD7Chunk109 priceD7Chunk109 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk109_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk109_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk109) 9330821018910720000000000000000 182794715737200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk109_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk110 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10551515000000000⟩, ⟨0, 10551514720000000⟩)
  | .score2 => (⟨0, 36345513795453160⟩, ⟨0, 36345512831008994⟩)
  | .score3 => (⟨18089620470000000, 0⟩, ⟨18089620950000000, 0⟩)
  | .score4 => (⟨98354202662668886, 0⟩, ⟨98354205272509660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨36345512831008994, 0⟩, ⟨36345513795453160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2261152740000000, 0⟩, ⟨2261152800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk110_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk125 compactSamplesD7Chunk125_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk126 compactSamplesD7Chunk126_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk110_ledger : (compactLinkedCheck geometryD7Chunk110 priceD7Chunk110_scores priceD7Chunk110 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk110) 9330821018910720000000000000000 126557359740) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk110_checked : compactChargeCheck geometryD7Chunk110 priceD7Chunk110 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk110_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk110_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk110) 9330821018910720000000000000000 126557359740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk110_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk111 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4524696200000000⟩, ⟨0, 4524696120000000⟩)
  | .score2 => (⟨0, 31672862766963930⟩, ⟨0, 31672862206964118⟩)
  | .score3 => (⟨22623480600000000, 0⟩, ⟨22623481000000000, 0⟩)
  | .score4 => (⟨99076462150208550, 0⟩, ⟨99076463901954250, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨31672862206964118, 0⟩, ⟨31672862766963930, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2262348060000000, 0⟩, ⟨2262348100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk111_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk127 compactSamplesD7Chunk127_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk111_ledger : (compactLinkedCheck geometryD7Chunk111 priceD7Chunk111_scores priceD7Chunk111 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk111) 9330821018910720000000000000000 126557359740) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk111_checked : compactChargeCheck geometryD7Chunk111 priceD7Chunk111 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk111_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk111_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk111) 9330821018910720000000000000000 126557359740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk111_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk112 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9309395685680000000⟩, ⟨0, 9309395507120000000⟩)
  | .score2 => (⟨0, 35168817414237751230⟩, ⟨0, 35168816739677957070⟩)
  | .score3 => (⟨18618791014240000000, 0⟩, ⟨18618791371360000000, 0⟩)
  | .score4 => (⟨101465926800902403242, 0⟩, ⟨101465928747082031738, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨35168816739677957070, 0⟩, ⟨35168817414237751230, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2327348876780000000, 0⟩, ⟨2327348921420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk112_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk128 compactSamplesD7Chunk128_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk112_ledger : (compactLinkedCheck geometryD7Chunk112 priceD7Chunk112_scores priceD7Chunk112 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk112) 9330821018910720000000000000000 130356725165100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk112_checked : compactChargeCheck geometryD7Chunk112 priceD7Chunk112 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk112_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk112_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk112) 9330821018910720000000000000000 130356725165100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk112_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk113 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9322788708000000000⟩, ⟨0, 9322788405480000000⟩)
  | .score2 => (⟨0, 63187768430619618600⟩, ⟨0, 63187766380206989466⟩)
  | .score3 => (⟨44283244926030000000, 0⟩, ⟨44283246363000000000, 0⟩)
  | .score4 => (⟨204259665403875874914, 0⟩, ⟨204259672032003779400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨63187766380206989466, 0⟩, ⟨63187768430619618600, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4661394202740000000, 0⟩, ⟨4661394354000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk113_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk129 compactSamplesD7Chunk129_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk113_ledger : (compactLinkedCheck geometryD7Chunk113 priceD7Chunk113_scores priceD7Chunk113 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk113) 9330821018910720000000000000000 260713450330200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk113_checked : compactChargeCheck geometryD7Chunk113 priceD7Chunk113 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk113_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk113_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk113) 9330821018910720000000000000000 260713450330200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk113_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk114 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 83986017771943488962⟩, ⟨0, 83986015355864435260⟩)
  | .score3 => (⟨76987210896200000000, 0⟩, ⟨76987213110940000000, 0⟩)
  | .score4 => (⟨308240403250952469860, 0⟩, ⟨308240412118299951982, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨83986015355864435260, 0⟩, ⟨83986017771943488962, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6998837354200000000, 0⟩, ⟨6998837555540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk114_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk130 compactSamplesD7Chunk130_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk114_ledger : (compactLinkedCheck geometryD7Chunk114 priceD7Chunk114_scores priceD7Chunk114 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk114) 9330821018910720000000000000000 391070175495300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk114_checked : compactChargeCheck geometryD7Chunk114 priceD7Chunk114 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk114_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk114_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk114) 9330821018910720000000000000000 391070175495300 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk114_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk115 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 37548115106997880⟩, ⟨0, 37548114609220292⟩)
  | .score3 => (⟨34698494140000000, 0⟩, ⟨34698494600000000, 0⟩)
  | .score4 => (⟨132807323770433292, 0⟩, ⟨132807325531067880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37548114609220292, 0⟩, ⟨37548115106997880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3017260360000000, 0⟩, ⟨3017260400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk115_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk131 compactSamplesD7Chunk131_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk115_ledger : (compactLinkedCheck geometryD7Chunk115 priceD7Chunk115_scores priceD7Chunk115 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk115) 9330821018910720000000000000000 168743146320) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk115_checked : compactChargeCheck geometryD7Chunk115 priceD7Chunk115 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk115_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk115_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk115) 9330821018910720000000000000000 168743146320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk115_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk119 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 25018863880000000⟩, ⟨0, 25018863200000000⟩)
  | .score2 => (⟨0, 58377386702873950⟩, ⟨0, 58377385133985430⟩)
  | .score3 => (⟨17513250600000000, 0⟩, ⟨17513251060000000, 0⟩)
  | .score4 => (⟨129277212995488730, 0⟩, ⟨129277216438622998, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨58377385133985430, 0⟩, ⟨58377386702873950, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3002268220000000, 0⟩, ⟨3002268300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk119_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk135 compactSamplesD7Chunk135_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk136 compactSamplesD7Chunk136_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk119_ledger : (compactLinkedCheck geometryD7Chunk119 priceD7Chunk119_scores priceD7Chunk119 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk119) 9330821018910720000000000000000 168743146320) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk119_checked : compactChargeCheck geometryD7Chunk119 priceD7Chunk119 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk119_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk119_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk119) 9330821018910720000000000000000 168743146320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk119_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk120 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 45036110640000000⟩, ⟨0, 45036109800000000⟩)
  | .score2 => (⟨0, 128436280917803860⟩, ⟨0, 128436278522248950⟩)
  | .score3 => (⟨52542128100000000, 0⟩, ⟨52542129080000000, 0⟩)
  | .score4 => (⟨325379874228925230, 0⟩, ⟨325379880297812964, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨128436278522248950, 0⟩, ⟨128436280917803860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨7506018300000000, 0⟩, ⟨7506018440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk120_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk137 compactSamplesD7Chunk137_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk120_ledger : (compactLinkedCheck geometryD7Chunk120 priceD7Chunk120_scores priceD7Chunk120 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk120) 9330821018910720000000000000000 421857865800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk120_checked : compactChargeCheck geometryD7Chunk120 priceD7Chunk120 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk120_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk120_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk120) 9330821018910720000000000000000 421857865800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk120_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk122 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8402244797120000000⟩, ⟨0, 8402244690440000000⟩)
  | .score2 => (⟨0, 56948528510810166704⟩, ⟨0, 56948527787757081698⟩)
  | .score3 => (⟨39910662279590000000, 0⟩, ⟨39910662786320000000, 0⟩)
  | .score4 => (⟨184090812154649930442, 0⟩, ⟨184090814491978652016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨56948527787757081698, 0⟩, ⟨56948528510810166704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4201122345220000000, 0⟩, ⟨4201122398560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk122_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk139 compactSamplesD7Chunk139_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk122_ledger : (compactLinkedCheck geometryD7Chunk122 priceD7Chunk122_scores priceD7Chunk122 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk122) 9330821018910720000000000000000 235021777376400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk122_checked : compactChargeCheck geometryD7Chunk122 priceD7Chunk122 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk122_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk122_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk122) 9330821018910720000000000000000 235021777376400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk122_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk123 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨2806613667120000000, 0⟩, ⟨2806618795240000000, 0⟩)
  | .score2 => (⟨0, 48307004152049275610⟩, ⟨0, 48306954043408355416⟩)
  | .score3 => (⟨48387364570580000000, 0⟩, ⟨48387418005770000000, 0⟩)
  | .score4 => (⟨185616740147688178304, 0⟩, ⟨185616939261679014666, 0⟩)
  | .residual1 => (⟨2806613667120000000, 0⟩, ⟨2806618795240000000, 0⟩)
  | .residual2 => (⟨48306954043408355416, 0⟩, ⟨48307004152049275610, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4207491301840000000, 0⟩, ⟨4207495809940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk123_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk140 compactSamplesD7Chunk140_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk141 compactSamplesD7Chunk141_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk123_ledger : (compactLinkedCheck geometryD7Chunk123 priceD7Chunk123_scores priceD7Chunk123 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk123) 9330821018910720000000000000000 235021777376400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk123_checked : compactChargeCheck geometryD7Chunk123 priceD7Chunk123 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk123_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk123_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk123) 9330821018910720000000000000000 235021777376400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk123_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk125 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54253642320000000⟩, ⟨0, 54253638680000000⟩)
  | .score2 => (⟨0, 367719004989577044⟩, ⟨0, 367718980318474406⟩)
  | .score3 => (⟨257704783730000000, 0⟩, ⟨257704801020000000, 0⟩)
  | .score4 => (⟨1188681926665374174, 0⟩, ⟨1188682006416747876, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨367718980318474406, 0⟩, ⟨367719004989577044, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨27126819340000000, 0⟩, ⟨27126821160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk125_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk143 compactSamplesD7Chunk143_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk125_ledger : (compactLinkedCheck geometryD7Chunk125 priceD7Chunk125_scores priceD7Chunk125 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk125) 9330821018910720000000000000000 1518688316880) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk125_checked : compactChargeCheck geometryD7Chunk125 priceD7Chunk125 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk125_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk125_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk125) 9330821018910720000000000000000 1518688316880 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk125_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk126 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 126672554466563402⟩, ⟨0, 126672552786564060⟩)
  | .score3 => (⟨116116552200000000, 0⟩, ⟨116116553740000000, 0⟩)
  | .score4 => (⟨464905955906046660, 0⟩, ⟨464905962071878822, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨126672552786564060, 0⟩, ⟨126672554466563402, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10556050200000000, 0⟩, ⟨10556050340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk126_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk144 compactSamplesD7Chunk144_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk126_ledger : (compactLinkedCheck geometryD7Chunk126 priceD7Chunk126_scores priceD7Chunk126 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk126) 9330821018910720000000000000000 590601012120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk126_checked : compactChargeCheck geometryD7Chunk126 priceD7Chunk126 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk126_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk126_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk126) 9330821018910720000000000000000 590601012120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk126_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk129 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨13971414756960000000, 0⟩, ⟨13971415177480000000, 0⟩)
  | .score2 => (⟨0, 69857043054574332922⟩, ⟨0, 69857040951975321144⟩)
  | .score3 => (⟨83828488541760000000, 0⟩, ⟨83828491064880000000, 0⟩)
  | .score4 => (⟨309394703150844553368, 0⟩, ⟨309394712463191429634, 0⟩)
  | .residual1 => (⟨13971414756960000000, 0⟩, ⟨13971415177480000000, 0⟩)
  | .residual2 => (⟨69857040951975321144, 0⟩, ⟨69857043054574332922, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6985707378480000000, 0⟩, ⟨6985707588740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk129_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk147 compactSamplesD7Chunk147_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk129_ledger : (compactLinkedCheck geometryD7Chunk129 priceD7Chunk129_scores priceD7Chunk129 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk129) 9330821018910720000000000000000 390437388696600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk129_checked : compactChargeCheck geometryD7Chunk129 priceD7Chunk129 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk129_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk129_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk129) 9330821018910720000000000000000 390437388696600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk129_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk130 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨8045516400000000, 0⟩, ⟨8045516480000000, 0⟩)
  | .score2 => (⟨0, 42015455865358128⟩, ⟨0, 42015455447580540⟩)
  | .score3 => (⟨50284477500000000, 0⟩, ⟨50284478000000000, 0⟩)
  | .score4 => (⟨178062888245195100, 0⟩, ⟨178062890015750320, 0⟩)
  | .residual1 => (⟨8045516400000000, 0⟩, ⟨8045516480000000, 0⟩)
  | .residual2 => (⟨42015455447580540, 0⟩, ⟨42015455865358128, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4022758200000000, 0⟩, ⟨4022758240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk130_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk148 compactSamplesD7Chunk148_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk130_ledger : (compactLinkedCheck geometryD7Chunk130 priceD7Chunk130_scores priceD7Chunk130 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk130) 9330821018910720000000000000000 224990861760) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk130_checked : compactChargeCheck geometryD7Chunk130 priceD7Chunk130 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk130_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk130_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk130) 9330821018910720000000000000000 224990861760 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk130_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk140 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨32177022320000000, 0⟩, ⟨32177023760000000, 0⟩)
  | .score2 => (⟨0, 67929234216696818⟩, ⟨0, 67929231176698526⟩)
  | .score3 => (⟨108597450330000000, 0⟩, ⟨108597455190000000, 0⟩)
  | .score4 => (⟨358065070187656354, 0⟩, ⟨358065086211939022, 0⟩)
  | .residual1 => (⟨32177022320000000, 0⟩, ⟨32177023760000000, 0⟩)
  | .residual2 => (⟨67929231176698526, 0⟩, ⟨67929234216696818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8044255580000000, 0⟩, ⟨8044255940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk140_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk158 compactSamplesD7Chunk158_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk140_ledger : (compactLinkedCheck geometryD7Chunk140 priceD7Chunk140_scores priceD7Chunk140 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk140) 9330821018910720000000000000000 449981723520) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk140_checked : compactChargeCheck geometryD7Chunk140 priceD7Chunk140 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk140_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk140_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk140) 9330821018910720000000000000000 449981723520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk140_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk143 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨285891023367520000000, 0⟩, ⟨285891093214800000000, 0⟩)
  | .score2 => (⟨0, 508250502812967544050⟩, ⟨0, 508250378640105840220⟩)
  | .score3 => (⟨857673070102560000000, 0⟩, ⟨857673279644400000000, 0⟩)
  | .score4 => (⟨3186918515334231104948, 0⟩, ⟨3186919293944161755270, 0⟩)
  | .residual1 => (⟨285891023367520000000, 0⟩, ⟨285891093214800000000, 0⟩)
  | .residual2 => (⟨508250378640105840220, 0⟩, ⟨508250502812967544050, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨71472755841880000000, 0⟩, ⟨71472773303700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk143_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk161 compactSamplesD7Chunk161_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk143_ledger : (compactLinkedCheck geometryD7Chunk143 priceD7Chunk143_scores priceD7Chunk143 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk143) 9330821018910720000000000000000 4006389860282880) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk143_checked : compactChargeCheck geometryD7Chunk143 priceD7Chunk143 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk143_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk143_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk143) 9330821018910720000000000000000 4006389860282880 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk143_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk146 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨310003598111640000000, 0⟩, ⟨310003664547120000000, 0⟩)
  | .score2 => (⟨0, 264076957481767431380⟩, ⟨0, 264076900888631821610⟩)
  | .score3 => (⟨671674462575220000000, 0⟩, ⟨671674606518760000000, 0⟩)
  | .score4 => (⟨2316620354764248263226, 0⟩, ⟨2316620851228760881908, 0⟩)
  | .residual1 => (⟨310003598111640000000, 0⟩, ⟨310003664547120000000, 0⟩)
  | .residual2 => (⟨264076900888631821610, 0⟩, ⟨264076957481767431380, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51667266351940000000, 0⟩, ⟨51667277424520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk146_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk164 compactSamplesD7Chunk164_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk146_ledger : (compactLinkedCheck geometryD7Chunk146 priceD7Chunk146_scores priceD7Chunk146 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk146) 9330821018910720000000000000000 2895861018355200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk146_checked : compactChargeCheck geometryD7Chunk146 priceD7Chunk146 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk146_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk146_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk146) 9330821018910720000000000000000 2895861018355200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk146_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk147 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨311094172702240000000, 0⟩, ⟨311094244752800000000, 0⟩)
  | .score2 => (⟨0, 120980915870378371650⟩, ⟨0, 120980887850757678570⟩)
  | .score3 => (⟨544414802228920000000, 0⟩, ⟨544414928317400000000, 0⟩)
  | .score4 => (⟨1753222101381450447686, 0⟩, ⟨1753222507434167898670, 0⟩)
  | .residual1 => (⟨311094172702240000000, 0⟩, ⟨311094244752800000000, 0⟩)
  | .residual2 => (⟨120980887850757678570, 0⟩, ⟨120980915870378371650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38886771587780000000, 0⟩, ⟨38886780594100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk147_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk165 compactSamplesD7Chunk165_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk147_ledger : (compactLinkedCheck geometryD7Chunk147 priceD7Chunk147_scores priceD7Chunk147 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk147) 9330821018910720000000000000000 2179366945862400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk147_checked : compactChargeCheck geometryD7Chunk147 priceD7Chunk147 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk147_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk147_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk147) 9330821018910720000000000000000 2179366945862400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk147_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk148 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨234055566008400000000, 0⟩, ⟨234055587566600000000, 0⟩)
  | .score2 => (⟨0, 26006068470656844290⟩, ⟨0, 26006066075311229460⟩)
  | .score3 => (⟨351083349012600000000, 0⟩, ⟨351083381349900000000, 0⟩)
  | .score4 => (⟨1061051692488996692580, 0⟩, ⟨1061051790219484316170, 0⟩)
  | .residual1 => (⟨234055566008400000000, 0⟩, ⟨234055587566600000000, 0⟩)
  | .residual2 => (⟨26006066075311229460, 0⟩, ⟨26006068470656844290, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23405556600840000000, 0⟩, ⟨23405558756660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk148_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk166 compactSamplesD7Chunk166_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk148_ledger : (compactLinkedCheck geometryD7Chunk148 priceD7Chunk148_scores priceD7Chunk148 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk148) 9330821018910720000000000000000 1311604797968640) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk148_checked : compactChargeCheck geometryD7Chunk148 priceD7Chunk148 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk148_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk148_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk148) 9330821018910720000000000000000 1311604797968640 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk148_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk149 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 50608463199500000000⟩, ⟨0, 50608460333000000000⟩)
  | .score2 => (⟨0, 85472052512478019740⟩, ⟨0, 85472047671279077160⟩)
  | .score3 => (⟨10121692066600000000, 0⟩, ⟨10121692639900000000, 0⟩)
  | .score4 => (⟨173498622156695555560, 0⟩, ⟨173498631983783697340, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨85472047671279077160, 0⟩, ⟨85472052512478019740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4048676826640000000, 0⟩, ⟨4048677055960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk149_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk167 compactSamplesD7Chunk167_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk149_ledger : (compactLinkedCheck geometryD7Chunk149 priceD7Chunk149_scores priceD7Chunk149 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk149) 9330821018910720000000000000000 226268945416080) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk149_checked : compactChargeCheck geometryD7Chunk149 priceD7Chunk149 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk149_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk149_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk149) 9330821018910720000000000000000 226268945416080 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk149_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk150 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 106269724464750000000⟩, ⟨0, 106269718535190000000⟩)
  | .score2 => (⟨0, 193422097330618356750⟩, ⟨0, 193422086538194294070⟩)
  | .score3 => (⟨35423239511730000000, 0⟩, ⟨35423241488250000000, 0⟩)
  | .score4 => (⟨436223858243325062394, 0⟩, ⟨436223882583424730850, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨193422086538194294070, 0⟩, ⟨193422097330618356750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10120925574780000000, 0⟩, ⟨10120926139500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk150_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk168 compactSamplesD7Chunk168_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk150_ledger : (compactLinkedCheck geometryD7Chunk150 priceD7Chunk150_scores priceD7Chunk150 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk150) 9330821018910720000000000000000 565602053895900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk150_checked : compactChargeCheck geometryD7Chunk150 priceD7Chunk150 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk150_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk150_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk150) 9330821018910720000000000000000 565602053895900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk150_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk151 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 86178197566740000000⟩, ⟨0, 86178169065900000000⟩)
  | .score2 => (⟨0, 177988909865077672596⟩, ⟨0, 177988851000613282860⟩)
  | .score3 => (⟨50693040627000000000, 0⟩, ⟨50693057392200000000, 0⟩)
  | .score4 => (⟨439239020883690924300, 0⟩, ⟨439239166148799148980, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨177988851000613282860, 0⟩, ⟨177988909865077672596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10138608125400000000, 0⟩, ⟨10138611478440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk151_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk169 compactSamplesD7Chunk169_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk151_ledger : (compactLinkedCheck geometryD7Chunk151 priceD7Chunk151_scores priceD7Chunk151 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk151) 9330821018910720000000000000000 565742673184500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk151_checked : compactChargeCheck geometryD7Chunk151 priceD7Chunk151 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk151_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk151_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk151) 9330821018910720000000000000000 565742673184500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk151_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk153 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 240388085081860000000⟩, ⟨0, 240388011539600000000⟩)
  | .score2 => (⟨0, 634308330735747365972⟩, ⟨0, 634308138425211941200⟩)
  | .score3 => (⟨283025299941450000000, 0⟩, ⟨283025384721210000000, 0⟩)
  | .score4 => (⟨1860367641009802078860, 0⟩, ⟨1860368202796629500488, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨634308138425211941200, 0⟩, ⟨634308330735747365972, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42603798491600000000, 0⟩, ⟨42603811359320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk153_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk171 compactSamplesD7Chunk171_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk172 compactSamplesD7Chunk172_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk153_ledger : (compactLinkedCheck geometryD7Chunk153 priceD7Chunk153_scores priceD7Chunk153 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk153) 9330821018910720000000000000000 2376119227374900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk153_checked : compactChargeCheck geometryD7Chunk153 priceD7Chunk153 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk153_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk153_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk153) 9330821018910720000000000000000 2376119227374900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk153_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk157 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 87972875319780000000⟩, ⟨0, 87972844257030000000⟩)
  | .score2 => (⟨0, 1837654783026120854532⟩, ⟨0, 1837654134160082272182⟩)
  | .score3 => (⟨1759456885140600000000, 0⟩, ⟨1759457506395600000000, 0⟩)
  | .score4 => (⟨7788038930876574409830, 0⟩, ⟨7788041680792282412580, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1837654134160082272182, 0⟩, ⟨1837654783026120854532, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨175945688514060000000, 0⟩, ⟨175945750639560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk157_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk176 compactSamplesD7Chunk176_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk157_ledger : (compactLinkedCheck geometryD7Chunk157 priceD7Chunk157_scores priceD7Chunk157 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk157) 9330821018910720000000000000000 9791665155027000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk157_checked : compactChargeCheck geometryD7Chunk157 priceD7Chunk157 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk157_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk157_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk157) 9330821018910720000000000000000 9791665155027000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk157_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk164 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 40637093004330000000⟩, ⟨0, 40637076723770000000⟩)
  | .score2 => (⟨0, 848863334934033047802⟩, ⟨0, 848862994851378643338⟩)
  | .score3 => (⟨812741534475400000000, 0⟩, ⟨812741860086600000000, 0⟩)
  | .score4 => (⟨3597509415940573578970, 0⟩, ⟨3597510857222098205130, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨848862994851378643338, 0⟩, ⟨848863334934033047802, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81274153447540000000, 0⟩, ⟨81274186008660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk164_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk183 compactSamplesD7Chunk183_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk164_ledger : (compactLinkedCheck geometryD7Chunk164 priceD7Chunk164_scores priceD7Chunk164 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk164) 9330821018910720000000000000000 4525378908321600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk164_checked : compactChargeCheck geometryD7Chunk164 priceD7Chunk164 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk164_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk164_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk164) 9330821018910720000000000000000 4525378908321600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk164_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk174 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨121901515179870000000, 0⟩, ⟨121901554486470000000, 0⟩)
  | .score2 => (⟨0, 686260217464840253906⟩, ⟨0, 686259996183364579226⟩)
  | .score3 => (⟨893944444652380000000, 0⟩, ⟨893944732900780000000, 0⟩)
  | .score4 => (⟨3617378401666166191654, 0⟩, ⟨3617379568073701595374, 0⟩)
  | .residual1 => (⟨121901515179870000000, 0⟩, ⟨121901554486470000000, 0⟩)
  | .residual2 => (⟨686259996183364579226, 0⟩, ⟨686260217464840253906, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81267676786580000000, 0⟩, ⟨81267702990980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk174_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk193 compactSamplesD7Chunk193_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk174_ledger : (compactLinkedCheck geometryD7Chunk174 priceD7Chunk174_scores priceD7Chunk174 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk174) 9330821018910720000000000000000 4524816431167200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk174_checked : compactChargeCheck geometryD7Chunk174 priceD7Chunk174 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk174_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk174_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk174) 9330821018910720000000000000000 4524816431167200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk174_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk177 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨410428071012570000000, 0⟩, ⟨410428611845190000000, 0⟩)
  | .score2 => (⟨0, 1945734379652205068490⟩, ⟨0, 1945731815706632072470⟩)
  | .score3 => (⟨2599377783079610000000, 0⟩, ⟨2599381208352870000000, 0⟩)
  | .score4 => (⟨12200460658665307542098, 0⟩, ⟨12200476735555679474766, 0⟩)
  | .residual1 => (⟨410428071012570000000, 0⟩, ⟨410428611845190000000, 0⟩)
  | .residual2 => (⟨1945731815706632072470, 0⟩, ⟨1945734379652205068490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨273618714008380000000, 0⟩, ⟨273619074563460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk177_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk196 compactSamplesD7Chunk196_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk177_ledger : (compactLinkedCheck geometryD7Chunk177 priceD7Chunk177_scores priceD7Chunk177 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk177) 9330821018910720000000000000000 15252690835370520) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk177_checked : compactChargeCheck geometryD7Chunk177 priceD7Chunk177 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk177_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk177_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk177) 9330821018910720000000000000000 15252690835370520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk177_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk178 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨71153546312590000000, 0⟩, ⟨71153561834110000000, 0⟩)
  | .score2 => (⟨0, 140048183079247776186⟩, ⟨0, 140048152528975680234⟩)
  | .score3 => (⟨254119808259250000000, 0⟩, ⟨254119863693250000000, 0⟩)
  | .score4 => (⟨909426049269325457690, 0⟩, ⟨909426247652615452010, 0⟩)
  | .residual1 => (⟨71153546312590000000, 0⟩, ⟨71153561834110000000, 0⟩)
  | .residual2 => (⟨140048152528975680234, 0⟩, ⟨140048183079247776186, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20329584660740000000, 0⟩, ⟨20329589095460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk178_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk197 compactSamplesD7Chunk197_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk178_ledger : (compactLinkedCheck geometryD7Chunk178 priceD7Chunk178_scores priceD7Chunk178 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk178) 9330821018910720000000000000000 1131485346369000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk178_checked : compactChargeCheck geometryD7Chunk178 priceD7Chunk178 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk178_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk178_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk178) 9330821018910720000000000000000 1131485346369000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk178_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk022 : List (ChamberPacket 6) := [geometryD7Chunk022Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_checked : geometryD7Chunk022.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk022_misc
    geometryD7Chunk022_vertices_all geometryD7Chunk022_planes_all geometryD7Chunk022_pairs_all geometryD7Chunk022_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk023 : List (ChamberPacket 6) := [geometryD7Chunk023Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_checked : geometryD7Chunk023.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk023_misc
    geometryD7Chunk023_vertices_all geometryD7Chunk023_planes_all geometryD7Chunk023_pairs_all geometryD7Chunk023_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk024 : List (ChamberPacket 6) := [geometryD7Chunk024Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_checked : geometryD7Chunk024.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk024_misc
    geometryD7Chunk024_vertices_all geometryD7Chunk024_planes_all geometryD7Chunk024_pairs_all geometryD7Chunk024_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk027 : List (ChamberPacket 6) := [geometryD7Chunk027Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_checked : geometryD7Chunk027.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk027_misc
    geometryD7Chunk027_vertices_all geometryD7Chunk027_planes_all geometryD7Chunk027_pairs_all geometryD7Chunk027_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk028 : List (ChamberPacket 6) := [geometryD7Chunk028Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_checked : geometryD7Chunk028.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk028_misc
    geometryD7Chunk028_vertices_all geometryD7Chunk028_planes_all geometryD7Chunk028_pairs_all geometryD7Chunk028_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk029 : List (ChamberPacket 6) := [geometryD7Chunk029Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_checked : geometryD7Chunk029.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk029_misc
    geometryD7Chunk029_vertices_all geometryD7Chunk029_planes_all geometryD7Chunk029_pairs_all geometryD7Chunk029_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk030 : List (ChamberPacket 6) := [geometryD7Chunk030Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_checked : geometryD7Chunk030.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk030_misc
    geometryD7Chunk030_vertices_all geometryD7Chunk030_planes_all geometryD7Chunk030_pairs_all geometryD7Chunk030_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk026 : List (ChamberPacket 6) := [geometryD7Chunk026Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_checked : geometryD7Chunk026.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk026_misc
    geometryD7Chunk026_vertices_all geometryD7Chunk026_planes_all geometryD7Chunk026_pairs_all geometryD7Chunk026_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk032 : List (ChamberPacket 6) := [geometryD7Chunk032Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_checked : geometryD7Chunk032.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk032_misc
    geometryD7Chunk032_vertices_all geometryD7Chunk032_planes_all geometryD7Chunk032_pairs_all geometryD7Chunk032_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk035 : List (ChamberPacket 6) := [geometryD7Chunk035Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_checked : geometryD7Chunk035.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk035_misc
    geometryD7Chunk035_vertices_all geometryD7Chunk035_planes_all geometryD7Chunk035_pairs_all geometryD7Chunk035_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk037 : List (ChamberPacket 6) := [geometryD7Chunk037Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_checked : geometryD7Chunk037.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk037_misc
    geometryD7Chunk037_vertices_all geometryD7Chunk037_planes_all geometryD7Chunk037_pairs_all geometryD7Chunk037_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk036 : List (ChamberPacket 6) := [geometryD7Chunk036Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_checked : geometryD7Chunk036.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk036_misc
    geometryD7Chunk036_vertices_all geometryD7Chunk036_planes_all geometryD7Chunk036_pairs_all geometryD7Chunk036_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk039 : List (ChamberPacket 6) := [geometryD7Chunk039Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_checked : geometryD7Chunk039.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk039_misc
    geometryD7Chunk039_vertices_all geometryD7Chunk039_planes_all geometryD7Chunk039_pairs_all geometryD7Chunk039_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk040 : List (ChamberPacket 6) := [geometryD7Chunk040Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_checked : geometryD7Chunk040.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk040_misc
    geometryD7Chunk040_vertices_all geometryD7Chunk040_planes_all geometryD7Chunk040_pairs_all geometryD7Chunk040_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk042 : List (ChamberPacket 6) := [geometryD7Chunk042Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_checked : geometryD7Chunk042.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk042_misc
    geometryD7Chunk042_vertices_all geometryD7Chunk042_planes_all geometryD7Chunk042_pairs_all geometryD7Chunk042_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk043 : List (ChamberPacket 6) := [geometryD7Chunk043Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_checked : geometryD7Chunk043.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk043_misc
    geometryD7Chunk043_vertices_all geometryD7Chunk043_planes_all geometryD7Chunk043_pairs_all geometryD7Chunk043_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk044 : List (ChamberPacket 6) := [geometryD7Chunk044Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_checked : geometryD7Chunk044.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk044_misc
    geometryD7Chunk044_vertices_all geometryD7Chunk044_planes_all geometryD7Chunk044_pairs_all geometryD7Chunk044_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk041 : List (ChamberPacket 6) := [geometryD7Chunk041Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_checked : geometryD7Chunk041.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk041_misc
    geometryD7Chunk041_vertices_all geometryD7Chunk041_planes_all geometryD7Chunk041_pairs_all geometryD7Chunk041_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk047 : List (ChamberPacket 6) := [geometryD7Chunk047Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_checked : geometryD7Chunk047.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk047_misc
    geometryD7Chunk047_vertices_all geometryD7Chunk047_planes_all geometryD7Chunk047_pairs_all geometryD7Chunk047_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk046 : List (ChamberPacket 6) := [geometryD7Chunk046Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_checked : geometryD7Chunk046.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk046_misc
    geometryD7Chunk046_vertices_all geometryD7Chunk046_planes_all geometryD7Chunk046_pairs_all geometryD7Chunk046_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk049 : List (ChamberPacket 6) := [geometryD7Chunk049Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_checked : geometryD7Chunk049.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk049_misc
    geometryD7Chunk049_vertices_all geometryD7Chunk049_planes_all geometryD7Chunk049_pairs_all geometryD7Chunk049_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk050 : List (ChamberPacket 6) := [geometryD7Chunk050Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_checked : geometryD7Chunk050.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk050_misc
    geometryD7Chunk050_vertices_all geometryD7Chunk050_planes_all geometryD7Chunk050_pairs_all geometryD7Chunk050_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk052 : List (ChamberPacket 6) := [geometryD7Chunk052Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_checked : geometryD7Chunk052.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk052_misc
    geometryD7Chunk052_vertices_all geometryD7Chunk052_planes_all geometryD7Chunk052_pairs_all geometryD7Chunk052_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk051 : List (ChamberPacket 6) := [geometryD7Chunk051Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_checked : geometryD7Chunk051.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk051_misc
    geometryD7Chunk051_vertices_all geometryD7Chunk051_planes_all geometryD7Chunk051_pairs_all geometryD7Chunk051_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk053 : List (ChamberPacket 6) := [geometryD7Chunk053Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_checked : geometryD7Chunk053.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk053_misc
    geometryD7Chunk053_vertices_all geometryD7Chunk053_planes_all geometryD7Chunk053_pairs_all geometryD7Chunk053_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk054 : List (ChamberPacket 6) := [geometryD7Chunk054Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_checked : geometryD7Chunk054.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk054_misc
    geometryD7Chunk054_vertices_all geometryD7Chunk054_planes_all geometryD7Chunk054_pairs_all geometryD7Chunk054_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk057 : List (ChamberPacket 6) := [geometryD7Chunk057Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_checked : geometryD7Chunk057.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk057_misc
    geometryD7Chunk057_vertices_all geometryD7Chunk057_planes_all geometryD7Chunk057_pairs_all geometryD7Chunk057_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk059 : List (ChamberPacket 6) := [geometryD7Chunk059Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_checked : geometryD7Chunk059.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk059_misc
    geometryD7Chunk059_vertices_all geometryD7Chunk059_planes_all geometryD7Chunk059_pairs_all geometryD7Chunk059_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk060 : List (ChamberPacket 6) := [geometryD7Chunk060Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_checked : geometryD7Chunk060.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk060_misc
    geometryD7Chunk060_vertices_all geometryD7Chunk060_planes_all geometryD7Chunk060_pairs_all geometryD7Chunk060_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk056 : List (ChamberPacket 6) := [geometryD7Chunk056Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_checked : geometryD7Chunk056.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk056_misc
    geometryD7Chunk056_vertices_all geometryD7Chunk056_planes_all geometryD7Chunk056_pairs_all geometryD7Chunk056_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk063 : List (ChamberPacket 6) := [geometryD7Chunk063Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_checked : geometryD7Chunk063.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk063_misc
    geometryD7Chunk063_vertices_all geometryD7Chunk063_planes_all geometryD7Chunk063_pairs_all geometryD7Chunk063_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk064 : List (ChamberPacket 6) := [geometryD7Chunk064Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_checked : geometryD7Chunk064.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk064_misc
    geometryD7Chunk064_vertices_all geometryD7Chunk064_planes_all geometryD7Chunk064_pairs_all geometryD7Chunk064_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk069 : List (ChamberPacket 6) := [geometryD7Chunk069Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_checked : geometryD7Chunk069.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk069_misc
    geometryD7Chunk069_vertices_all geometryD7Chunk069_planes_all geometryD7Chunk069_pairs_all geometryD7Chunk069_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk070 : List (ChamberPacket 6) := [geometryD7Chunk070Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_checked : geometryD7Chunk070.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk070_misc
    geometryD7Chunk070_vertices_all geometryD7Chunk070_planes_all geometryD7Chunk070_pairs_all geometryD7Chunk070_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk066 : List (ChamberPacket 6) := [geometryD7Chunk066Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_checked : geometryD7Chunk066.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk066_misc
    geometryD7Chunk066_vertices_all geometryD7Chunk066_planes_all geometryD7Chunk066_pairs_all geometryD7Chunk066_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk072 : List (ChamberPacket 6) := [geometryD7Chunk072Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_checked : geometryD7Chunk072.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk072_misc
    geometryD7Chunk072_vertices_all geometryD7Chunk072_planes_all geometryD7Chunk072_pairs_all geometryD7Chunk072_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk073 : List (ChamberPacket 6) := [geometryD7Chunk073Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_checked : geometryD7Chunk073.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk073_misc
    geometryD7Chunk073_vertices_all geometryD7Chunk073_planes_all geometryD7Chunk073_pairs_all geometryD7Chunk073_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk074 : List (ChamberPacket 6) := [geometryD7Chunk074Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_checked : geometryD7Chunk074.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk074_misc
    geometryD7Chunk074_vertices_all geometryD7Chunk074_planes_all geometryD7Chunk074_pairs_all geometryD7Chunk074_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk075 : List (ChamberPacket 6) := [geometryD7Chunk075Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_checked : geometryD7Chunk075.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk075_misc
    geometryD7Chunk075_vertices_all geometryD7Chunk075_planes_all geometryD7Chunk075_pairs_all geometryD7Chunk075_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk071 : List (ChamberPacket 6) := [geometryD7Chunk071Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_checked : geometryD7Chunk071.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk071_misc
    geometryD7Chunk071_vertices_all geometryD7Chunk071_planes_all geometryD7Chunk071_pairs_all geometryD7Chunk071_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk077 : List (ChamberPacket 6) := [geometryD7Chunk077Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_checked : geometryD7Chunk077.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk077_misc
    geometryD7Chunk077_vertices_all geometryD7Chunk077_planes_all geometryD7Chunk077_pairs_all geometryD7Chunk077_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk078 : List (ChamberPacket 6) := [geometryD7Chunk078Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_checked : geometryD7Chunk078.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk078_misc
    geometryD7Chunk078_vertices_all geometryD7Chunk078_planes_all geometryD7Chunk078_pairs_all geometryD7Chunk078_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk079 : List (ChamberPacket 6) := [geometryD7Chunk079Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_checked : geometryD7Chunk079.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk079_misc
    geometryD7Chunk079_vertices_all geometryD7Chunk079_planes_all geometryD7Chunk079_pairs_all geometryD7Chunk079_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk076 : List (ChamberPacket 6) := [geometryD7Chunk076Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_checked : geometryD7Chunk076.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk076_misc
    geometryD7Chunk076_vertices_all geometryD7Chunk076_planes_all geometryD7Chunk076_pairs_all geometryD7Chunk076_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk083 : List (ChamberPacket 6) := [geometryD7Chunk083Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_checked : geometryD7Chunk083.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk083_misc
    geometryD7Chunk083_vertices_all geometryD7Chunk083_planes_all geometryD7Chunk083_pairs_all geometryD7Chunk083_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk081 : List (ChamberPacket 6) := [geometryD7Chunk081Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_checked : geometryD7Chunk081.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk081_misc
    geometryD7Chunk081_vertices_all geometryD7Chunk081_planes_all geometryD7Chunk081_pairs_all geometryD7Chunk081_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk084 : List (ChamberPacket 6) := [geometryD7Chunk084Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_checked : geometryD7Chunk084.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk084_misc
    geometryD7Chunk084_vertices_all geometryD7Chunk084_planes_all geometryD7Chunk084_pairs_all geometryD7Chunk084_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk085 : List (ChamberPacket 6) := [geometryD7Chunk085Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_checked : geometryD7Chunk085.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk085_misc
    geometryD7Chunk085_vertices_all geometryD7Chunk085_planes_all geometryD7Chunk085_pairs_all geometryD7Chunk085_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk087 : List (ChamberPacket 6) := [geometryD7Chunk087Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_checked : geometryD7Chunk087.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk087_misc
    geometryD7Chunk087_vertices_all geometryD7Chunk087_planes_all geometryD7Chunk087_pairs_all geometryD7Chunk087_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk088 : List (ChamberPacket 6) := [geometryD7Chunk088Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_checked : geometryD7Chunk088.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk088_misc
    geometryD7Chunk088_vertices_all geometryD7Chunk088_planes_all geometryD7Chunk088_pairs_all geometryD7Chunk088_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk089 : List (ChamberPacket 6) := [geometryD7Chunk089Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_checked : geometryD7Chunk089.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk089_misc
    geometryD7Chunk089_vertices_all geometryD7Chunk089_planes_all geometryD7Chunk089_pairs_all geometryD7Chunk089_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk097 : List (ChamberPacket 6) := [geometryD7Chunk097Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_checked : geometryD7Chunk097.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk097_misc
    geometryD7Chunk097_vertices_all geometryD7Chunk097_planes_all geometryD7Chunk097_pairs_all geometryD7Chunk097_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk100 : List (ChamberPacket 6) := [geometryD7Chunk100Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_checked : geometryD7Chunk100.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk100_misc
    geometryD7Chunk100_vertices_all geometryD7Chunk100_planes_all geometryD7Chunk100_pairs_all geometryD7Chunk100_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk102 : List (ChamberPacket 6) := [geometryD7Chunk102Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_checked : geometryD7Chunk102.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk102_misc
    geometryD7Chunk102_vertices_all geometryD7Chunk102_planes_all geometryD7Chunk102_pairs_all geometryD7Chunk102_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk104 : List (ChamberPacket 6) := [geometryD7Chunk104Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_checked : geometryD7Chunk104.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk104_misc
    geometryD7Chunk104_vertices_all geometryD7Chunk104_planes_all geometryD7Chunk104_pairs_all geometryD7Chunk104_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk117 : List (ChamberPacket 6) := [geometryD7Chunk117Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_checked : geometryD7Chunk117.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk117_misc
    geometryD7Chunk117_vertices_all geometryD7Chunk117_planes_all geometryD7Chunk117_pairs_all geometryD7Chunk117_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk118 : List (ChamberPacket 6) := [geometryD7Chunk118Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_checked : geometryD7Chunk118.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk118_misc
    geometryD7Chunk118_vertices_all geometryD7Chunk118_planes_all geometryD7Chunk118_pairs_all geometryD7Chunk118_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD7Chunk116 : List (ChamberPacket 6) := [geometryD7Chunk116Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_checked : geometryD7Chunk116.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk116_misc
    geometryD7Chunk116_vertices_all geometryD7Chunk116_planes_all geometryD7Chunk116_pairs_all geometryD7Chunk116_rows_all, rfl⟩

end Goldbach.DS6.Finite
