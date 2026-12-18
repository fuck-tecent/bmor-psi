import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD2_Goldbach_DoubleSieve7Witness150D2Data001

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeD2Page001 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D2Page001 : List (List (ChamberPacket 1) × ℕ) := [
  (w150D2Packet0001, 1344)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Page001_checked : (w150D2Page001.flatMap Prod.fst).all (·.check witness150Geometry [1, 2, 3, 4]) = true := by
  simp only [w150D2Page001, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append,
    Bool.and_self, w150D2Packet0001_checked]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Page001_volume : w150D2Page001.all (fun b => volumeSumCheck (packetsToGeometry b.1) 3600 b.2) = true := by
  simp only [w150D2Page001, List.all_cons, List.all_nil, Bool.and_self,
    w150D2Packet0001_volume]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Page001_signatures : (w150D2Page001.flatMap Prod.fst).map ChamberPacket.signature =
    [72057585447993584, 36028788429029616, 18014389919547632, 9007190664806640, 4503591037436144, 2251791223750896, 1125891316908272, 562941363486960, 281466386776176, 140728898420848, 70360154243184, 35175782154352, 17583596109936, 8787503087921, 4389456577329, 2190433322801, 1090921697073, 541165887281] := rfl

end Goldbach.DS7.Finite
