import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data093

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data100 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0042 : List (ChamberPacket 5) := [w150D6Packet0042Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_checked : w150D6Packet0042.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0042_misc w150D6Packet0042_vertices_all_standard w150D6Packet0042_planes_all w150D6Packet0042_pairs_all w150D6Packet0042_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0042) 32651735040000000000000 113982105600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0047 : List (ChamberPacket 5) := [w150D6Packet0047Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_checked : w150D6Packet0047.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0047_misc w150D6Packet0047_vertices_all_standard w150D6Packet0047_planes_all w150D6Packet0047_pairs_all w150D6Packet0047_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0047) 32651735040000000000000 9634656000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0049 : List (ChamberPacket 5) := [w150D6Packet0049Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_checked : w150D6Packet0049.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0049_misc w150D6Packet0049_vertices_all_standard w150D6Packet0049_planes_all w150D6Packet0049_pairs_all w150D6Packet0049_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0049) 32651735040000000000000 25176620800 = true := by decide +kernel

end Goldbach.DS7.Finite
