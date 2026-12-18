import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD3_Goldbach_DoubleSieve7Data150DegreeD3Page001

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeD3 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D3Blocks : List (List (ChamberPacket 2) × ℕ) :=
  w150D3Page001

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D3Packets : List (ChamberPacket 2) := w150D3Blocks.flatMap Prod.fst

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D3Packets_checked : w150D3Packets.all (·.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simp only [w150D3Packets, w150D3Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D3Page001_checked]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D3Packets_signatures : (w150D3Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D3Packets, w150D3Blocks, List.flatMap_append, List.map_append,
    w150D3Page001_signatures]
  apply signaturesNodup_of_check (fuel := 8)
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D3Packets_volume : volumeSumCheck (packetsToGeometry w150D3Packets) 51840000 1660608 = true := by
  apply volumeSumCheck_blocks w150D3Blocks (by decide)
  simp only [w150D3Blocks, List.all_append, Bool.and_self, w150D3Page001_volume]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D3Packets_root : (1660608 : ℝ) / 51840000 =
    (1 - (3 : ℝ) * (small150.exponent : ℝ))^2 / (Nat.factorial 3 * Nat.factorial 2 : ℕ) := by
  norm_num [small150, Nat.factorial]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D3Packets_rules : ∀ s ∈ [1, 2, 3, 4, 5], ((massRule 3 s).cubature 3).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD3S1_exact
  · exact compactRuleD3S2_exact
  · exact compactRuleD3S3_exact
  · exact compactRuleD3S4_exact
  · exact compactRuleD3S5_exact

end Goldbach.DS7.Finite
