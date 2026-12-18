import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs6CertificateD7
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page001
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page002
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page003
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page004
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page005
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeD7Page006

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeD7 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Blocks : List (List (ChamberPacket 6) × ℕ) :=
  w150D7Page001 ++
  w150D7Page002 ++
  w150D7Page003 ++
  w150D7Page004 ++
  w150D7Page005 ++
  w150D7Page006

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packets : List (ChamberPacket 6) := w150D7Blocks.flatMap Prod.fst

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packets_checked : w150D7Packets.all (·.check witness150Geometry [3, 4, 5]) = true := by
  simp only [w150D7Packets, w150D7Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D7Page001_checked, w150D7Page002_checked, w150D7Page003_checked, w150D7Page004_checked, w150D7Page005_checked, w150D7Page006_checked]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packets_signatures : (w150D7Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D7Packets, w150D7Blocks, List.flatMap_append, List.map_append,
    w150D7Page001_signatures, w150D7Page002_signatures, w150D7Page003_signatures, w150D7Page004_signatures, w150D7Page005_signatures, w150D7Page006_signatures]
  apply signaturesNodup_of_check (fuel := 8)
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packets_volume : volumeSumCheck (packetsToGeometry w150D7Packets) 431982454579200000000000000000 252260381915136000 = true := by
  apply volumeSumCheck_blocks w150D7Blocks (by decide)
  simp only [w150D7Blocks, List.all_append, Bool.and_self, w150D7Page001_volume, w150D7Page002_volume, w150D7Page003_volume, w150D7Page004_volume, w150D7Page005_volume, w150D7Page006_volume]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packets_root : (252260381915136000 : ℝ) / 431982454579200000000000000000 =
    (1 - (7 : ℝ) * (small150.exponent : ℝ))^6 / (Nat.factorial 7 * Nat.factorial 6 : ℕ) := by
  norm_num [small150, Nat.factorial]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packets_rules : ∀ s ∈ [3, 4, 5], ((massRule 7 s).cubature 7).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact compactRuleD7S3_exact
  · exact compactRuleD7S4_exact
  · exact compactRuleD7S5_exact

end Goldbach.DS7.Finite
