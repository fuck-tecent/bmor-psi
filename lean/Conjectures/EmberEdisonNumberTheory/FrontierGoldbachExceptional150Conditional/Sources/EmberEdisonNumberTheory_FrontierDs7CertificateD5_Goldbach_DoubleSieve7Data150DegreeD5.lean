import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page001
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page002
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page003
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page004
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page005
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page006
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page007
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page008
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page009
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page010
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page011
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page012
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page013
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page014
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page015
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page016
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page017
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeD5Page018

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeD5 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Blocks : List (List (ChamberPacket 4) × ℕ) :=
  w150D5Page001 ++
  w150D5Page002 ++
  w150D5Page003 ++
  w150D5Page004 ++
  w150D5Page005 ++
  w150D5Page006 ++
  w150D5Page007 ++
  w150D5Page008 ++
  w150D5Page009 ++
  w150D5Page010 ++
  w150D5Page011 ++
  w150D5Page012 ++
  w150D5Page013 ++
  w150D5Page014 ++
  w150D5Page015 ++
  w150D5Page016 ++
  w150D5Page017 ++
  w150D5Page018

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packets : List (ChamberPacket 4) := w150D5Blocks.flatMap Prod.fst

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packets_checked : w150D5Packets.all (·.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simp only [w150D5Packets, w150D5Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D5Page001_checked, w150D5Page002_checked, w150D5Page003_checked, w150D5Page004_checked, w150D5Page005_checked, w150D5Page006_checked, w150D5Page007_checked, w150D5Page008_checked, w150D5Page009_checked, w150D5Page010_checked, w150D5Page011_checked, w150D5Page012_checked, w150D5Page013_checked, w150D5Page014_checked, w150D5Page015_checked, w150D5Page016_checked, w150D5Page017_checked, w150D5Page018_checked]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packets_signatures : (w150D5Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D5Packets, w150D5Blocks, List.flatMap_append, List.map_append,
    w150D5Page001_signatures, w150D5Page002_signatures, w150D5Page003_signatures, w150D5Page004_signatures, w150D5Page005_signatures, w150D5Page006_signatures, w150D5Page007_signatures, w150D5Page008_signatures, w150D5Page009_signatures, w150D5Page010_signatures, w150D5Page011_signatures, w150D5Page012_signatures, w150D5Page013_signatures, w150D5Page014_signatures, w150D5Page015_signatures, w150D5Page016_signatures, w150D5Page017_signatures, w150D5Page018_signatures]
  apply signaturesNodup_of_check (fuel := 10)
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packets_volume : volumeSumCheck (packetsToGeometry w150D5Packets) 96745881600000000 607191552000 = true := by
  apply volumeSumCheck_blocks w150D5Blocks (by decide)
  simp only [w150D5Blocks, List.all_append, Bool.and_self, w150D5Page001_volume, w150D5Page002_volume, w150D5Page003_volume, w150D5Page004_volume, w150D5Page005_volume, w150D5Page006_volume, w150D5Page007_volume, w150D5Page008_volume, w150D5Page009_volume, w150D5Page010_volume, w150D5Page011_volume, w150D5Page012_volume, w150D5Page013_volume, w150D5Page014_volume, w150D5Page015_volume, w150D5Page016_volume, w150D5Page017_volume, w150D5Page018_volume]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packets_root : (607191552000 : ℝ) / 96745881600000000 =
    (1 - (5 : ℝ) * (small150.exponent : ℝ))^4 / (Nat.factorial 5 * Nat.factorial 4 : ℕ) := by
  norm_num [small150, Nat.factorial]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packets_rules : ∀ s ∈ [1, 2, 3, 4, 5], ((massRule 5 s).cubature 5).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ruleD5S1_exact
  · exact compactRuleD5S2_exact
  · exact compactRuleD5S3_exact
  · exact compactRuleD5S4_exact
  · exact compactRuleD5S5_exact

end Goldbach.DS7.Finite
