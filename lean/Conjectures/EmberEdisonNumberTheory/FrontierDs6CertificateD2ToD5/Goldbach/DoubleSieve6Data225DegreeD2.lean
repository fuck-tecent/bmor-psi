import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersAssembly
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S2Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S3Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S4Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S5Exact

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225DegreeD2 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

noncomputable section

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def compactPacketsD2 : List (ChamberPacket 1) :=
  geometryD2Chunk001

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD2_checked :
    compactPacketsD2.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  exact geometryD2Chunk001_checked

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD2_signatures :
    (compactPacketsD2.map ChamberPacket.signature).Nodup := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD2_volume :
    volumeSumCheck (packetsToGeometry compactPacketsD2) 1800 668 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD2_root :
    (668 : ℝ) / 1800 = (1 - (2 : ℝ) * (compact225.exponent : ℝ))^1 /
      ((2 : ℕ).factorial * (1 : ℕ).factorial : ℕ) := by norm_num [compact225, Nat.factorial]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD2_rules (s : ℕ) (hs : s ∈ [2, 3, 4, 5]) :
    ((massRule 2 s).cubature 2).Exact (2*s+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact compactRuleD2S2_exact
  · exact compactRuleD2S3_exact
  · exact compactRuleD2S4_exact
  · exact compactRuleD2S5_exact

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def compactPartitionD2 : DegreePartition compactGrid compact225.exponent 1 :=
  partitionOfPackets compactPacketsD2 compact225_grid (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root

end
end Goldbach.DS6.Finite
