import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersAssembly
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S1Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S2Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S3Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S4Exact
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S5Exact

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225DegreeD3 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

noncomputable section

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def compactPacketsD3 : List (ChamberPacket 2) :=
  geometryD3Chunk001

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD3_checked :
    compactPacketsD3.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  exact geometryD3Chunk001_checked

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD3_signatures :
    (compactPacketsD3.map ChamberPacket.signature).Nodup := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD3_volume :
    volumeSumCheck (packetsToGeometry compactPacketsD3) 12960000 406272 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD3_root :
    (406272 : ℝ) / 12960000 = (1 - (3 : ℝ) * (compact225.exponent : ℝ))^2 /
      ((3 : ℕ).factorial * (2 : ℕ).factorial : ℕ) := by norm_num [compact225, Nat.factorial]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem compactPacketsD3_rules (s : ℕ) (hs : s ∈ [1, 2, 3, 4, 5]) :
    ((massRule 3 s).cubature 3).Exact (2*s+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD3S1_exact
  · exact compactRuleD3S2_exact
  · exact compactRuleD3S3_exact
  · exact compactRuleD3S4_exact
  · exact compactRuleD3S5_exact

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def compactPartitionD3 : DegreePartition compactGrid compact225.exponent 2 :=
  partitionOfPackets compactPacketsD3 compact225_grid (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root

end
end Goldbach.DS6.Finite
