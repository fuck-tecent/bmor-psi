import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6MassRuleEnumeration
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S3Part01

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD2S3Exact (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD2S3_orbits :
    momentRows 2 7 =
      momentsD2S3Chunk001 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD2S3_exact : ((massRule 2 3).cubature 2).Exact 7 := by
  have h1 := momentsD2S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD2S3Chunk001.all ((massRule 2 3).checkMoment 24) = true := h1.2
  apply massRule_exact_from_rows 1 3 24
  · exact h1.1
  · rw [compactRuleD2S3_orbits]
    exact checked1

end Goldbach.DS6.Finite
