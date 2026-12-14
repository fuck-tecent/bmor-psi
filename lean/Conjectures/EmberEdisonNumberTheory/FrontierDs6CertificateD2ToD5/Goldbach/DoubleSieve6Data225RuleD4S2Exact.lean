import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6MassRuleEnumeration
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD4S2Part01

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD4S2Exact (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD4S2_orbits :
    momentRows 4 5 =
      momentsD4S2Chunk001 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD4S2_exact : ((massRule 4 2).cubature 4).Exact 5 := by
  have h1 := momentsD4S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S2Chunk001.all ((massRule 4 2).checkMoment 24) = true := h1.2
  apply massRule_exact_from_rows 3 2 24
  · exact h1.1
  · rw [compactRuleD4S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
