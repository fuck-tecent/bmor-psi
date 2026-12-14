import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6MassRuleEnumeration
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD2S5Part01

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD2S5Exact (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD2S5_orbits :
    momentRows 2 11 =
      momentsD2S5Chunk001 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD2S5_exact : ((massRule 2 5).cubature 2).Exact 11 := by
  have h1 := momentsD2S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD2S5Chunk001.all ((massRule 2 5).checkMoment 120) = true := h1.2
  apply massRule_exact_from_rows 1 5 120
  · exact h1.1
  · rw [compactRuleD2S5_orbits]
    exact checked1

end Goldbach.DS6.Finite
