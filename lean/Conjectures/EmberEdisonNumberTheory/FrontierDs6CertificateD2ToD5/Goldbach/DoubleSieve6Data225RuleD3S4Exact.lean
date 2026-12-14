import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6MassRuleEnumeration
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225RuleD3S4Part01

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD3S4Exact (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD3S4_orbits :
    momentRows 3 9 =
      momentsD3S4Chunk001 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactRuleD3S4_exact : ((massRule 3 4).cubature 3).Exact 9 := by
  have h1 := momentsD3S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD3S4Chunk001.all ((massRule 3 4).checkMoment 3465) = true := h1.2
  apply massRule_exact_from_rows 2 4 3465
  · exact h1.1
  · rw [compactRuleD3S4_orbits]
    exact checked1

end Goldbach.DS6.Finite
