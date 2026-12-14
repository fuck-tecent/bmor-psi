import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassRuleCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD4S1Part01 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD4S1Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [2, 0, 0, 0], [1, 1, 1, 0], [2, 1, 0, 0], [3, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD4S1Chunk001_checked :
    ((massRule 4 1).denCheck 12 && momentsD4S1Chunk001.all ((massRule 4 1).checkMoment 12)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
