import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassRuleCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD2S3Part01 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD2S3Chunk001 : List (List ℕ) :=
  [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [2, 2], [3, 1], [4, 0], [3, 2], [4, 1], [5, 0], [3, 3], [4, 2], [5, 1], [6, 0], [4, 3], [5, 2], [6, 1], [7, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD2S3Chunk001_checked :
    ((massRule 2 3).denCheck 24 && momentsD2S3Chunk001.all ((massRule 2 3).checkMoment 24)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
