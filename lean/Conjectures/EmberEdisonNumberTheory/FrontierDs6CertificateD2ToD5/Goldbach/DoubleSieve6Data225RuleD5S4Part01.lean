import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassRuleCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225RuleD5S4Part01 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD5S4Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [2, 0, 0, 0, 0], [1, 1, 1, 0, 0], [2, 1, 0, 0, 0], [3, 0, 0, 0, 0], [1, 1, 1, 1, 0], [2, 1, 1, 0, 0], [2, 2, 0, 0, 0], [3, 1, 0, 0, 0], [4, 0, 0, 0, 0], [1, 1, 1, 1, 1], [2, 1, 1, 1, 0], [2, 2, 1, 0, 0], [3, 1, 1, 0, 0], [3, 2, 0, 0, 0], [4, 1, 0, 0, 0], [5, 0, 0, 0, 0], [2, 1, 1, 1, 1], [2, 2, 1, 1, 0], [2, 2, 2, 0, 0], [3, 1, 1, 1, 0], [3, 2, 1, 0, 0], [3, 3, 0, 0, 0], [4, 1, 1, 0, 0], [4, 2, 0, 0, 0], [5, 1, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD5S4Chunk001_checked :
    ((massRule 5 4).denCheck 45045 && momentsD5S4Chunk001.all ((massRule 5 4).checkMoment 45045)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD5S4Chunk002 : List (List ℕ) :=
  [[6, 0, 0, 0, 0], [2, 2, 1, 1, 1], [2, 2, 2, 1, 0], [3, 1, 1, 1, 1], [3, 2, 1, 1, 0], [3, 2, 2, 0, 0], [3, 3, 1, 0, 0], [4, 1, 1, 1, 0], [4, 2, 1, 0, 0], [4, 3, 0, 0, 0], [5, 1, 1, 0, 0], [5, 2, 0, 0, 0], [6, 1, 0, 0, 0], [7, 0, 0, 0, 0], [2, 2, 2, 1, 1], [2, 2, 2, 2, 0], [3, 2, 1, 1, 1], [3, 2, 2, 1, 0], [3, 3, 1, 1, 0], [3, 3, 2, 0, 0], [4, 1, 1, 1, 1], [4, 2, 1, 1, 0], [4, 2, 2, 0, 0], [4, 3, 1, 0, 0], [4, 4, 0, 0, 0], [5, 1, 1, 1, 0], [5, 2, 1, 0, 0], [5, 3, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD5S4Chunk002_checked :
    ((massRule 5 4).denCheck 45045 && momentsD5S4Chunk002.all ((massRule 5 4).checkMoment 45045)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD5S4Chunk003 : List (List ℕ) :=
  [[6, 1, 1, 0, 0], [6, 2, 0, 0, 0], [7, 1, 0, 0, 0], [8, 0, 0, 0, 0], [2, 2, 2, 2, 1], [3, 2, 2, 1, 1], [3, 2, 2, 2, 0], [3, 3, 1, 1, 1], [3, 3, 2, 1, 0], [3, 3, 3, 0, 0], [4, 2, 1, 1, 1], [4, 2, 2, 1, 0], [4, 3, 1, 1, 0], [4, 3, 2, 0, 0], [4, 4, 1, 0, 0], [5, 1, 1, 1, 1], [5, 2, 1, 1, 0], [5, 2, 2, 0, 0], [5, 3, 1, 0, 0], [5, 4, 0, 0, 0], [6, 1, 1, 1, 0], [6, 2, 1, 0, 0], [6, 3, 0, 0, 0], [7, 1, 1, 0, 0], [7, 2, 0, 0, 0], [8, 1, 0, 0, 0], [9, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD5S4Chunk003_checked :
    ((massRule 5 4).denCheck 45045 && momentsD5S4Chunk003.all ((massRule 5 4).checkMoment 45045)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
