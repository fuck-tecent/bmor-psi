import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve5ScoreAuxCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6ChambersDetCompute (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

def laneNeg (a : Lanes) : Lanes := ⟨a.neg, a.pos⟩

def laneMul (a b : Lanes) : Lanes :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

def laneAbs (a : Lanes) : ℕ := (a.pos - a.neg) + (a.neg - a.pos)

def laneSubNat (a b : ℕ) : Lanes := ⟨a - b, b - a⟩

def determinant : (n : ℕ) → (Fin n → Fin n → Lanes) → Lanes
  | 0, _ => ⟨1, 0⟩
  | n + 1, M => Lanes.sum ((List.finRange (n + 1)).map fun j =>
    let pivot := M 0 j
    if pivot.pos = pivot.neg then ⟨0, 0⟩ else
      let term := laneMul pivot (determinant n fun i l => M i.succ (j.succAbove l))
      if j.val % 2 = 0 then term else laneNeg term)

end Goldbach.DS6.Finite
