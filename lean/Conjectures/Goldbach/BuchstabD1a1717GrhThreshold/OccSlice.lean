import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccMesh

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Slice.lean.
The last cut has moved to one third.
-/

/-! Unweighted volume in a product interval. -/
open Finset
open scoped Classical
noncomputable section
namespace OC
variable {d r : ℕ}

def window (g : Fin r → ℕ) (N : ℕ) (a b : ℝ) (n : ℕ) :=
  (pool g N).filter fun q => (N:ℝ)^(1-Grid.step n) ≤ (val q:ℝ) ∧
    a*N ≤ (val q:ℝ) ∧ (val q:ℝ) ≤ b*N

namespace Grid

def inside (N n : ℕ) (i : Fin d → ℕ) :=
  Fintype.piFinset fun j => primes N (left n i j) (right n i j)

def fibre (N n : ℕ) (i : Fin d → ℕ) (a b : ℝ) (q : Fin d → ℕ) :=
  (range (2*N+1)).filter fun p : ℕ => p.Prime ∧ (N:ℝ)^(remLo n i) ≤ (p:ℝ) ∧
    a*N ≤ (val q:ℝ)*p ∧ (val q:ℝ)*p ≤ b*N

def piece (N n : ℕ) (i : Fin d → ℕ) (a b : ℝ) :=
  ∑ q ∈ inside N n i, (fibre N n i a b q).card

end Grid
end OC
end
