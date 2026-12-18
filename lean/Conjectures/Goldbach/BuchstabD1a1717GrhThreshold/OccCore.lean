import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Core.lean.
The last cut has moved to one third.
-/

/-! Labelled prime factors and the logarithmic region for their product. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OC

def endpoints : Array ℕ := #[8640, 14880, 18750, 22272, 32000, 96000]
def edge (g : ℕ) : ℝ := (endpoints[g]?.getD 0 : ℝ) / 96000
def band (g : ℕ) : Set ℝ := Set.Ico (edge g) (edge (g+1))
def slots (v : List ℕ) := ([4,3,2,1,0] : List ℕ).flatMap fun i =>
  List.replicate (v[i]?.getD 0) i
def slot (d : ℕ) (v : List ℕ) (i : Fin (d+1)) := (slots v)[i.val]?.getD 0

variable {d r : ℕ}

def lastExp (t : Fin d → ℝ) := 1 - ∑ i, t i
def region (g : Fin (d+1) → ℕ) : Set (Fin d → ℝ) :=
  {t | (∀ i : Fin d, t i ∈ band (g i.castSucc)) ∧ lastExp t ∈ band (g (Fin.last d))}
def density (t : Fin d → ℝ) : ℝ := (∏ i, 1 / t i) * (1 / lastExp t)
def mass (g : Fin (d+1) → ℕ) : ℝ := ∫ t in region g, density t

def val (q : Fin r → ℕ) := ∏ i, q i
def primes (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (2*N+1)).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b

def pool (g : Fin r → ℕ) (N : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => primes N (edge (g i)) (edge (g i+1))

def shell (g : Fin r → ℕ) (N : ℕ) : Finset (Fin r → ℕ) :=
  (pool g N).filter fun q => val q < N ∧ (N-val q).Prime

def factorClass (N q : ℕ) : Fin 5 :=
  if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
  else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
  else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
  else if (q : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) then 3
  else 4

def occupation (N m : ℕ) :=
  let c := m.primeFactorsList.map (factorClass N)
  [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]

def applies (N p : ℕ) :=
  let m := N-p
  p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
  ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)

def targets (d : ℕ) (v : List ℕ) (N : ℕ) :=
  (range N).filter fun p =>
    applies N p ∧ ((N-p).primeFactorsList.length, occupation N (N-p)) = (d+1,v)

end OC
end
