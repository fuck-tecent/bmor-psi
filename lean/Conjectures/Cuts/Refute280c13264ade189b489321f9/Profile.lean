import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

/-!
# Shared Definitions for Pittel's Second-Moment Conjecture

Inlined from `FormalConjecturesForMathlib.Combinatorics.StableMarriage.Unbalanced`.
-/

namespace StableMarriage.Unbalanced

/-- Complete strict rankings for `n` firms and `m` workers, with smaller ranks preferred. -/
structure Profile (n m : ℕ) where
  /-- Each firm's ranks of workers. -/
  firmRank : Fin n → Equiv.Perm (Fin m)
  /-- Each worker's ranks of firms. -/
  workerRank : Fin m → Equiv.Perm (Fin n)
  deriving Inhabited

instance {n m : ℕ} : Fintype (Profile n m) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n)))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.firmRank, p.workerRank)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A matching assigns every firm a distinct worker. -/
abbrev Matching (n m : ℕ) := Fin n ↪ Fin m

/-- A pair blocks if the firm prefers the worker, and the worker prefers the firm to its
assigned firm, if any. The universal condition is vacuous for an unmatched worker. -/
def IsBlockingPair {n m : ℕ} (p : Profile n m) (μ : Matching n m)
    (i : Fin n) (j : Fin m) : Prop :=
  μ i ≠ j ∧ p.firmRank i j < p.firmRank i (μ i) ∧
    ∀ k, μ k = j → p.workerRank j i < p.workerRank j k

/-- A matching is stable when it has no blocking pair. -/
def IsStable {n m : ℕ} (p : Profile n m) (μ : Matching n m) : Prop :=
  ∀ i j, ¬ IsBlockingPair p μ i j

/-- The number of stable matchings covering all firms. -/
noncomputable def numStableMatchings {n m : ℕ} (p : Profile n m) : ℕ := by
  classical
  exact Fintype.card {μ : Matching n m // IsStable p μ}

instance {n m : ℕ} : MeasurableSpace (Profile n m) := ⊤

/-- The joint law of independent uniform rankings on both sides. -/
noncomputable def uniformProfile (n m : ℕ) : MeasureTheory.Measure (Profile n m) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- The first moment of the number of stable matchings. -/
noncomputable def expectedNumStableMatchings (n m : ℕ) : ℝ :=
  ∫ p, (numStableMatchings p : ℝ) ∂(uniformProfile n m)

/-- The second moment of the number of stable matchings, under the same profile law. -/
noncomputable def secondMomentNumStableMatchings (n m : ℕ) : ℝ :=
  ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n m)

end StableMarriage.Unbalanced
