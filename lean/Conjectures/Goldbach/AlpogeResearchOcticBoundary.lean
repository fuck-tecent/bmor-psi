import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBridge
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OSUnified
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OKAll

/-!
# Equal sums of two eighth powers

We exclude the three exceptional plane equations by congruences, and exclude
the rational case by comparing the divisors of two vector fields. The
elliptic case is treated by transferring to a model over the algebraic
closure of the two-adic field. This only proves finiteness and provides
no numerical bound on the last possible solution.

Parts adapted from the Alpöge–Anonymous–Claude formalization, project 12,
original code copyright 2026 Levent Alpöge, readable edition copyright 2026
Andrew V. Sutherland. Version 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
We specialize the directional valuations and two-adic calculations to the
two inputs used below. The auxiliary files give their source modules.
We also use the published Goldbach.Octic results and the arithmetic
geometry library of OpenAI, with additional attributions in the files.

Licensed under the Apache License, Version 2.0. See LICENSE at the root of
this repository and https://www.apache.org/licenses/LICENSE-2.0 for the
terms. Distributed on an AS IS basis, without warranties or conditions
of any kind, either express or implied. Mathlib is licensed separately
under the Apache License, Version 2.0.
-/

theorem Conjectures.Goldbach.AlpogeResearchOcticBoundary : (by
  classical
  exact
    ∃ C : ℕ, ∀ a b c d : ℕ, 0<a → 0<b → 0<c → 0<d →
      Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    a ≤ b → c ≤ d → a < c → a^8+b^8=c^8+d^8 → a+b+c+d ≤ C) := by
  exact Goldbach.Octic.Boundary.boundary (Goldbach.Octic.Boundary.exceptional
    Arithmetic.SubIffFamCondition.boundary_model Arithmetic.SubIffFamCondition.boundary_box)
