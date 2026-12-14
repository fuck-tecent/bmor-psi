import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T41

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti 12f052f135ad64b77f5eb238c44a85138a7b175d.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
section
section
namespace WeierstrassCurve.Projective
variable {R : Type*} [CommRing R] {W' : Projective R}
variable (W') in
def dblAddX (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ (2 : ℕ) * (-W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₂ * Q (0 : Fin 3) * Q (1 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3)
      - W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (1 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) ^ (2 : ℕ) - W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (2 : Fin 3) * (-W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) - 2 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 2 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - 2 * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      - W'.a₁ ^ (3 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      + W'.a₁ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (1 : Fin 3) ^ (2 : ℕ) * (W'.a₁ * Q (0 : Fin 3) ^ (2 : ℕ) + Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3))
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3)
      - 6 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 4 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (2 : Fin 3) ^ (2 : ℕ) * (-W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) - W'.a₃ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 6 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
      - 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₄ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      + W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₂ * W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ))
variable (W') in
def dblAddY (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ (2 : ℕ) * (-W'.a₂ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 3 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      - 2 * W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + 3 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (1 : Fin 3) * (W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (2 : Fin 3) * (-W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) + 9 * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ)
      + 6 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - 4 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) + 12 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 4 * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ (4 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₁ ^ (3 : ℕ) * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + 5 * W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ * W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₂ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ)
      - 3 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (1 : Fin 3) ^ (2 : ℕ) * (W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3) + Q (1 : Fin 3) ^ (2 : ℕ) + W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3))
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) + 6 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ (3 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      - 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (2 : Fin 3) ^ (2 : ℕ) * (3 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) - W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ)
      + W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) - W'.a₂ * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3)
      - 2 * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) - 3 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ ^ (3 : ℕ) * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ)
      + W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ * W'.a₂ * W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + 4 * W'.a₁ * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - 2 * W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      + W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ) + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ)
      - W'.a₃ ^ (4 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 6 * W'.a₃ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) - W'.a₄ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
      - 9 * W'.a₆ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ))
variable (W') in
def dblAddZ (P Q : Fin 3 → R) : R :=
  P (0 : Fin 3) ^ (2 : ℕ) * (3 * W'.a₁ * Q (0 : Fin 3) ^ (2 : ℕ) + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₁ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₁ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₂ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (1 : Fin 3) * (3 * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₂ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₃ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (0 : Fin 3) * P (2 : Fin 3) * (W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₂ * Q (0 : Fin 3) * Q (1 : Fin 3)
      + 2 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₁ * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (1 : Fin 3) ^ (2 : ℕ) * (W'.a₁ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) * Q (2 : Fin 3) + W'.a₃ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (1 : Fin 3) * P (2 : Fin 3) * (W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) + 2 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + Q (1 : Fin 3) ^ (2 : ℕ)
      + 2 * W'.a₃ * Q (1 : Fin 3) * Q (2 : Fin 3) + 2 * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
    + P (2 : Fin 3) ^ (2 : ℕ) * (W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) + W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) + W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3)
      + 2 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) + W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3)
      + W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (2 : ℕ))
variable (W') in
def dblAddXYZ (P Q : Fin 3 → R) : Fin 3 → R :=
  ![W'.dblAddX P Q, W'.dblAddY P Q, W'.dblAddZ P Q]
@[simp]
theorem dblAddXYZ_X (P Q : Fin 3 → R) : W'.dblAddXYZ P Q (0 : Fin 3) = W'.dblAddX P Q :=
  (rfl)
@[simp]
theorem dblAddXYZ_Y (P Q : Fin 3 → R) : W'.dblAddXYZ P Q (1 : Fin 3) = W'.dblAddY P Q :=
  (rfl)
@[simp]
theorem dblAddXYZ_Z (P Q : Fin 3 → R) : W'.dblAddXYZ P Q (2 : Fin 3) = W'.dblAddZ P Q :=
  (rfl)
theorem dblAddX_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddX (u • P) (v • Q) = (u * v) ^ (2 : ℕ) * W'.dblAddX P Q := by
  simp only [dblAddX, smul_fin3_ext]
  ring1
theorem dblAddY_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddY (u • P) (v • Q) = (u * v) ^ (2 : ℕ) * W'.dblAddY P Q := by
  simp only [dblAddY, smul_fin3_ext]
  ring1
theorem dblAddZ_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddZ (u • P) (v • Q) = (u * v) ^ (2 : ℕ) * W'.dblAddZ P Q := by
  simp only [dblAddZ, smul_fin3_ext]
  ring1
theorem dblAddXYZ_smul (P Q : Fin 3 → R) (u v : R) :
    W'.dblAddXYZ (u • P) (v • Q) = (u * v) ^ (2 : ℕ) • W'.dblAddXYZ P Q := by
  simp [dblAddXYZ, dblAddX_smul, dblAddY_smul, dblAddZ_smul]
theorem dblAddX_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddX P P = W'.dblX P := by
  linear_combination (norm := (rw [dblAddX, dblX]; ring1))
    (W'.a₁ ^ (3 : ℕ) * P (0 : Fin 3) + 4 * W'.a₁ * W'.a₂ * P (0 : Fin 3) + 9 * W'.a₃ * P (0 : Fin 3) + 2 * W'.a₁ ^ (2 : ℕ) * P (1 : Fin 3)
      + 8 * W'.a₂ * P (1 : Fin 3) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * P (2 : Fin 3) + 4 * W'.a₂ * W'.a₃ * P (2 : Fin 3))
      * (equation_iff _).mp hP
theorem dblAddY_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddY P P = W'.dblY P := by
  linear_combination (norm := (rw [dblAddY, dblY, negY_eq, negDblY, dblX, dblZ, negY]; ring1))
    (-W'.a₁ ^ (4 : ℕ) * P (0 : Fin 3) - 6 * W'.a₁ ^ (2 : ℕ) * W'.a₂ * P (0 : Fin 3) - 8 * W'.a₂ ^ (2 : ℕ) * P (0 : Fin 3) - 3 * W'.a₄ * P (0 : Fin 3)
      - W'.a₁ ^ (3 : ℕ) * P (1 : Fin 3) - 4 * W'.a₁ * W'.a₂ * P (1 : Fin 3) + 12 * W'.a₃ * P (1 : Fin 3) - W'.a₁ ^ (3 : ℕ) * W'.a₃ * P (2 : Fin 3)
      - W'.a₁ ^ (2 : ℕ) * W'.a₄ * P (2 : Fin 3) - 4 * W'.a₁ * W'.a₂ * W'.a₃ * P (2 : Fin 3) - 4 * W'.a₂ * W'.a₄ * P (2 : Fin 3)
      + 6 * W'.a₃ ^ (2 : ℕ) * P (2 : Fin 3) + 9 * W'.a₆ * P (2 : Fin 3)) * (equation_iff _).mp hP
theorem dblAddZ_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddZ P P = W'.dblZ P := by
  linear_combination (norm := (rw [dblAddZ, dblZ, negY]; ring1))
    (-3 * W'.a₁ * P (0 : Fin 3) - 6 * P (1 : Fin 3) - 3 * W'.a₃ * P (2 : Fin 3)) * (equation_iff _).mp hP
theorem dblAddXYZ_self {P : Fin 3 → R} (hP : W'.Equation P) : W'.dblAddXYZ P P = W'.dblXYZ P := by
  rw [dblAddXYZ, dblAddX_self hP, dblAddY_self hP, dblAddZ_self hP, dblXYZ]
private theorem addX_mul_dblAddZ_sub_addZ_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (3 * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) + W'.a₁ ^ (3 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 6 * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 3 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 6 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 6 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 3 * Q (1 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) - 9 * W'.a₃ * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 6 * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (3 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ) + W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + 6 * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ))
        + P (1 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₁ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 9 * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ) + W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + 4 * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ))
        + P (2 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) + W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          + W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 3 * W'.a₁ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) + 6 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (3 : ℕ)
          + 6 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) + 6 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₃ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 9 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₄ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₂ * W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ) + 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)))
      + MvPolynomial.eval Q W'.polynomial * (Q (1 : Fin 3) * (-3 * P (0 : Fin 3) ^ (4 : ℕ) - W'.a₁ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 4 * W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 6 * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 12 * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          - 4 * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ))
        + Q (2 : Fin 3) * (-W'.a₁ ^ (3 : ℕ) * P (0 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ (4 : ℕ) - 6 * W'.a₃ * P (0 : Fin 3) ^ (4 : ℕ)
          - 4 * W'.a₁ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3)
          - 4 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 7 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 6 * W'.a₁ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) - 3 * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3)
          - 6 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₁ * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 9 * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 3 * P (0 : Fin 3) * P (1 : Fin 3) ^ (3 : ℕ)
          - 9 * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ ^ (3 : ℕ) * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₃ ^ (3 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 15 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 4 * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₄ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₂ * W'.a₃ ^ (3 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ))) := by
  rw [eval_polynomial, eval_polynomial]
  simp only [addX, addZ, dblAddX, dblAddZ]
  ring1
theorem addX_mul_dblAddZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addX P Q * W'.dblAddZ P Q = W'.addZ P Q * W'.dblAddX P Q := by
  rw [← sub_eq_zero, addX_mul_dblAddZ_sub_addZ_mul_dblAddX, hP, hQ, zero_mul, zero_mul, add_zero]
private theorem addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.negY (W'.dblAddXYZ P Q) - W'.negAddY P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * W'.a₂ * Q (0 : Fin 3) ^ (4 : ℕ)
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (4 : ℕ) + W'.a₂ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (4 : ℕ) + 3 * W'.a₄ * Q (0 : Fin 3) ^ (4 : ℕ)
          + 3 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) - 6 * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          + W'.a₁ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 7 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          - 3 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 9 * W'.a₆ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 3 * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          - 3 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 18 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 6 * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3)
          + 6 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          - 6 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 21 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 6 * W'.a₃ * Q (1 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 9 * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₆ * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ ^ (3 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - 15 * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ) + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - 3 * W'.a₃ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₄ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ) + 9 * W'.a₆ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ))
          + P (1 : Fin 3) * (-W'.a₁ ^ (3 : ℕ) * Q (0 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (4 : ℕ) - 4 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          - W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) - 4 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          - 6 * W'.a₁ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          - 3 * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          - 3 * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (3 : ℕ) - 6 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3)
          - 6 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          - W'.a₁ ^ (3 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - 3 * W'.a₃ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 9 * W'.a₃ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 4 * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₄ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) + W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₂ * W'.a₃ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ) - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)) + P (2 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) ^ (4 : ℕ)
          + W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ (4 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          + 3 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) - W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 3 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 9 * W'.a₁ * W'.a₃ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 18 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (3 : ℕ) - 3 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3)
          + 9 * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) - 3 * W'.a₃ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 9 * W'.a₃ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₄ ^ (3 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 27 * W'.a₆ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ * W'.a₃ ^ (3 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ) - 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          + 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) + 12 * W'.a₂ * W'.a₆ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          - 3 * W'.a₄ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)))
      + MvPolynomial.eval Q W'.polynomial * (Q (0 : Fin 3) * (-W'.a₁ ^ (2 : ℕ) * W'.a₂ * P (0 : Fin 3) ^ (4 : ℕ)
          + 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ (4 : ℕ) - W'.a₂ ^ (2 : ℕ) * P (0 : Fin 3) ^ (4 : ℕ) - 3 * W'.a₄ * P (0 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ ^ (3 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - 2 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3)
          - W'.a₁ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 7 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          + 3 * W'.a₁ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₂ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) - 3 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 6 * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ * P (0 : Fin 3) * P (1 : Fin 3) ^ (3 : ℕ)
          + 9 * W'.a₁ * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₁ * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 12 * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ ^ (3 : ℕ) * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₄ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ)
          - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₄ ^ (3 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)) + Q (1 : Fin 3) * (6 * W'.a₃ * P (0 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) + W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          + 7 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) + 3 * W'.a₁ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          + 9 * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) + 3 * P (0 : Fin 3) * P (1 : Fin 3) ^ (3 : ℕ)
          + 9 * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₃ ^ (3 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 15 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₃ * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 4 * W'.a₂ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₄ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₂ * W'.a₃ ^ (3 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ) + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)) + Q (2 : Fin 3) * (-W'.a₁ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) ^ (4 : ℕ)
          - W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ (4 : ℕ) + 3 * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (4 : ℕ) - 9 * W'.a₆ * P (0 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ ^ (2 : ℕ) * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - 3 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3)
          + W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) + 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 12 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 3 * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ)
          - 9 * W'.a₁ * W'.a₃ * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 27 * W'.a₄ * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ * P (0 : Fin 3) * P (1 : Fin 3) ^ (3 : ℕ) + 9 * W'.a₃ * W'.a₆ * P (0 : Fin 3) * P (1 : Fin 3) * P (2 : Fin 3) ^ (2 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 6 * W'.a₃ ^ (2 : ℕ) * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₄ ^ (3 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 36 * W'.a₆ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ * W'.a₃ ^ (3 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          - 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) - 12 * W'.a₂ * W'.a₆ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          + 3 * W'.a₄ ^ (2 : ℕ) * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ))) := by
  rw [dblAddXYZ, negY_eq, eval_polynomial, eval_polynomial]
  simp only [addX, negAddY, dblAddX, dblAddY, dblAddZ]
  ring1
theorem addX_mul_dblAddY {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addX P Q * W'.dblAddY P Q = W'.addY P Q * W'.dblAddX P Q := by
  have h := addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX (W' := W') P Q
  rw [hP, hQ, zero_mul, zero_mul, add_zero, dblAddXYZ, negY_eq] at h
  rw [addY, negY_eq]
  linear_combination -h - W'.a₃ * addX_mul_dblAddZ hP hQ
private theorem negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ (P Q : Fin 3 → R) :
    W'.negAddY P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.negY (W'.dblAddXYZ P Q) =
      MvPolynomial.eval P W'.polynomial * (P (0 : Fin 3) * (3 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (4 : ℕ) + 6 * W'.a₂ * Q (0 : Fin 3) ^ (4 : ℕ)
          + 6 * W'.a₁ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) + W'.a₁ ^ (2 : ℕ) * W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 9 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 4 * W'.a₂ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 12 * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 9 * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 9 * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 9 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 9 * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 27 * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) - 6 * W'.a₁ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 6 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 24 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₁ * Q (1 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₄ * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₁ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ) + W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₂ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)
          + 3 * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)) + P (2 : Fin 3) * (W'.a₁ ^ (2 : ℕ) * W'.a₂ * Q (0 : Fin 3) ^ (4 : ℕ) + W'.a₂ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ ^ (3 : ℕ) * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3) + 2 * W'.a₁ * W'.a₂ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (1 : Fin 3)
          + W'.a₁ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3)
          + 4 * W'.a₂ * W'.a₄ * Q (0 : Fin 3) ^ (3 : ℕ) * Q (2 : Fin 3) - 3 * W'.a₁ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₂ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3)
          + 3 * W'.a₂ * W'.a₃ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) + 9 * W'.a₂ * W'.a₆ * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₁ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₁ * W'.a₃ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3) + 3 * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) ^ (2 : ℕ) * Q (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₁ * W'.a₆ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ)
          + 3 * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (2 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ * W'.a₄ ^ (2 : ℕ) * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + 9 * W'.a₄ * W'.a₆ * Q (0 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ ^ (3 : ℕ) * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₄ ^ (2 : ℕ) * Q (1 : Fin 3) * Q (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ) + W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * Q (2 : Fin 3) ^ (4 : ℕ)
          + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q (2 : Fin 3) ^ (4 : ℕ) - W'.a₄ ^ (3 : ℕ) * Q (2 : Fin 3) ^ (4 : ℕ)))
      + MvPolynomial.eval Q W'.polynomial * (Q (0 : Fin 3) * (-3 * W'.a₁ ^ (2 : ℕ) * P (0 : Fin 3) ^ (4 : ℕ) - 6 * W'.a₂ * P (0 : Fin 3) ^ (4 : ℕ)
          - 9 * W'.a₁ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 9 * W'.a₁ * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 4 * W'.a₂ ^ (2 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 9 * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 9 * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 6 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 9 * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 27 * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₁ ^ (2 : ℕ) * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 6 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 24 * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 3 * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          - 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₂ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ))
          + Q (1 : Fin 3) * (3 * W'.a₁ * P (0 : Fin 3) ^ (4 : ℕ) + W'.a₁ ^ (3 : ℕ) * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          + 4 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) + 3 * W'.a₁ ^ (2 : ℕ) * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          + 6 * W'.a₁ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) + 3 * W'.a₁ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + 12 * W'.a₁ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₁ ^ (3 : ℕ) * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₃ * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₁ * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) - W'.a₁ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ))
          + Q (2 : Fin 3) * (-W'.a₁ ^ (2 : ℕ) * W'.a₂ * P (0 : Fin 3) ^ (4 : ℕ) - W'.a₂ ^ (2 : ℕ) * P (0 : Fin 3) ^ (4 : ℕ) - 3 * W'.a₄ * P (0 : Fin 3) ^ (4 : ℕ)
          - 3 * W'.a₁ * W'.a₂ * P (0 : Fin 3) ^ (3 : ℕ) * P (1 : Fin 3) - W'.a₁ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3) - 7 * W'.a₂ * W'.a₄ * P (0 : Fin 3) ^ (3 : ℕ) * P (2 : Fin 3)
          - 3 * W'.a₂ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) ^ (2 : ℕ) - 3 * W'.a₂ * W'.a₃ * P (0 : Fin 3) ^ (2 : ℕ) * P (1 : Fin 3) * P (2 : Fin 3)
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 3 * W'.a₂ * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - 9 * W'.a₂ * W'.a₆ * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ)
          - 6 * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) ^ (2 : ℕ) * P (2 : Fin 3) ^ (2 : ℕ) - W'.a₁ ^ (2 : ℕ) * W'.a₂ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - W'.a₂ ^ (2 : ℕ) * W'.a₃ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 4 * W'.a₂ ^ (2 : ℕ) * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) + W'.a₂ * W'.a₄ ^ (2 : ℕ) * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - 3 * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ) - 12 * W'.a₄ * W'.a₆ * P (0 : Fin 3) * P (2 : Fin 3) ^ (3 : ℕ)
          - W'.a₁ ^ (2 : ℕ) * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ) + W'.a₁ * W'.a₃ * W'.a₄ ^ (2 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ)
          - W'.a₂ * W'.a₃ ^ (2 : ℕ) * W'.a₄ * P (2 : Fin 3) ^ (4 : ℕ) - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P (2 : Fin 3) ^ (4 : ℕ)
          + W'.a₄ ^ (3 : ℕ) * P (2 : Fin 3) ^ (4 : ℕ))) := by
  rw [dblAddXYZ, negY_eq, eval_polynomial, eval_polynomial]
  simp only [negAddY, addZ, dblAddX, dblAddY, dblAddZ]
  ring1
theorem addY_mul_dblAddZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addY P Q * W'.dblAddZ P Q = W'.addZ P Q * W'.dblAddY P Q := by
  have h := negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ (W' := W') P Q
  rw [hP, hQ, zero_mul, zero_mul, add_zero, dblAddXYZ, negY_eq] at h
  rw [addY, negY_eq]
  linear_combination -h - W'.a₁ * addX_mul_dblAddZ hP hQ
open Matrix in
theorem addXYZ_cross_dblAddXYZ {P Q : Fin 3 → R} (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.addXYZ P Q ⨯₃ W'.dblAddXYZ P Q = 0 := by
  rw [cross_apply, addXYZ, dblAddXYZ]
  simp [addY_mul_dblAddZ hP hQ, addX_mul_dblAddZ hP hQ, addX_mul_dblAddY hP hQ]
private theorem dblAddXYZ_units_smul_self {P : Fin 3 → R} (hP : W'.Equation P) (u : Rˣ) :
    W'.dblAddXYZ (u • P) P = (u : R) ^ (2 : ℕ) • W'.dblXYZ P := by
  simpa [Units.smul_def, dblAddXYZ_self hP] using W'.dblAddXYZ_smul P P u 1
theorem add_of_addXYZ_ne_zero {P Q : Fin 3 → R} (h : W'.addXYZ P Q ≠ 0) :
    W'.add P Q = W'.addXYZ P Q := by
  refine add_of_not_equiv fun ⟨u, hu⟩ ↦ h ?_
  simpa [← hu, Units.smul_def, addXYZ_self, funext_iff, Fin.forall_fin_succ] using
    W'.addXYZ_smul Q Q u 1
section Field
variable {F : Type*} [Field F] {W : Projective F}
theorem dblAddXYZ_equiv_add {P Q : Fin 3 → F} (hP : W.Nonsingular P) (hQ : W.Nonsingular Q)
    (hd : W.dblAddXYZ P Q ≠ 0) : W.dblAddXYZ P Q ≈ W.add P Q := by
  by_cases hPQ : P ≈ Q
  ·
    obtain ⟨u, rfl⟩ : ∃ u : Fˣ, u • Q = P := hPQ
    rw [dblAddXYZ_units_smul_self hQ.left, Units.smul_def, add_of_equiv (smul_equiv Q u.isUnit),
      dblXYZ_smul, smul_equiv_smul _ _ (u.isUnit.pow 2) (u.isUnit.pow 4)]
  rw [add_of_not_equiv hPQ]
  exact Setoid.symm <| (Projectivization.mk_eq_mk_iff F _ _
      (ne_zero_of_nonsingular <| add_of_not_equiv hPQ ▸ nonsingular_add hP hQ) hd).mp <|
    (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero _ _).mpr <|
      addXYZ_cross_dblAddXYZ hP.left hQ.left
theorem equation_dblAddXYZ_of_nonsingular {P Q : Fin 3 → F} (hP : W.Nonsingular P)
    (hQ : W.Nonsingular Q) : W.Equation (W.dblAddXYZ P Q) := by
  by_cases hd : W.dblAddXYZ P Q = 0
  · simp [hd, equation_iff]
  exact (equation_of_equiv (dblAddXYZ_equiv_add hP hQ hd)).mpr (nonsingular_add hP hQ).left
theorem addXYZ_ne_zero_or_dblAddXYZ_ne_zero {P Q : Fin 3 → F} (hP : W.Nonsingular P)
    (hQ : W.Nonsingular Q) : W.addXYZ P Q ≠ 0 ∨ W.dblAddXYZ P Q ≠ 0 := by
  by_cases hPQ : P ≈ Q
  ·
    obtain ⟨u, rfl⟩ := hPQ
    rw [dblAddXYZ_units_smul_self hQ.left]
    exact .inr <| smul_ne_zero (pow_ne_zero 2 u.ne_zero) <|
      ne_zero_of_nonsingular <| add_self Q ▸ nonsingular_add hQ hQ
  exact .inl <| ne_zero_of_nonsingular <| add_of_not_equiv hPQ ▸ nonsingular_add hP hQ
end Field
section Map
variable {S : Type*} [CommRing S] (f : R →+* S) (P Q : Fin 3 → R)
@[simp]
theorem map_dblAddX : (W'.map f).dblAddX (f ∘ P) (f ∘ Q) = f (W'.dblAddX P Q) := by
  simp only [dblAddX, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddY : (W'.map f).dblAddY (f ∘ P) (f ∘ Q) = f (W'.dblAddY P Q) := by
  simp only [dblAddY, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddZ : (W'.map f).dblAddZ (f ∘ P) (f ∘ Q) = f (W'.dblAddZ P Q) := by
  simp only [dblAddZ, map_ofNat, map_add, map_mul, map_pow, WeierstrassCurve.map,
    Function.comp_apply]
@[simp]
theorem map_dblAddXYZ : (W'.map f).dblAddXYZ (f ∘ P) (f ∘ Q) = f ∘ W'.dblAddXYZ P Q := by
  simp only [dblAddXYZ, map_dblAddX, map_dblAddY, map_dblAddZ, comp_fin3]
end Map
theorem span_range_addXYZ_union_range_dblAddXYZ_eq_top [W'.IsElliptic] {P Q : Fin 3 → R}
    (hP : W'.Equation P) (hQ : W'.Equation Q) (hP₁ : Module.IsUnimodular R P)
    (hQ₁ : Module.IsUnimodular R Q) :
    Ideal.span (Set.range (W'.addXYZ P Q) ∪ Set.range (W'.dblAddXYZ P Q)) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hφ {T : Fin 3 → R} : algebraMap R m.ResidueField ∘ T = 0 ↔ Ideal.span (Set.range T) ≤ m := by
    simp [funext_iff, Ideal.span_le, Set.range_subset_iff]
  have hns {T : Fin 3 → R} (hT : W'.Equation T) (hT₁ : Module.IsUnimodular R T) := by
    refine (equation_iff_nonsingular_of_ne_zero (W := W'.map (algebraMap R m.ResidueField))
      fun h0 ↦ hm.ne_top ?_).mp (hT.map _)
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hT₁
    rw [Ideal.eq_top_iff_one, ← hf, LinearMap.pi_apply_eq_sum_univ]
    exact Ideal.sum_mem _ fun i _ ↦ by
      rw [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (hφ.mp h0 (Ideal.subset_span ⟨i, rfl⟩))
  rw [Ideal.span_union, sup_le_iff, ← hφ, ← hφ, ← map_addXYZ, ← map_dblAddXYZ] at hle
  exact not_and_or.mpr (addXYZ_ne_zero_or_dblAddXYZ_ne_zero (hns hP hP₁) (hns hQ hQ₁)) hle
end WeierstrassCurve.Projective
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
section
section
open MvPolynomial
open scoped Polynomial
namespace WeierstrassCurve.Projective
variable {R : Type*} [CommRing R] (W' : Projective R)
private noncomputable def cubic : (MvPolynomial (Fin 2) R)[X] :=
  Cubic.toPoly ⟨1, X 1 * C W'.a₂, X 1 * (C W'.a₄ * X 1 - C W'.a₁ * X 0),
    X 1 * (C W'.a₆ * X 1 ^ 2 - C W'.a₃ * X 0 * X 1 - X 0 ^ 2)⟩
private theorem finSuccEquiv_polynomial : finSuccEquiv R 2 W'.polynomial = -W'.cubic := by
  have hX1 : finSuccEquiv R 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hX2 : finSuccEquiv R 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have hC (a : R) : finSuccEquiv R 2 (C a) = Polynomial.C (C a) := (finSuccEquiv R 2).commutes a
  simp only [polynomial, cubic, Cubic.toPoly, map_add, map_sub, map_mul, map_pow, map_one,
    one_mul, finSuccEquiv_X_zero, hX1, hX2, hC]
  ring
private theorem monic_cubic : W'.cubic.Monic := Cubic.monic_of_a_eq_one'
theorem coord_two_mem_nonZeroDivisors : W'.coord 2 ∈ nonZeroDivisors W'.CoordinateRing := by
  have key (q : MvPolynomial (Fin 3) R) : Ideal.Quotient.mk (Ideal.span {W'.polynomial}) q = 0 ↔
      finSuccEquiv R 2 q %ₘ W'.cubic = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_dvd, ← map_dvd_iff (finSuccEquiv R 2), finSuccEquiv_polynomial,
      Polynomial.modByMonic_eq_zero_iff_dvd W'.monic_cubic]
    exact neg_dvd (a := W'.cubic)
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, key, map_mul, ← Fin.succ_one_eq_two, finSuccEquiv_X_succ,
    ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic] at hx
  rw [key]
  exact isRegular_X.left.isSMulRegular.polynomial.right_eq_zero_of_smul hx
private theorem map_cubic {S : Type*} [CommRing S] (f : R →+* S) :
    (W'.map f).cubic = W'.cubic.map (MvPolynomial.map f) := by
  simp [cubic, ← Cubic.map_toPoly, Cubic.map]
private theorem irreducible_cubic [IsDomain R] : Irreducible W'.cubic := by
  have hP : (Ideal.span {(X 1 : MvPolynomial (Fin 2) R)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime prime_X
  have hdeg : W'.cubic.natDegree = 3 := Cubic.natDegree_of_a_ne_zero' one_ne_zero
  refine (W'.monic_cubic.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {n} hn ↦ ?_) ?_).irreducible
    hP W'.monic_cubic.isPrimitive (by lia)
  · rw [hdeg] at hn
    interval_cases n <;> simp [cubic, Ideal.mem_span_singleton]
  ·
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two, cubic, Cubic.coeff_eq_d,
      isRegular_X.left.dvd_cancel_left,
      dvd_sub_right (Dvd.intro (C W'.a₆ * X 1 - C W'.a₃ * X 0) (by ring))]
    simp [X_pow_eq_monomial]
private theorem prime_cubic [IsDomain R] : Prime W'.cubic := by
  have hK := (irreducible_cubic (W'.map (algebraMap R (FractionRing R)))).prime
  rw [map_cubic] at hK
  refine ⟨W'.monic_cubic.ne_zero, fun hu ↦ hK.not_isUnit (hu.map (Polynomial.mapRingHom _)),
    fun a b h ↦ ?_⟩
  simp only [← Polynomial.map_dvd_map _ (MvPolynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))) W'.monic_cubic, Polynomial.map_mul] at h ⊢
  exact hK.dvd_or_dvd h
theorem prime_polynomial [IsDomain R] : Prime W'.polynomial := by
  rw [← MulEquiv.prime_iff (finSuccEquiv R 2), finSuccEquiv_polynomial]
  exact W'.prime_cubic.neg
instance [IsDomain R] : IsDomain W'.CoordinateRing :=
  have := Ideal.isPrime_span_singleton_of_prime W'.prime_polynomial
  inferInstance
end WeierstrassCurve.Projective
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
section
section
noncomputable section
namespace WeierstrassCurve.Projective
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
private theorem equation_addXYZ_of_nonsingular {F : Type*} [Field F] {W : Projective F}
    {P Q : Fin 3 → F} (hP : W.Nonsingular P) (hQ : W.Nonsingular Q) :
    W.Equation (W.addXYZ P Q) := by
  by_cases h : W.addXYZ P Q = 0
  · simp [h, equation_iff]
  exact (add_of_addXYZ_ne_zero h ▸ nonsingular_add hP hQ).left
private abbrev curve₀ : Projective (MvPolynomial Coeff ℤ) := Universal.curve.toProjective
private abbrev Ring₁ : Type := curve₀.CoordinateRing
private abbrev curve₁ : Projective Ring₁ := curve₀.map (algebraMap _ Ring₁)
private abbrev Ring₂ : Type := curve₁.CoordinateRing
private abbrev curve₂ : Projective Ring₂ := curve₁.map (algebraMap _ Ring₂)
private abbrev point₁ : Fin 3 → Ring₂ := algebraMap Ring₁ Ring₂ ∘ curve₀.coord
private abbrev point₂ : Fin 3 → Ring₂ := curve₁.coord
private theorem nonsingular_fractionRing_of_ne_zero {P : Fin 3 → Ring₂} (hP : curve₂.Equation P)
    (hP₀ : P ≠ 0) : (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
      (algebraMap Ring₂ (FractionRing Ring₂) ∘ P) := by
  refine (equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero ?_
    ((Function.comp_ne_zero_iff _ (IsFractionRing.injective _ _) (map_zero _)).mpr hP₀)).mp
    (hP.map _)
  simpa [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] using Universal.curve_Δ_ne_zero
private theorem nonsingular_point₁_point₂ :
    (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
        (algebraMap Ring₂ (FractionRing Ring₂) ∘ point₁) ∧
      (curve₂.map (algebraMap Ring₂ (FractionRing Ring₂))).Nonsingular
        (algebraMap Ring₂ (FractionRing Ring₂) ∘ point₂) :=
  ⟨nonsingular_fractionRing_of_ne_zero ((equation_coord curve₀).map _)
      ((Function.comp_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _) (map_zero _)).mpr
        (coord_ne_zero _)),
    nonsingular_fractionRing_of_ne_zero (equation_coord curve₁) (coord_ne_zero _)⟩
private theorem exists_specialization {W' : Projective R} {P Q : Fin 3 → R} (hP : W'.Equation P)
    (hQ : W'.Equation Q) :
    ∃ f : Ring₂ →+* R, curve₂.map f = W' ∧ f ∘ point₁ = P ∧ f ∘ point₂ = Q := by
  obtain ⟨g, rfl⟩ : ∃ g, curve₀.map g = W' := ⟨_, map_specialize W'⟩
  refine ⟨curve₁.evalHom (curve₀.evalHom g hP) (by rwa [map_evalHom]),
    by rw [map_evalHom, map_evalHom], ?_, evalHom_comp_coord ..⟩
  rw [← Function.comp_assoc, ← RingHom.coe_comp, evalHom_comp_algebraMap, evalHom_comp_coord]
variable {W' : Projective R} {P Q : Fin 3 → R}
theorem Equation.addXYZ (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.Equation (W'.addXYZ P Q) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_specialization hP hQ
  have h := equation_addXYZ_of_nonsingular nonsingular_point₁_point₂.1 nonsingular_point₁_point₂.2
  rw [map_addXYZ, map_equation _ (IsFractionRing.injective _ _)] at h
  simpa using h.map f
theorem Equation.dblAddXYZ (hP : W'.Equation P) (hQ : W'.Equation Q) :
    W'.Equation (W'.dblAddXYZ P Q) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_specialization hP hQ
  have h :=
    equation_dblAddXYZ_of_nonsingular nonsingular_point₁_point₂.1 nonsingular_point₁_point₂.2
  rw [map_dblAddXYZ, map_equation _ (IsFractionRing.injective _ _)] at h
  simpa using h.map f
end WeierstrassCurve.Projective
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
section
section
universe u v
open IsLocalRing
namespace WeierstrassCurve.Projective
variable {R : Type u} [CommRing R] [IsLocalRing R] {W' : Projective R}
theorem exists_isUnimodular_map_equiv_add {P Q : Fin 3 → R} (hP : W'.Equation P)
    (hQ : W'.Equation Q) (hP₀ : (W'.map (residue R)).Nonsingular (residue R ∘ P))
    (hQ₀ : (W'.map (residue R)).Nonsingular (residue R ∘ Q)) :
    ∃ S : Fin 3 → R, W'.Equation S ∧ Module.IsUnimodular R S ∧
      ∀ {K : Type v} [Field K] (f : R →+* K), f ∘ S ≈ (W'.map f).add (f ∘ P) (f ∘ Q) := by
  obtain ⟨a, ha, hu⟩ : ∃ a ∈ Set.range (W'.addXYZ P Q) ∪ Set.range (W'.dblAddXYZ P Q),
      IsUnit a := by
    by_contra! h
    have h₀ {T : Fin 3 → R} (hT : ∀ i, ¬IsUnit (T i)) : residue R ∘ T = 0 :=
      funext fun i ↦ not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp (hT i))
    rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero hP₀ hQ₀ with h' | h'
    · exact h' (by rw [map_addXYZ]; exact h₀ fun i ↦ h _ (.inl ⟨i, rfl⟩))
    · exact h' (by rw [map_dblAddXYZ]; exact h₀ fun i ↦ h _ (.inr ⟨i, rfl⟩))
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨_, Equation.addXYZ hP hQ, hu.isUnimodular_pi, fun f ↦ ?_⟩
    have hne : (W'.map f).addXYZ (f ∘ P) (f ∘ Q) ≠ 0 :=
      Function.ne_iff.mpr ⟨i, by rw [map_addXYZ]; exact (hu.map f).ne_zero⟩
    rw [add_of_addXYZ_ne_zero hne, map_addXYZ]
  · refine ⟨_, Equation.dblAddXYZ hP hQ, hu.isUnimodular_pi, fun f ↦ ?_⟩
    rw [← map_dblAddXYZ]
    refine dblAddXYZ_equiv_add (nonsingular_map_of_nonsingular_map_residue hP hP₀ f)
      (nonsingular_map_of_nonsingular_map_residue hQ hQ₀ f) (Function.ne_iff.mpr ⟨i, ?_⟩)
    rw [map_dblAddXYZ]
    exact (hu.map f).ne_zero
end WeierstrassCurve.Projective
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
section
private theorem transportAddAt998 {M N H : Type*} [Add M] [Add N] [FunLike H M N] [AddHomClass H M N]
    (f : H) (a b : M) : f (a+b) = f a + f b := map_add f a b
private theorem transportZeroAt998 {M N H : Type*} [Zero M] [Zero N] [FunLike H M N] [ZeroHomClass H M N]
    (f : H) : f 0 = 0 := map_zero f
section
open IsLocalRing Polynomial
namespace WeierstrassCurve.Affine
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]
namespace Point
theorem reduction_add_of_nonsingularLift {P Q : W.Point}
    (hP : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (reduction v P))
    (hQ : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (reduction v Q)) :
    reduction v (P + Q) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.addMap
        (reduction v P) (reduction v Q) := by
  obtain ⟨X, hX, hX₁, hPX⟩ := exists_isUnimodular_toProjective_point_eq v P
  obtain ⟨Y, hY, hY₁, hQY⟩ := exists_isUnimodular_toProjective_point_eq v Q
  rw [reduction_eq_mk v hX₁ hPX, Projective.nonsingularLift_iff] at hP
  rw [reduction_eq_mk v hY₁ hQY, Projective.nonsingularLift_iff] at hQ
  obtain ⟨S, -, hS₁, hS⟩ := Projective.exists_isUnimodular_map_equiv_add hX hY hP hQ
  have hW : (integralModel v.valuationSubring W).toProjective.map
      (algebraMap v.valuationSubring F) = W.toProjective :=
    baseChange_integralModel_eq v.valuationSubring W
  have hPQ : (P + Q).toProjective.point = ⟦algebraMap v.valuationSubring F ∘ S⟧ := by
    have hadd : (P + Q).toProjective = P.toProjective + Q.toProjective := by
      simpa only [Projective.Point.toAffineAddEquiv_symm_apply] using
        transportAddAt998 (Projective.Point.toAffineAddEquiv W.toProjective).symm P Q
    have hSF := hS (algebraMap v.valuationSubring F)
    rw [hW] at hSF
    rw [hadd, Projective.Point.add_point, hPX, hQY, Projective.addMap_eq]
    exact (Quotient.sound hSF).symm
  rw [reduction_eq_mk v hS₁ hPQ, reduction_eq_mk v hX₁ hPX, reduction_eq_mk v hY₁ hQY,
    Projective.addMap_eq]
  exact Quotient.sound (hS (residue v.valuationSubring))
end Point
variable (W) in
noncomputable def nonsingularReduction : AddSubgroup W.Point :=
  { carrier := {P | ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (Point.reduction v P)}, add_mem' {P Q} hP hQ := by
      rw [Set.mem_ofPred_eq, Point.reduction_add_of_nonsingularLift v hP hQ]
      exact Projective.nonsingularLift_addMap hP hQ
    zero_mem' := by
      rw [Set.mem_ofPred_eq, Point.reduction_zero, Projective.nonsingularLift_iff]
      exact Projective.nonsingular_zero
    neg_mem' {P} hP := by
      rw [Set.mem_ofPred_eq, Point.reduction_neg]
      exact Projective.nonsingularLift_negMap hP
  }
@[simp]
theorem mem_nonsingularReduction_iff {P : W.Point} :
    P ∈ W.nonsingularReduction v ↔ ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (Point.reduction v P) :=
  Iff.rfl
@[simp]
theorem some_mem_nonsingularReduction_iff {x y : F} (h : W.Nonsingular x y) (hx : v x ≤ 1) :
    Point.some x y h ∈ W.nonsingularReduction v ↔
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Nonsingular
        (residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩) := by
  rw [mem_nonsingularReduction_iff, Point.reduction_some_of_valuation_le_one v h hx,
    Projective.nonsingularLift_some]
theorem mem_nonsingularReduction_of_one_lt {P : W.Point} (hP : 1 < v P.xCoord) :
    P ∈ W.nonsingularReduction v := by
  rw [mem_nonsingularReduction_iff, (Point.reduction_eq_zero_iff v P).mpr (.inr hP),
    Projective.nonsingularLift_iff]
  exact Projective.nonsingular_zero
theorem nonsingularReduction_congr {Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀']
    {v' : Valuation F Γ₀'} [IsIntegral v'.valuationSubring W] (h : v.IsEquiv v') :
    W.nonsingularReduction v = W.nonsingularReduction v' := by
  have hA := (Valuation.isEquiv_iff_valuationSubring v v').1 h
  ext P
  rcases P with _ | ⟨x, y, hP⟩
  · simp only [← Point.zero_def, zero_mem]
  by_cases hx : v x ≤ 1
  · rw [some_mem_nonsingularReduction_iff v hP hx,
      some_mem_nonsingularReduction_iff v' hP (h.le_one_iff_le_one.1 hx)]
    have key (A B : ValuationSubring F) (hAB : A = B) [IsIntegral A W] [IsIntegral B W]
        (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
        ((integralModel A W).map (residue A)).toAffine.Nonsingular (residue A ⟨x, hxA⟩)
            (residue A ⟨y, hyA⟩) ↔
          ((integralModel B W).map (residue B)).toAffine.Nonsingular (residue B ⟨x, hxB⟩)
            (residue B ⟨y, hyB⟩) := by
      subst hAB
      rfl
    exact key _ _ hA _ _ _ _
  · rw [not_le] at hx
    exact iff_of_true (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
      (mem_nonsingularReduction_of_one_lt v'
        (by rw [Point.xCoord_some]; exact not_le.1 fun h' ↦ hx.not_ge (h.le_one_iff_le_one.2 h')))
section VariableChange
variable (C : VariableChange v.valuationSubring)
theorem equivVariableChange_mem_nonsingularReduction_iff {P : (C.baseChange F • W).toAffine.Point} :
    Point.equivVariableChange W (C.baseChange F) P ∈ W.nonsingularReduction v ↔
      P ∈ (C.baseChange F • W).toAffine.nonsingularReduction v := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Point.zero_def, Point.equivVariableChange_zero, zero_mem]
  rw [Point.equivVariableChange_some]
  have hu : ((C.baseChange F).u : F) = (C.u : v.valuationSubring) := by
    simp [VariableChange.baseChange]
  have hr : (C.baseChange F).r = C.r := by simp [VariableChange.baseChange]
  have hs : (C.baseChange F).s = C.s := by simp [VariableChange.baseChange]
  have ht : (C.baseChange F).t = C.t := by simp [VariableChange.baseChange]
  have hv : v ((C.u : v.valuationSubring) : F) = 1 :=
    (Valuation.valuationSubring.integers v).one_of_isUnit C.u.isUnit
  by_cases hx : v x ≤ 1
  ·
    have hx' : v (((C.baseChange F).u : F) ^ 2 * x + (C.baseChange F).r) ≤ 1 := by
      rw [hu, hr]
      exact v.map_add_le (by rw [map_mul, map_pow, hv, one_pow, one_mul]; exact hx) C.r.2
    rw [some_mem_nonsingularReduction_iff v _ hx', some_mem_nonsingularReduction_iff v _ hx,
      integralModel_baseChange_smul, ← map_variableChange]
    convert variableChange_nonsingular ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)) (C.map (residue v.valuationSubring))
      (residue _ ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩) (residue _ ⟨y,
        (v.mem_valuationSubring_iff y).2 (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩)
      using 2
    · simp only [VariableChange.map_u, Units.coe_map, VariableChange.map_r,
        ← map_pow]
      exact congrArg _ (Subtype.ext (by simp [hu, hr]))
    · simp only [VariableChange.map_u, Units.coe_map, VariableChange.map_s,
        VariableChange.map_t, ← map_pow]
      exact congrArg _ (Subtype.ext (by simp [hu, hs, ht]))
  ·
    rw [not_le] at hx
    have hx' : 1 < v (((C.baseChange F).u : F) ^ 2 * x + (C.baseChange F).r) := by
      have hux : v (((C.baseChange F).u : F) ^ 2 * x) = v x := by
        rw [map_mul, map_pow, hu, hv, one_pow, one_mul]
      rwa [Valuation.map_add_eq_of_lt_left _ (by rw [hux, hr]; exact C.r.2.trans_lt hx), hux]
    exact iff_of_true (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
      (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
theorem nonsingularReduction_baseChange_smul :
    (C.baseChange F • W).toAffine.nonsingularReduction v = (W.nonsingularReduction v).comap
      (Point.addEquivVariableChange W (C.baseChange F)).toAddMonoidHom :=
  AddSubgroup.ext fun _ ↦ by
    simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
      Point.coe_addEquivVariableChange, equivVariableChange_mem_nonsingularReduction_iff]
theorem index_nonsingularReduction_baseChange_smul :
    ((C.baseChange F • W).toAffine.nonsingularReduction v).index =
      (W.nonsingularReduction v).index := by
  rw [nonsingularReduction_baseChange_smul,
    AddSubgroup.index_comap_of_surjective _ (AddEquiv.surjective _)]
end VariableChange
variable [DecidableEq (ResidueField v.valuationSubring)]
variable (W) in
noncomputable def nonsingularReductionHom :
    W.nonsingularReduction v →+
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point where
  toFun P := (⟨P.2⟩ : Projective.Point _).toAffineLift
  map_zero' := by
    have h0 : (⟨(mem_nonsingularReduction_iff v).mp (W.nonsingularReduction v).zero_mem⟩ : Projective.Point _) = 0 :=
      Projective.Point.ext ((Point.reduction_zero (W := W) v).trans
        Projective.Point.zero_point.symm)
    exact h0 ▸ Projective.Point.toAffineLift_zero
  map_add' P Q := by
    have hadd : (⟨(P + Q).2⟩ : Projective.Point _) = ⟨P.2⟩ + ⟨Q.2⟩ :=
      Projective.Point.ext ((Point.reduction_add_of_nonsingularLift v P.2 Q.2).trans
        (Projective.Point.add_point ⟨P.2⟩ ⟨Q.2⟩).symm)
    exact hadd ▸ Projective.Point.toAffineLift_add _ _
@[simp]
theorem nonsingularReductionHom_toProjective_point (P : W.nonsingularReduction v) :
    (W.nonsingularReductionHom v P).toProjective.point = Point.reduction v (P : W.Point) :=
  congrArg Projective.Point.point ((Projective.Point.toAffineAddEquiv _).symm_apply_apply ⟨P.2⟩)
theorem nonsingularReductionHom_some_of_valuation_le_one {x y : F} (h : W.Nonsingular x y)
    (hx : v x ≤ 1)
    (h' : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Nonsingular
        (residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩)) :
    W.nonsingularReductionHom v
        ⟨Point.some x y h, (some_mem_nonsingularReduction_iff v h hx).mpr h'⟩ =
      Point.some _ _ h' := by
  apply (Projective.Point.toAffineAddEquiv _).symm.injective
  rw [Projective.Point.toAffineAddEquiv_symm_apply, Projective.Point.toAffineAddEquiv_symm_apply,
    Projective.Point.fromAffine_some]
  exact Projective.Point.ext ((nonsingularReductionHom_toProjective_point v _).trans
    (Point.reduction_some_of_valuation_le_one v h hx))
@[simp]
theorem nonsingularReductionHom_eq_zero_iff (P : W.nonsingularReduction v) :
    W.nonsingularReductionHom v P = 0 ↔ (P : W.Point) = 0 ∨ 1 < v (P : W.Point).xCoord := by
  rw [← Point.reduction_eq_zero_iff, ← nonsingularReductionHom_toProjective_point,
    ← (Projective.Point.toAffineAddEquiv _).symm.injective.eq_iff, transportZeroAt998,
    Projective.Point.toAffineAddEquiv_symm_apply, Projective.Point.ext_iff,
    Projective.Point.zero_point]
theorem mem_ker_nonsingularReductionHom_iff (P : W.nonsingularReduction v) :
    P ∈ (W.nonsingularReductionHom v).ker ↔ (P : W.Point) = 0 ∨ 1 < v (P : W.Point).xCoord := by
  rw [AddMonoidHom.mem_ker, nonsingularReductionHom_eq_zero_iff]
theorem nonsingularReductionHom_surjective [HenselianLocalRing v.valuationSubring] :
    Function.Surjective (W.nonsingularReductionHom v) := by
  rintro (_ | ⟨a, b, hab⟩)
  · exact ⟨0, transportZeroAt998 _⟩
  obtain ⟨x₀, rfl⟩ := residue_surjective a
  obtain ⟨y₀, rfl⟩ := residue_surjective b
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_nonsingular_residue_eq hab
  have hF : W.Nonsingular (x : F) (y : F) := by
    have := ((integralModel v.valuationSubring W).toAffine.map_nonsingular
      (IsFractionRing.injective v.valuationSubring F) x y).mpr hxy
    rwa [← baseChange_integralModel_eq v.valuationSubring W]
  have hxv : v (x : F) ≤ 1 := (v.mem_valuationSubring_iff _).mp x.2
  refine ⟨⟨Point.some _ _ hF, (some_mem_nonsingularReduction_iff v hF hxv).mpr
    (hx ▸ hy ▸ hab)⟩, ?_⟩
  rw [nonsingularReductionHom_some_of_valuation_le_one v hF hxv (hx ▸ hy ▸ hab)]
  simp only [hx, hy]
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
section
section
open IsLocalRing
section
namespace WeierstrassCurve.Affine.Point
end WeierstrassCurve.Affine.Point
namespace WeierstrassCurve.Affine
open Point
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
theorem Point.nonsingularLift_reduction (P : W.Point) :
    ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toProjective.NonsingularLift (reduction v P) := by
  obtain ⟨X, hX, hX₁, hPX⟩ := exists_isUnimodular_toProjective_point_eq v P
  obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hX₁
  rw [reduction_eq_mk v hX₁ hPX, Projective.nonsingularLift_iff]
  exact (Projective.equation_iff_nonsingular_of_ne_zero
    (Function.ne_iff.mpr ⟨i, (hi.map (residue v.valuationSubring)).ne_zero⟩)).mp (hX.map _)
variable [DecidableEq F]
@[simp]
theorem nonsingularReduction_eq_top :
    W.nonsingularReduction v = ⊤ :=
  eq_top_iff.mpr fun P _ ↦ (mem_nonsingularReduction_iff v).mpr (nonsingularLift_reduction v P)
@[simp]
theorem Point.reduction_add (P Q : W.Point) :
    reduction v (P + Q) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.addMap
        (reduction v P) (reduction v Q) :=
  reduction_add_of_nonsingularLift v (nonsingularLift_reduction v P) (nonsingularLift_reduction v Q)
variable [DecidableEq (ResidueField v.valuationSubring)]
noncomputable def Point.reductionHom :
    W.Point →+
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point :=
  (W.nonsingularReductionHom v).comp <| (AddMonoidHom.id W.Point).codRestrict _
    fun P ↦ (mem_nonsingularReduction_iff v).mpr (nonsingularLift_reduction v P)
theorem Point.reductionHom_apply (P : W.Point) (hP : P ∈ W.nonsingularReduction v) :
    reductionHom v P = W.nonsingularReductionHom v ⟨P, hP⟩ :=
  (rfl)
@[simp]
theorem Point.reductionHom_toProjective_point (P : W.Point) :
    (reductionHom v P).toProjective.point = reduction v P := by
  rw [reductionHom_apply v P (by simp), nonsingularReductionHom_toProjective_point]
theorem Point.reductionHom_some_of_valuation_le_one {x y : F} (h : W.Nonsingular x y) (hx : v x ≤ 1)
    (h' : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Nonsingular
        (residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩)) :
    reductionHom v (some x y h) = some _ _ h' := by
  rw [reductionHom_apply v _ ((some_mem_nonsingularReduction_iff v h hx).mpr h')]
  exact nonsingularReductionHom_some_of_valuation_le_one v h hx h'
theorem Point.reductionHom_eq_zero_iff (P : W.Point) :
    reductionHom v P = 0 ↔ P = 0 ∨ 1 < v P.xCoord := by
  rw [reductionHom_apply v P (by simp), nonsingularReductionHom_eq_zero_iff]
@[simp]
theorem Point.reductionHom_some_of_one_lt {x y : F} (h : W.Nonsingular x y) (hx : 1 < v x) :
    reductionHom v (some x y h) = 0 :=
  (reductionHom_eq_zero_iff v _).mpr (.inr (by rwa [xCoord_some]))
theorem Point.reductionHom_surjective [HenselianLocalRing v.valuationSubring] :
    Function.Surjective (reductionHom v (W := W)) := fun Q ↦ by
  obtain ⟨P, rfl⟩ := W.nonsingularReductionHom_surjective v Q
  exact ⟨P, reductionHom_apply v _ P.2⟩
end WeierstrassCurve.Affine
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
section
section
namespace WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
theorem frobeniusTrace_sq_le_four_mul_card : W.frobeniusTrace ^ 2 ≤ 4 * Nat.card F := by
  have h := (Int.natCast_nonneg _).trans_eq <|
    TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
      (K := AlgebraicClosure F) W.toAffine W.frobeniusTrace (2 * Nat.card F)
  have hq : (0 : ℤ) < Nat.card F := Nat.cast_pos.mpr Nat.card_pos
  nlinarith
theorem hasse_bound :
    ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤ 4 * (Nat.card F : ℤ) := by
  rw [sub_sq_comm, ← frobeniusTrace_eq_card_point]
  exact W.frobeniusTrace_sq_le_four_mul_card
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
section
section
open TauCeti.Isogeny
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
@[simp]
theorem pullbackDifferential_dualFrobeniusIsogeny_invariantDifferential :
    (dualFrobeniusIsogeny W).pullbackDifferential (invariantDifferential W) =
      W.frobeniusTrace • invariantDifferential W := by
  rw [← Hom.pullbackDifferential_ofIsogeny, ofIsogeny_dualFrobeniusIsogeny,
    Hom.pullbackDifferential_sub_invariantDifferential,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential]
  simp
end TauCeti.Isogeny
namespace WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]
private theorem exists_separableDegree_dualFrobeniusIsogeny_eq :
    p.Prime ∧ ∃ f : ℕ, f ≠ 0 ∧ Nat.card F = p ^ f ∧
      (dualFrobeniusIsogeny W.toAffine).separableDegree = (mulByIntIsogenyOfNeZero W.toAffine
        (pow_ne_zero f (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0))).separableDegree := by
  rcases expChar_is_prime_or_one F p with hp | rfl
  · have := (TauCeti.CompatE.expChar_prime_iff (R := F) hp).1 ‹ExpChar F p›
    let _ := Fintype.ofFinite F
    obtain ⟨f, -, hq⟩ := FiniteField.card F p
    rw [← Nat.card_eq_fintype_card] at hq
    refine ⟨hp, f, f.ne_zero, hq, ?_⟩
    rw [separableDegree_dualFrobeniusIsogeny]
    apply congrArg TauCeti.Isogeny.separableDegree
    exact (mulByIntIsogeny_inj W.toAffine _ _).2 (by rw [hq, Nat.cast_pow])
  · have := charZero_of_expChar_one' F
    have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
    exact (not_finite F).elim
theorem isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny :
    W.IsSupersingular p ↔ IsPurelyInseparable
      (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange W.toAffine.FunctionField := by
  obtain ⟨-, f, hf, -, h⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  rw [← separableDegree_eq_one_iff_isPurelyInseparable, h,
    isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one p W hf]
theorem isOrdinary_iff_isSeparable_dualFrobeniusIsogeny :
    W.IsOrdinary p ↔ Algebra.IsSeparable
      (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange W.toAffine.FunctionField := by
  obtain ⟨hp, f, hf, hq, h⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  rw [← separableDegree_eq_degree_iff_isSeparable, h, degree_dualFrobeniusIsogeny, hq,
    isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq p W hp hf]
theorem isOrdinary_iff_not_dvd_frobeniusTrace :
    W.IsOrdinary p ↔ ¬(p : ℤ) ∣ W.frobeniusTrace := by
  have : CharP F p :=
    (TauCeti.CompatE.expChar_prime_iff (R := F) (exists_separableDegree_dualFrobeniusIsogeny_eq p W).1).1 ‹_›
  rw [isOrdinary_iff_isSeparable_dualFrobeniusIsogeny, isSeparable_iff_pullbackDifferential_ne_zero]
  simp [Affine.zsmul_invariantDifferential_eq_zero_iff, CharP.intCast_eq_zero_iff F p,
    -frobeniusTrace_def]
theorem isSupersingular_iff_dvd_frobeniusTrace :
    W.IsSupersingular p ↔ (p : ℤ) ∣ W.frobeniusTrace := by
  rw [← not_isOrdinary, isOrdinary_iff_not_dvd_frobeniusTrace, not_not]
theorem isSupersingular_iff_card_point_modEq_one :
    W.IsSupersingular p ↔ Nat.card W.toAffine.Point ≡ 1 [MOD p] := by
  obtain ⟨-, f, hf, hq, -⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  have hpq : (p : ℤ) ∣ Nat.card F := by
    rw [hq, Nat.cast_pow]
    exact dvd_pow_self _ hf
  rw [isSupersingular_iff_dvd_frobeniusTrace, frobeniusTrace_eq_card_point, add_sub_assoc,
    dvd_add_right hpq]
  simp [Nat.modEq_iff_dvd]
theorem isSupersingular_iff_frobeniusTrace_eq_zero (hq : Nat.card F = p) (hp : 5 ≤ p) :
    W.IsSupersingular p ↔ W.frobeniusTrace = 0 := by
  refine (isSupersingular_iff_dvd_frobeniusTrace p W).trans
    ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ dvd_zero _⟩
  have hHasse := W.frobeniusTrace_sq_le_four_mul_card
  rw [hk, hq] at hHasse
  rw [hk, mul_eq_zero, Int.natCast_eq_zero]
  right
  by_contra hk0
  have hp' : (5 : ℤ) ≤ p := mod_cast hp
  have hpk : p * k ^ 2 ≤ 4 := le_of_mul_le_mul_left (by linarith [hHasse]) (by omega : (0 : ℤ) < p)
  nlinarith [sq_abs k, Int.one_le_abs hk0]
theorem isSupersingular_iff_card_point_eq (hq : Nat.card F = p) (hp : 5 ≤ p) :
    W.IsSupersingular p ↔ Nat.card W.toAffine.Point = p + 1 := by
  rw [isSupersingular_iff_frobeniusTrace_eq_zero p W hq hp, frobeniusTrace_eq_card_point, hq,
    sub_eq_zero, eq_comm]
  norm_cast
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Subring
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
private theorem ofIsogeny_frobeniusIsogeny_mul_self :
    Hom.ofIsogeny (frobeniusIsogeny W) * Hom.ofIsogeny (frobeniusIsogeny W) =
      W.frobeniusTrace • Hom.ofIsogeny (frobeniusIsogeny W) - (Nat.card F : ℤ) • 1 := by
  rw [Hom.mul_def, ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny, ← Hom.one_def,
    natCast_zsmul]
theorem toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny :
    Subalgebra.toSubmodule (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W)}) =
      Submodule.span ℤ {1, Hom.ofIsogeny (frobeniusIsogeny W)} := by
  set π := Hom.ofIsogeny (frobeniusIsogeny W)
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [Subalgebra.mem_toSubmodule] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact Submodule.subset_span (by simp)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span (by simp))
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
      refine Submodule.mem_span_pair.2 ⟨a * c - b * d * Nat.card F,
        a * d + b * c + b * d * W.frobeniusTrace, ?_⟩
      have hπ := ofIsogeny_frobeniusIsogeny_mul_self W
      calc _ = (a * c) • (1 : Hom W W) + (a * d + b * c) • π + (b * d) • (π * π) := by
              rw [hπ]; module
        _ = (a • 1 + b • π) * (c • 1 + d • π) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, add_smul]
              abel
  · rintro _ (rfl | rfl)
    · exact (Algebra.adjoin ℤ _).one_mem
    · exact Algebra.subset_adjoin rfl
theorem linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff :
    LinearIndependent ℤ ![1, Hom.ofIsogeny (frobeniusIsogeny W)] ↔
      Hom.ofIsogeny (frobeniusIsogeny W) ∉ Set.range (Int.cast : ℤ → Hom W W) := by
  rw [LinearIndependent.pair_iff]
  refine ⟨fun h ⟨n, hn⟩ ↦ ?_, fun h s u hsu ↦ ?_⟩
  · simpa using h n (-1) (by rw [← hn, zsmul_eq_mul, mul_one]; simp)
  · obtain rfl | hu := eq_or_ne u 0
    · rw [zero_smul, add_zero, zsmul_one, Int.cast_eq_zero] at hsu
      exact ⟨hsu, rfl⟩
    ·
      have hπ := Hom.mem_range_of_zsmul_mem_range (ι := Int.castRingHom (Hom W W))
        (f := Hom.ofIsogeny (frobeniusIsogeny W)) Int.cast_injective hu ⟨-s, ?_⟩
      · rw [Int.coe_castRingHom] at hπ
        exact (h hπ).elim
      rw [eq_intCast, Int.cast_neg, ← zsmul_one, eq_comm, eq_neg_iff_add_eq_zero, add_comm, hsu]
private theorem finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_notMem
    (h : Hom.ofIsogeny (frobeniusIsogeny W) ∉ Set.range (Int.cast : ℤ → Hom W W)) :
    Module.finrank ℤ (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W)}) = 2 := by
  rw [← Subalgebra.finrank_toSubmodule, toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny,
    ← Matrix.range_cons_cons_empty, finrank_span_eq_card
      ((linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff W).2 h), Fintype.card_fin]
private theorem finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_mem
    (h : Hom.ofIsogeny (frobeniusIsogeny W) ∈ Set.range (Int.cast : ℤ → Hom W W)) :
    Module.finrank ℤ (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W)}) = 1 := by
  obtain ⟨n, hn⟩ := h
  have h1 := finrank_span_eq_card (R := ℤ)
    (linearIndependent_unique_iff.2 one_ne_zero : LinearIndependent ℤ ![(1 : Hom W W)])
  rw [Matrix.range_cons_empty, Fintype.card_fin] at h1
  rw [← Subalgebra.finrank_toSubmodule, toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny, ← hn,
    Set.pair_comm,
    Submodule.span_insert_eq_span (Submodule.mem_span_singleton.2 ⟨n, zsmul_one n⟩), h1]
theorem finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_two_iff :
    Module.finrank ℤ (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W)}) = 2 ↔
      Hom.ofIsogeny (frobeniusIsogeny W) ∉ Set.range (Int.cast : ℤ → Hom W W) :=
  ⟨fun h h' ↦ by simp [finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_mem W h'] at h,
    finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_notMem W⟩
theorem finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_one_iff :
    Module.finrank ℤ (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W)}) = 1 ↔
      Hom.ofIsogeny (frobeniusIsogeny W) ∈ Set.range (Int.cast : ℤ → Hom W W) :=
  ⟨fun h ↦ not_not.1 fun h' ↦ by
    simp [finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_notMem W h'] at h,
    finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_mem W⟩
theorem ofIsogeny_frobeniusIsogeny_notMem_range_intCast_of_not_isSquare
    (hq : ¬IsSquare (Nat.card F)) :
    Hom.ofIsogeny (frobeniusIsogeny W) ∉ Set.range (Int.cast : ℤ → Hom W W) := by
  rintro ⟨n, hn⟩
  have hdeg := congrArg Hom.degree hn
  rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny, ← zsmul_one, Hom.one_def, Hom.degree_zsmul,
    Hom.degree_id, mul_one] at hdeg
  exact hq ⟨n.natAbs, by rw [← hdeg, sq]⟩
end TauCeti.Isogeny
namespace WeierstrassCurve
open TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]
theorem isSupersingular_of_ofIsogeny_frobeniusIsogeny_mem_range_intCast
    (h : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∈
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    W.IsSupersingular p := by
  obtain ⟨n, hn⟩ := h
  set m := W.frobeniusTrace - n
  have hdual : Hom.ofIsogeny (dualFrobeniusIsogeny W.toAffine) = m • Hom.id W.toAffine := by
    rw [ofIsogeny_dualFrobeniusIsogeny, ← hn, ← zsmul_one n, Hom.one_def, ← sub_smul]
  have hm : (m : F) = 0 := by
    have hdeg := congrArg Hom.degree hdual
    rw [Hom.degree_ofIsogeny, degree_dualFrobeniusIsogeny, Hom.degree_zsmul, Hom.degree_id,
      mul_one] at hdeg
    have := Fintype.ofFinite F
    have hq : (((m.natAbs ^ 2 : ℕ) : ℤ) : F) = 0 := by
      rw [Int.cast_natCast, ← hdeg, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
    rwa [Nat.cast_pow, Int.natAbs_sq, Int.cast_pow, pow_eq_zero_iff two_ne_zero] at hq
  rw [← not_isOrdinary, isOrdinary_iff_isSeparable_dualFrobeniusIsogeny,
    isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny, hdual,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential, ne_eq,
    zsmul_invariantDifferential_eq_zero_iff, not_not]
  exact hm
theorem finrank_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary (h : W.IsOrdinary p) :
    Module.finrank ℤ (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) = 2 :=
  (finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_two_iff W.toAffine).2 fun h' ↦
    not_isSupersingular.2 h (isSupersingular_of_ofIsogeny_frobeniusIsogeny_mem_range_intCast p W h')
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary
section
section
open TauCeti.Isogeny WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {F : Type*} [Field F] {p : ℕ} [ExpChar F p] {W : WeierstrassCurve F} [W.IsElliptic]
open scoped Classical in
private theorem mul_comm_of_nsmul_eq_zero [IsAlgClosed F] {Q : W.toAffine.Point}
    (hQ : p • Q = 0) (hQ₀ : Q ≠ 0) (f g : Hom W.toAffine W.toAffine) : f * g = g * f := by
  have mem {m : ℤ} {z : W.toAffine.Point} : z ∈ AddSubgroup.torsionBy _ m ↔ m • z = 0 :=
    Submodule.mem_torsionBy_iff m z
  have hcyc := (torsionBy_eq_zmultiples p W hQ hQ₀).le
  have hdiv (k : ℕ) : ∃ y : W.toAffine.Point, p ^ k • y = Q := by
    have hne : ((p ^ k : ℕ) : Hom W.toAffine W.toAffine) ≠ 0 :=
      Nat.cast_ne_zero.2 (pow_ne_zero k (expChar_ne_zero F p))
    obtain ⟨y, hy⟩ := Hom.pointMap_surjective hne Q
    exact ⟨y, by rwa [← nsmul_one, Hom.nsmul_pointMap, Hom.one_def, Hom.id_pointMap] at hy⟩
  choose y hy using hdiv
  have hy' (k : ℕ) : (p : ℤ) ^ k • y k = Q := by rw [← Nat.cast_pow, natCast_zsmul, hy k]
  have hmul (h : Hom W.toAffine W.toAffine) (k : ℕ) :
      ∃ a : ℤ, h.pointMap (y k) = a • y k := by
    have hle := AddSubgroup.torsionBy_pow_succ_le_zmultiples (n := p) (y := y k) (k := k)
      (by rwa [hy' k])
    obtain ⟨a, ha⟩ := hle (mem.2 (by
      rw [← Hom.pointMap_zsmul h, pow_succ', mul_smul, hy' k, natCast_zsmul, hQ,
        Hom.pointMap_zero]))
    exact ⟨a, ha.symm⟩
  have hcomm (k : ℕ) : (f * g).pointMap (y k) = (g * f).pointMap (y k) := by
    obtain ⟨a, ha⟩ := hmul f k
    obtain ⟨b, hb⟩ := hmul g k
    rw [Hom.mul_def, Hom.mul_def, Hom.comp_pointMap, Hom.comp_pointMap, ha, hb,
      Hom.pointMap_zsmul, Hom.pointMap_zsmul, ha, hb, smul_smul, smul_smul, mul_comm]
  have hkill {j k : ℕ} (hjk : j < k) : p ^ k • y j = 0 := by
    rw [← Nat.sub_add_cancel hjk, pow_add, mul_smul, pow_succ', mul_smul, hy j, hQ, smul_zero]
  have hinj : Function.Injective y := by
    intro j k hjk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hQ₀ (by rw [← hy k, ← hjk, hkill hlt])
    · exact hQ₀ (by rw [← hy j, hjk, hkill hlt])
  exact Hom.eq_of_infinite_setOf_pointMap_eq
    (Set.infinite_of_injective_forall_mem hinj hcomm)
theorem mul_comm_of_isOrdinary (hW : W.IsOrdinary p) (f g : Hom W.toAffine W.toAffine) :
    f * g = g * f := by
  classical
  let Ω := AlgebraicClosure F
  have : (W.baseChange Ω).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap F Ω).injective p
  obtain ⟨Q, hQ, hQ₀⟩ := isOrdinary_iff_exists.1 hW
  rw [← Hom.map_inj (algebraMap F Ω), ← Hom.mapRingHom_apply, ← Hom.mapRingHom_apply, map_mul,
    map_mul]
  exact mul_comm_of_nsmul_eq_zero (W := W.baseChange Ω) hQ hQ₀ _ _
end WeierstrassCurve
noncomputable section
namespace TauCeti
variable {F : Type*} [Field F] {p : ℕ} [ExpChar F p]
variable {W : WeierstrassCurve F} [W.IsElliptic]
def OrdinaryEnd (_hW : W.IsOrdinary p) : Type _ := Hom W.toAffine W.toAffine
namespace OrdinaryEnd
variable (hW : W.IsOrdinary p)
instance : CommRing (OrdinaryEnd hW) where
  toRing := inferInstanceAs (Ring (Hom W.toAffine W.toAffine))
  mul_comm := by
    dsimp only [OrdinaryEnd]
    exact WeierstrassCurve.mul_comm_of_isOrdinary hW
instance : IsDomain (OrdinaryEnd hW) :=
  inferInstanceAs (IsDomain (Hom W.toAffine W.toAffine))
instance : CharZero (OrdinaryEnd hW) :=
  inferInstanceAs (CharZero (Hom W.toAffine W.toAffine))
def ringEquiv : OrdinaryEnd hW ≃+* Hom W.toAffine W.toAffine := RingEquiv.refl _
end OrdinaryEnd
end TauCeti
end
end
end
