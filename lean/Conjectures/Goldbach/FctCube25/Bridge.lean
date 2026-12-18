import Mathlib

/- Three orientations of the problem, with the signed normalization of
   M. Jaswal, New exponents for the generalized Fermat equation, Theorem C.
   This file proves the reduction. -/

namespace CubeTwentyFive

def Relation (x y z j k : ℕ) : Prop :=
  x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2

structure Input (x y z : ℕ) : Prop where
  hx : 1 < x
  hy : 1 < y
  hz : 1 < z
  xy : x.Coprime y
  xz : x.Coprime z
  yz : y.Coprime z
  eqn : Relation x y z 3 25

def Core (a b c : ℤ) : Prop :=
  1 < a.natAbs ∧ 1 < b.natAbs ∧ 1 < c.natAbs ∧
  a.natAbs.Coprime b.natAbs ∧ a.natAbs.Coprime c.natAbs ∧
  b.natAbs.Coprime c.natAbs ∧ a^2 + b^3 = c^25

theorem normalize {x y z : ℕ} (h : Input x y z) :
    ∃ b c : ℤ, b.natAbs = y ∧ c.natAbs = z ∧ Core x b c := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, e⟩ := h
  rcases e with e | e | e
  · refine ⟨y, z, rfl, rfl, hx, hy, hz, hxy, hxz, hyz, ?_⟩
    exact_mod_cast e
  · refine ⟨-(y : ℤ), -(z : ℤ), Int.natAbs_neg _, Int.natAbs_neg _, ?_⟩
    unfold Core
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨hx, hy, hz, hxy, hxz, hyz, ?_⟩
    have e' : (x : ℤ)^2 + (z : ℤ)^25 = (y : ℤ)^3 := by exact_mod_cast e
    rw [show (-(y : ℤ))^3 = -((y : ℤ)^3) by ring,
      show (-(z : ℤ))^25 = -((z : ℤ)^25) by ring, ← e']
    ring
  · refine ⟨-(y : ℤ), z, Int.natAbs_neg _, rfl, ?_⟩
    unfold Core
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨hx, hy, hz, hxy, hxz, hyz, ?_⟩
    have e' : (y : ℤ)^3 + (z : ℤ)^25 = (x : ℤ)^2 := by exact_mod_cast e
    rw [← e']
    ring

end CubeTwentyFive
