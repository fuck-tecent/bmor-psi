import Mathlib.Data.Int.Basic

namespace DegreeWindow

/-- Possible lower ends of a common edge from (24,7), before the
    diagonal and divisibility obstructions are used. -/
def successorPool : List (ℤ × ℤ) :=
  [(-3, 0), (-2, 0), (-1, 0), (1, 1), (2, 1), (3, 1),
   (5, 2), (6, 2), (9, 3), (10, 3), (13, 4), (17, 5)]

theorem successor_candidates {a b : ℤ} (hb : 0 ≤ b) (ht : b < 7)
    (hface : 4 * b - 4 < a) (hpos : 7 * a < 24 * b) :
    (a, b) ∈ successorPool := by
  have rows : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cols : a = -3 ∨ a = -2 ∨ a = -1 := by omega
    rcases cols with rfl | rfl | rfl <;> decide
  · have cols : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases cols with rfl | rfl | rfl <;> decide
  · have cols : a = 5 ∨ a = 6 := by omega
    rcases cols with rfl | rfl <;> decide
  · have cols : a = 9 ∨ a = 10 := by omega
    rcases cols with rfl | rfl <;> decide
  · have col : a = 13 := by omega
    subst a
    decide
  · have col : a = 17 := by omega
    subst a
    decide
  · omega

private theorem successor_table :
    ∀ p ∈ successorPool, p.1 ≠ p.2 →
      24 * p.2 - 7 * p.1 ∣ 17 * (Int.gcd (24 - p.1) (7 - p.2) : ℤ) →
      (p.1 = 3 ∧ p.2 = 1) ∨ (p.1 = 10 ∧ p.2 = 3) ∨
        (p.1 = 17 ∧ p.2 = 5) := by
  decide

/-- The extra divisibility condition is an input, not a consequence
    of the half-plane bounds alone. -/
theorem successor_filter {a b : ℤ} (hb : 0 ≤ b) (ht : b < 7)
    (hface : 4 * b - 4 < a) (hpos : 7 * a < 24 * b) (hoff : a ≠ b)
    (hdiv : 24 * b - 7 * a ∣ 17 * (Int.gcd (24 - a) (7 - b) : ℤ)) :
    (a = 3 ∧ b = 1) ∨ (a = 10 ∧ b = 3) ∨ (a = 17 ∧ b = 5) :=
  successor_table (a, b) (successor_candidates hb ht hface hpos) hoff hdiv

/-- All three remaining points lie on the same line as (24,7).
    In particular none gives an earlier edge of greater slope. -/
theorem successor_weight {a b : ℤ} (hb : 0 ≤ b) (ht : b < 7)
    (hface : 4 * b - 4 < a) (hpos : 7 * a < 24 * b) (hoff : a ≠ b)
    (hdiv : 24 * b - 7 * a ∣ 17 * (Int.gcd (24 - a) (7 - b) : ℤ)) :
    -2 * a + 7 * b = 1 := by
  have ends := successor_filter hb ht hface hpos hoff hdiv
  omega

/-- On the terminal faces the respective y-exponents are even and odd.
    A contribution to the constant Jacobian has exponent sum (1,1). -/
theorem successor_endpoints {i u : ℤ} {j v : ℕ}
    (hp : -2 * i + 7 * (j : ℤ) ≤ 2) (hq : -2 * u + 7 * (v : ℤ) ≤ 3)
    (hx : i + u = 1) (hy : j + v = 1) :
    i = -1 ∧ j = 0 ∧ u = 2 ∧ v = 1 := by
  omega

/-- After eliminating the coefficient at (-1,0) by a scalar shear,
    the second support satisfies the required lower bound. -/
theorem successor_second_bound {i : ℤ} {j : ℕ}
    (hq : -2 * i + 7 * (j : ℤ) ≤ 3) (hex : j = 0 → i ≠ -1) :
    2 * (j : ℤ) ≤ i := by
  omega

end DegreeWindow
