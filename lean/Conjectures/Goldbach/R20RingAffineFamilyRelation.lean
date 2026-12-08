import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel

theorem Conjectures.Goldbach.R20RingAffineFamilyRelation : (by
    classical
    exact ∀ (A : Type) [AddCommGroup A] (c d : A) (p q p' q' : ℕ),
      Odd p → Odd q → Odd p' → Odd q' → 3 ≤ p → 3 ≤ q → 3 ≤ p' → 3 ≤ q' →
      p + q = p' + q' →
      (c + ((p - 3) / 2 : ℕ) • d) + (c + ((q - 3) / 2 : ℕ) • d) =
      (c + ((p' - 3) / 2 : ℕ) • d) + (c + ((q' - 3) / 2 : ℕ) • d)) := by
  classical
  intro A _ c d p q p' q' hp hq hp' hq' h3p h3q h3p' h3q' hsum
  rcases hp with ⟨kp, rfl⟩
  rcases hq with ⟨kq, rfl⟩
  rcases hp' with ⟨kp', rfl⟩
  rcases hq' with ⟨kq', rfl⟩
  have hidx : (2 * kp + 1 - 3) / 2 + (2 * kq + 1 - 3) / 2 =
      (2 * kp' + 1 - 3) / 2 + (2 * kq' + 1 - 3) / 2 := by omega
  calc
    (c + ((2 * kp + 1 - 3) / 2 : ℕ) • d) + (c + ((2 * kq + 1 - 3) / 2 : ℕ) • d)
      = (c + c) + (((2 * kp + 1 - 3) / 2 + (2 * kq + 1 - 3) / 2 : ℕ) • d) := by
          rw [add_nsmul]; abel
    _ = (c + c) + (((2 * kp' + 1 - 3) / 2 + (2 * kq' + 1 - 3) / 2 : ℕ) • d) := by
          rw [hidx]
    _ = (c + ((2 * kp' + 1 - 3) / 2 : ℕ) • d) + (c + ((2 * kq' + 1 - 3) / 2 : ℕ) • d) := by
          rw [add_nsmul]; abel
