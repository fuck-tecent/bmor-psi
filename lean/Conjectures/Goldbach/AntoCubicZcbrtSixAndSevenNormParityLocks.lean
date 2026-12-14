import Mathlib

theorem Conjectures.Goldbach.AntoCubicZcbrtSixAndSevenNormParityLocks : (by
  classical
  exact
    let nm6 : ℤ → ℤ → ℤ → ℤ := fun a b c => a ^ 3 + 6 * b ^ 3 + 36 * c ^ 3 - 18 * a * b * c
    let nm7 : ℤ → ℤ → ℤ → ℤ := fun a b c => a ^ 3 + 7 * b ^ 3 + 49 * c ^ 3 - 21 * a * b * c
    (nm6 2 (-1) 0 = 2 ∧ ∀ a b c : ℤ, Odd (nm6 a b c) ↔ Odd a) ∧
    (∀ a b c : ℤ, nm7 a b c ≠ 2 ∧ nm7 a b c ≠ -2) ∧
    (∀ a b c : ℤ, Odd (nm7 a b c) ↔ (Odd (a + b + c) ∧ ¬ (Odd a ∧ Odd b ∧ Odd c)))) := by
  dsimp only
  refine ⟨⟨by decide, ?_⟩, ?_, ?_⟩
  · intro a b c
    simp only [← ZMod.intCast_eq_one_iff_odd]
    push_cast
    exact (by decide : ∀ x y z : ZMod 2, x^3 + 6*y^3 + 36*z^3 - 18*x*y*z = 1 ↔ x = 1) a b c
  · intro a b c
    have h : ∀ x : ZMod 7, x^3 ≠ 2 ∧ x^3 ≠ -2 := by decide
    constructor <;> intro e <;> apply_fun (fun t : ℤ => (t : ZMod 7)) at e <;>
      push_cast at e <;> simp [show (7 : ZMod 7) = 0 by decide, show (49 : ZMod 7) = 0 by decide,
        show (21 : ZMod 7) = 0 by decide] at e
    · exact (h a).1 e
    · exact (h a).2 e
  · intro a b c
    simp only [← ZMod.intCast_eq_one_iff_odd]
    push_cast
    exact (by decide : ∀ x y z : ZMod 2, x^3 + 7*y^3 + 49*z^3 - 21*x*y*z = 1 ↔
      x + y + z = 1 ∧ ¬ (x = 1 ∧ y = 1 ∧ z = 1)) a b c
