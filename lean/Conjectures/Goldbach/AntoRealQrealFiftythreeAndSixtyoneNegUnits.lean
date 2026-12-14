import Mathlib

theorem Conjectures.Goldbach.AntoRealQrealFiftythreeAndSixtyoneNegUnits : (by
  classical
  exact
    let R53 := QuadraticAlgebra ℤ 13 1
    let nm53 : R53 → ℤ := fun z => z.re ^ 2 + z.re * z.im - 13 * z.im ^ 2
    let R61 := QuadraticAlgebra ℤ 15 1
    let nm61 : R61 → ℤ := fun z => z.re ^ 2 + z.re * z.im - 15 * z.im ^ 2
    (nm53 ⟨3, 1⟩ = -1 ∧ ∀ z : R53, nm53 z ≠ 2 ∧ nm53 z ≠ -2) ∧
    (nm61 ⟨17, 5⟩ = -1 ∧ ∀ z : R61, nm61 z ≠ 2 ∧ nm61 z ≠ -2)) := by
  have h : ∀ x y : ZMod 4, x^2 + x*y - 13*y^2 ≠ 2 ∧ x^2 + x*y - 15*y^2 ≠ 2 := by decide
  refine ⟨⟨rfl, fun z => ?_⟩, ⟨rfl, fun z => ?_⟩⟩
  · constructor <;> intro e <;> apply (h z.re z.im).1 <;>
      have t := congrArg (fun a : ℤ => (a : ZMod 4)) e <;>
      dsimp at t <;> push_cast at t <;> exact t
  · constructor <;> intro e <;> apply (h z.re z.im).2 <;>
      have t := congrArg (fun a : ℤ => (a : ZMod 4)) e <;>
      dsimp at t <;> push_cast at t <;> exact t
