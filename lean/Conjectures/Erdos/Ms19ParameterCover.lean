import Mathlib
import Conjectures.Erdos.Ms19PortraitGap
import Conjectures.Erdos.Ms19ParameterCover.Reduction

/-!
Combine the strict lower slope, the orbit discriminant upper bound
and the computable polynomial for bounded height.
-/

theorem Conjectures.Erdos.Ms19ParameterCover : (by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    let long := fun D m n : ℕ =>
      1 ≤ n ∧ (2*D+2 ≤ n ∨ 2*D+3+(if n=2 then 1 else 0) ≤ m+n)
    let small := fun (D : ℕ) (c z : ℂ) =>
      let E := IntermediateField.adjoin ℚ ({c,z} : Set ℂ)
      FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ D
    let exactOrbit := fun (c z : ℂ) (m n : ℕ) =>
      let a := fun i : ℕ => (fun w : ℂ => w^2+c)^[i] z
      a (m+n) = a m ∧ Set.InjOn a (Set.Iio (m+n))
    ∃ F : ℕ × ℕ × ℕ → List ℤ, Computable F ∧
    ∀ D m n : ℕ, 1 ≤ D → long D m n →
    P (F (D,m,n)) ≠ 0 ∧ ∀ c z : ℂ,
      small D c z → exactOrbit c z m n →
      Polynomial.aeval c (P (F (D,m,n))) = 0) := by
  exact Ms19Param.cover_of_gap Conjectures.Erdos.Ms19PortraitGap
