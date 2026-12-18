import Conjectures.TriangleLogSaving.Lc3.TupleBase

noncomputable section
namespace LC3
open Finset
open scoped Classical

def u (N n : ℕ) : ℝ := Real.log n / (100 * Real.log N)

def spec (N Q : ℕ) (c : ℤ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(Q:ℤ)) (Q:ℤ), c k * Complex.exp (2 * Real.pi * Complex.I * k * u N n)

def amp (χ : DirichletCharacter ℂ 73) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod 73) * Complex.exp (Complex.I * t * Real.log n) / (Real.sqrt n : ℂ)

def liftF (N : ℕ) (χ : DirichletCharacter ℂ 73) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  χ (n : ZMod 73) * (Real.sqrt N : ℂ) / (Real.sqrt n : ℂ) * v n

end LC3
end
