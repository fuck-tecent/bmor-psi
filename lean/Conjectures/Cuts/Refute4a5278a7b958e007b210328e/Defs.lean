import Mathlib
import Conjectures.TriangleLogSaving.SM23

open MeasureTheory Set Real

noncomputable section
namespace Shift18

def a : ℝ := 2 * Real.sqrt (2 * Real.pi)
def g (x : ℝ) : ℝ := if |x/a| ≤ 1 then (Real.cos (Real.pi*(x/a)/2))^2 else 0
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def F (K : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 K, (n:ℂ)^(-1/2-Complex.I*z)
def Z (z : ℂ) : ℂ := riemannZeta ((1:ℂ)/2 + Complex.I*z)
def M (μ : ℝ → ℝ) (c : ℝ) : ℝ := ∫ x, g (x-c) * μ x
def wave (μ : ℝ → ℝ) (c ω : ℝ) : ℂ := ∫ x, ((g (x-c) * μ x : ℝ) : ℂ)*e (ω*(x-c))
def A (K : ℕ) : ℝ := Real.log K
def pressure (K : ℕ) (y v : ℝ) : ℝ :=
  ∫ t : ℝ, (2/(4+t^2)) * ‖F K ((y+t:ℝ)+Complex.I*(v:ℂ))‖^2

end Shift18
