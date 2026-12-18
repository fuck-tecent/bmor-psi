import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic
import Conjectures.TriangleLogSaving.SM12.JDefs

open MeasureTheory Real Set Metric
noncomputable section
namespace Shift18

def D (L : ℝ) : Set ℂ := {z | |z.re| ≤ 7 ∧ |z.im| ≤ 2/L}
def w (L h : ℝ) := Mesh12.w a (-h) L
def seg := Set.Icc 0 (2*Real.pi)
def T (L h : ℝ) (f : ℂ → ℂ) := Mesh12.Jensen.trace (D L) (w L h) f

def cosPart (P B σ : ℝ) (z : ℂ) : ℂ := Complex.cos ((P:ℂ)+B*z+σ)
def b (y : ℝ) : ℝ := Real.log (y/(2*Real.pi))/2
def l (G : ℂ → ℂ) (K : ℕ) := 2*(deriv (SM23.th G) ((2*π*(K:ℝ)^2+a*K/2:ℝ):ℂ)).re+11/5
def V (G : ℂ → ℂ) (c : ℝ) := (deriv (SM23.th G) (c:ℂ)).re
def P (G : ℂ → ℂ) (c y : ℝ) := (SM23.th G c).re-(SM23.th G y).re

def actual (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (σ z : ℂ) : ℂ :=
  let s := (c:ℂ)+z+σ/(Real.log K:ℂ)
  SM23.Rr K s + Complex.exp (Complex.I*SM23.th G s) * F K ((y:ℂ)+z) +
    Complex.exp (-Complex.I*SM23.th G s)*star (F K (star ((y:ℂ)+z)))
def ideal (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (σ z : ℂ) : ℂ :=
  let h := Complex.exp (Complex.I * (SM23.th G y + (b y:ℂ)*z)) * Z ((y:ℂ)+z)
  h * (2 * Complex.cos ((P G c y:ℂ) + ((Real.log K-b y:ℝ):ℂ)*z + σ))

end Shift18
