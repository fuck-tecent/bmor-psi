import Mathlib
noncomputable section
namespace TF44
open MeasureTheory
open scoped Classical

def mult (ν ξ : ℝ) := ∑' n : ℕ, (4/(ν+2*(n:ℝ))) * ξ^2 / (ξ^2+(ν+2*(n:ℝ))^2)

def ft (v : ℝ → ℝ) (ξ : ℝ) :=
  let g := fun x : ℝ => ((v x : ℝ) : ℂ)
  if h : MemLp g 2 volume then ((2*Real.pi)^(-(1:ℝ)/2) : ℝ) •
    ((Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp g)) (ξ/(2*Real.pi))) else 0

def kinetic (ν : ℝ) (v : ℝ → ℝ) (ξ : ℝ) := mult ν ξ*‖ft v ξ‖^2

def Dom (ν : ℝ) (V : ℝ → ℝ) (C : ℝ) (v : ℝ → ℝ) :=
  MemLp v 2 volume ∧ Integrable (kinetic ν v) volume ∧
    Integrable (fun t => (V t+C)*(v t)^2) volume

def form (ν : ℝ) (V : ℝ → ℝ) (v : ℝ → ℝ) :=
  (∫ ξ : ℝ, kinetic ν v ξ)+(∫ t : ℝ, V t*(v t)^2)

def shifted (ν : ℝ) (V : ℝ → ℝ) (C : ℝ) (v : ℝ → ℝ) :=
  form ν V v+C*(∫ t : ℝ, (v t)^2)

end TF44
