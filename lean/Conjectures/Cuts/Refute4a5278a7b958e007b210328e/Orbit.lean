import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View

open Real MeasureTheory Set

noncomputable section
namespace Shift18

def base (K : ℕ) := 2*π*(K:ℝ)^2
def center (K j : ℕ) := base K + ((j:ℝ)+1/2)*a
def code (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (m : ℕ) :=
  2*V G c - l G K/(m:ℝ) - 2*b y
def rho (K : ℕ) (x : ℝ) := ‖F K (x:ℂ)‖^2
def stripe (G : ℂ → ℂ) (K : ℕ) (y : ℝ) :=
   ∫ v in Icc (-(2/l G K)) (2/l G K), pressure K y v

def raw (K : ℕ) (u s : ℝ) : ℂ :=
   ∫ x, (g (x-u):ℂ) * (e (s * x) * F K x)^2

def clear (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) : Prop :=
   ∀ m ∈ Finset.Icc (2:ℕ) 4,
    ‖raw K y (V G c - l G K / (2*m))‖ < 9/10 * M (rho K) y

def okay (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) : Prop :=
   (∀ σ ∈ seg, clear G K c (y-σ/Real.log K)) ∧
   stripe G K y ≤ (Real.log K)^4

def scale (N : ℕ) (u : ℝ) := ⌊(N:ℝ)/(2*π)*Real.exp (u+11/10)⌋₊
def q (N : ℕ) := (Real.log N)^((1:ℝ)/100)
def scaleFreq (K : ℕ) (u : ℝ) (m : ℕ) :=
   (1-2/(m:ℝ)) * (Real.log K+11/10)+u

end Shift18
