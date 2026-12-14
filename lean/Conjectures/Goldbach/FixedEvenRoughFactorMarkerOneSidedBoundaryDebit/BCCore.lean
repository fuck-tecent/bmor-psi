import Mathlib
open Finset MeasureTheory
noncomputable section
namespace MarkerConst

def ν : ℝ := 1663/10000
def ρ : ℝ := (1-ν)/2
def β : ℝ := 49999/100000

def C : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, t => if ν ≤ t then 1 else 0
  | k+2, t => ∫ s in Set.Icc (((k+1:ℕ):ℝ)*ν) (t-ν), C (k+1) s / s

def F (k : ℕ) (t : ℝ) := C k t / t

def term (k j : ℕ) (b : ℝ) :=
  if j = 0 then C k 1
  else if k ≤ j then 0
  else ∫ s in Set.Icc ((j:ℝ)*ν) (min b (1-((k-j:ℕ):ℝ)*ν)), F j s * F (k-j) (1-s)

def entry (k : ℕ) :=
  term k 0 β - term k 1 β + (term k 2 β - term k 2 ρ) - term k 3 β

def total := ∑ k ∈ range 6, entry (k+1)
def Goal : Prop := 860192 / (10:ℝ)^9 ≤ total

end MarkerConst
end
