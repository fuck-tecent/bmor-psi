import Conjectures.Goldbach.Anon05Joint.AdBase

open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (omega (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def cut (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def law (X : ℕ) (s t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase s - 1)) / (GaussDisk.N p : ℂ))
def bell (v s : ℝ) : ℂ := Complex.exp ((v:ℂ) * Complex.I * (s:ℂ) - (v:ℂ) * (s:ℂ)^2/2)

end Aj05
