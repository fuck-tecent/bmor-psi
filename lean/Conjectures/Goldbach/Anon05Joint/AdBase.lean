import Conjectures.Goldbach.Anon05Sign.AsAReduce

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

def V (X : ℕ) : ℝ := log (log (X : ℝ))
def omega (z : G) : ℕ := (UniqueFactorizationMonoid.factors z).card
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
def total (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)

def y (X : ℕ) : ℝ := (X : ℝ)^(1/(10000 * V X) : ℝ)
def P (X : ℕ) := gPrimaryPrimes ⌊y X⌋₊
def small (X : ℕ) (z : G) : ℕ := ((P X).filter fun p => p ∣ z).card
def trunc (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)
def model (X : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase (-t) - 1)) / (GaussDisk.N p : ℂ))

end Aj05Aux
