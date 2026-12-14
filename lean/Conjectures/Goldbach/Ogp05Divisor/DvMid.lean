import Conjectures.Goldbach.Ogp05Divisor.DvBase

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

def mid (X k : ℕ) : Finset G := P X \ primes k

def midCount (X k : ℕ) (z : G) : ℕ := ((mid X k).filter fun p => p ∣ z).card

def osc (X k : ℕ) (t : ℝ) (z : G) : ℂ :=
  phase (t * ((midCount X k (z+1) : ℝ) - (midCount X k z : ℝ)))

def weighted (X k : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, (mask k (As05.Z w) : ℂ) * osc X k t (As05.Z w)) /
    ((As05.S X).card : ℂ)

def predictor (X k : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ mid X k, ((1:ℂ) + ((phase t - 1) + (phase (-t) - 1)) / (N p:ℂ))

end Dv05
