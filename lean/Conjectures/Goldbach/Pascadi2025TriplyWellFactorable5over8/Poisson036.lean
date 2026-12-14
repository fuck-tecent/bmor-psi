import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero035
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDispIntegral

-- Fixed-residue adaptation of PoissonDefs.
namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

def mainPhase (a q t u i j : ℕ) (h : ℤ) : ℂ :=
  phaseInv (j*t) (i*u) ((a:ℤ)*h*compDiv q i j)

def smallPhase (a q t u i : ℕ) (h : ℤ) : ℂ :=
  eC ((a:ℝ)*h/((q:ℝ)*t*u*i))

def freqTerm (a M q t u i j : ℕ) (h : ℤ) : ℂ :=
  bumpHat ((h:ℝ)*M/((q:ℝ)*t*u)) * mainPhase a q t u i j h

def fullKernel (a M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q t u i j : ℕ) : ℂ :=
  ∑ h ∈ freq,
    cut h * freqTerm a M q t u i j h * smallPhase a q t u i h / ((q:ℂ)*t*u)

def cutJointNZ (a M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q t u i j : ℕ) : ℂ :=
  ∑ h ∈ freq, cut h * bumpHat ((h:ℝ)*M/((q:ℝ)*t*u)) /
    ((q:ℂ)*t*u) * phaseInv (j*t) (i*u) ((a:ℤ)*h*compDiv q i j)

def kernel (a M H q t u i j : ℕ) : ℂ :=
  cutJointNZ a M (freqs (2*H)) (cutoffWeight H) q t u i j

def rawNonzero (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (kernel a M H)

def orientedRaw (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (fun q t u i j => if j < i then kernel a M H q t u i j else 0)

def residual (a M H q t u i j : ℕ) : ℂ :=
  pairCount a M q t u i j - (jointZero M q t u + (M:ℂ)*kernel a M H q t u i j)

end

end Pascal.Poisson
