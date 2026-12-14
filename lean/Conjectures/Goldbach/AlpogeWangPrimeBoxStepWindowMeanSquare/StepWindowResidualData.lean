import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSparseMasks
open Set
noncomputable section
namespace StepWindowResidualData
open StepWindowRawData StepWindowSparseMasks
def rawV (k X Z : ℕ) (hX : 2≤X) (l u : Fin k → ℝ) (w : ℝ → ℝ)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) : ℤ →₀ ℝ :=
  weightedReal k X hX w hsup (count Z X l u)

def modelR (k X Z : ℕ) (hX : 2≤X) (l u : Fin k → ℝ) (w : ℝ → ℝ)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) : ℤ →₀ ℝ :=
  weightedReal k X hX w hsup (mass Z l u)

def residual (k X Z d : ℕ) (hX : 2≤X) (l u : Fin k → ℝ) (w : ℝ → ℝ)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) : ℤ →₀ ℂ :=
  weightedResidual d (castComplex (rawV k X Z hX l u w hsup)) (castComplex (modelR k X Z hX l u w hsup))

end StepWindowResidualData
end
