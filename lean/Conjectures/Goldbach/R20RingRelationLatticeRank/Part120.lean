import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part119

section
namespace PrimeRelations.SignedBridge.Shortcut

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def sineSum (p : ℕ) (α : UnitCircle) : ℂ :=
  ∑ n ∈ Icc 1 p, ((vonMangoldt n * Sine.weight (n / (p : ℝ)) : ℝ) : ℂ) * fourier (n : ℤ) α

def sineIntegrand (p : ℕ) (α : UnitCircle) : ℂ :=
  sharpFourierSum p α ^ 2 * conj (sineSum p α) * fourier (-(p : ℤ)) α

theorem sineSum_cont (p : ℕ) : Continuous (sineSum p) :=
  continuous_finsetSum _ fun n _ => (fourier (n : ℤ)).continuous.const_mul _

theorem sineIntegrand_cont (p : ℕ) : Continuous (sineIntegrand p) := by
  have sharp : Continuous (sharpFourierSum p) :=
    continuous_finsetSum _ fun n _ => (fourier (n : ℤ)).continuous.const_mul _
  exact ((sharp.pow 2).mul (Complex.continuous_conj.comp (sineSum_cont p))).mul (fourier _).continuous

end
end PrimeRelations.SignedBridge.Shortcut
end
