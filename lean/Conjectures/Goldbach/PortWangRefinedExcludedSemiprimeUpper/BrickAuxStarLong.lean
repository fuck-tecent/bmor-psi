import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar

/- BrickAuxStarLong -/
section

open Finset
namespace EXBrick.Star

def LongEstimate (C : ℝ) : Prop :=
  ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ},
    Wang2.Tail.Measure P x w 0.19829 →
    (∀ s ∈ Fs, 7 ≤ s.card ∧ Bad P x w F s) → (∑ s ∈ Fs, F s) ≤ C

end EXBrick.Star

end
