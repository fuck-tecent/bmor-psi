import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global

noncomputable section
namespace ShortAP

def winFactor {q : ℕ} [NeZero q] (X : ℕ) (ω : ℕ × ℕ) (z : ZMod q) (u : ℤ) : ℝ :=
  f X (coord X ω z + (W X : ℤ) * u) *
    f X ((ω.1 : ℤ) - coord X ω z - (W X : ℤ) * u)

end ShortAP
