import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Cut
namespace Twenty.Cut
noncomputable section
def start (b : Cut) (t : ℝ) := ⌊Real.exp ((2+b.d/8)*(t:ℝ)^100)⌋₊
def stop (b : Cut) (t : ℝ) := ⌊Real.exp ((2+b.d/4)*(t:ℝ)^100)⌋₊
end
end Twenty.Cut
