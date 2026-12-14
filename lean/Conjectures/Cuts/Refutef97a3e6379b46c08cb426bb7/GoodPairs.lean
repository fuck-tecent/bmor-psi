import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

noncomputable section
namespace PreGcd
open Finset

def goodPairs (X W t : ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 1 X)).filter fun z =>
    z.1 ≠ z.2 ∧ pairOK X W t 1 z.1 ∧ pairOK X W t 1 z.2

end PreGcd
