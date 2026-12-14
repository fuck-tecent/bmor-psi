import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

noncomputable section
namespace PreGcd
open Finset
open scoped Classical

def siftFactor {α : Type} (b : ℕ → α → Prop) (g : ℕ → ℝ) (p : ℕ) (x : α) : ℝ :=
  if b p x then -1 else g p / (1-g p)

end PreGcd
