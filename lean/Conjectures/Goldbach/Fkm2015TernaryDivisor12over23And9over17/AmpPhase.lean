import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-! The three additive characters in the completed product frequency. -/

noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau

variable {p c d : ℕ} [NeZero p] [NeZero c] [NeZero d]

def tone (t : ZMod p) (x : ZMod c) (y : ZMod d) (w : ℕ) : ℂ :=
  phase (t * (w : ZMod p)) * phase (-(x * (w : ZMod c))) * phase (y * (w : ZMod d))

def massTone (t : ZMod p) (x : ZMod c) (y : ZMod d) (A : ℕ) : ℝ :=
  ‖∑ w ∈ Icc 1 A, tone t x y w‖

end Dwork.FKM
