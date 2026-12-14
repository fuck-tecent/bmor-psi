import Mathlib

namespace Sparse

def F (B : Finset ℕ) (a : ZMod 5) (b : ZMod 7) : ℕ :=
  ((B.product B).filter (fun p =>
    (↑(p.1+p.2 : ℕ) : ZMod 5) = a ∧ (↑(p.1+p.2 : ℕ) : ZMod 7) = b)).card

end Sparse
