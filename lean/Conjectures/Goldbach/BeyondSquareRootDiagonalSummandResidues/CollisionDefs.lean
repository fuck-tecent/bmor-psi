import Mathlib

/- Adapted from the GreenTao formalization,
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   by bebr2, 3d66228a124229649a7c69a2420d669724ac1ba8. -/

namespace GBDiag
open Finset

/-- Indices whose modulus involves the prime under consideration. -/
def blk7_Sp {σ : Type*} [Fintype σ] (p : ℕ) (f : σ → ℕ × ℕ) : Finset σ :=
  univ.filter (fun s => p ∣ Nat.lcm (f s).1 (f s).2)

end GBDiag
