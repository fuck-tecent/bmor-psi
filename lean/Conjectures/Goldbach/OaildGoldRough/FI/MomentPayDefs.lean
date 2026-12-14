import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MomentPayDefs.lean, Apache-2.0. -/

/-!
# The square with the requested Goldbach shift

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part 015
(Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
namespace FIGold

def momentP (s : Bool) (H L R e : ℕ) :=
  (r5PhysP s H R e).filter (fun r => Nat.Coprime L r.1 ∧ Nat.Coprime L r.2)

def momentSquare (s : Bool) (H L N R e F B : ℕ) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5PhysU s N R e) (r5MS N)) (momentP s H L R e) ξ
    (fun v => r5Weight N v.2)

end FIGold
