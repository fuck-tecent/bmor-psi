import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
## Integer computation of the negative imaginary exponential

Evaluate the cosine Taylor polynomial in Horner form after dividing the
argument by 2^64.  We store the nonnegative quantity 1 − cos rather than
cos itself.  Its double-angle map is x ↦ 2x(2 − x), preserving [0,2].
Consequently all evaluations, including signed results, use only natural
number primitives.  A second shifted cosine gives the negative sine.
The precision-dependent Taylor length below works on [0, 2^16].
-/

namespace CesOsc.Fixed

def cosDen (j : ℕ) : ℕ := (2 * j + 1) * (2 * j + 2)

def cosStep (k s t j p : ℕ) : ℕ :=
  Nat.div (Nat.shiftRight (Nat.mul t (Nat.sub s p)) k) (cosDen j)

def cosHorner (k s t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => cosStep k s t j (cosHorner k s t n (Nat.succ j))

def cosDouble (k s z : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mul (Nat.mul 2 z) (Nat.sub (Nat.add s s) z)) k

def cosIter (k s z : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) z (fun _ w => cosDouble k s w) n

def cosSquare (k x : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mul x x) (Nat.add k 128)

def cosInitial (k x : ℕ) : ℕ :=
  cosHorner k (S k) (cosSquare k x) (Nat.succ (Nat.div k 96)) 0

/-- Biased fixed-point approximation to cos(x / 2^k), with bias 2^k. -/
def cosNat (k x : ℕ) : ℕ :=
  let s := S k
  Nat.sub (Nat.add s s) (cosIter k s (cosInitial k x) 64)

/-- Biased fixed-point approximation to exp(−i x / 2^k).
Here h represents π / 2 at the same precision. -/
def phNeg (k h x : ℕ) : Pair :=
  (cosNat k x, cosNat k (Nat.add x h))

end CesOsc.Fixed
