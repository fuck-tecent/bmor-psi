import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Low

/-! Triple coverage of the low bits. The binary permutations, the lift
test, and the gap encoding are those of the Tiny and Slab modules of
AlgfPolyPoscoeffEqualDegreeConjecture. Each line here also certifies
mutual square incompatibility. -/

namespace CapelliSplit.Low
open Polynomial PosSplit PosSplit.Tiny PosSplit.Slab PosSplit.BitPoly

def apart (n t p q : ℕ) : Bool :=
  !(matchesSq (fingerprint (code n t p)) (fingerprint (code n t q)))

def exclusive (n t : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => ps.all (apart n t p) && exclusive n t ps

def three (b T : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | p :: ps =>
    let v := three b T ps
    let u := perm b p T
    (Nat.lor v.1 u, Nat.lor v.2.1 (Nat.land v.1 u), Nat.lor v.2.2 (Nat.land v.2.1 u))

def goodLine (n s t T u : ℕ) : Bool :=
  let ps := shifts s 64 0 u
  (ps.all fun p => p < 2^s && check n (code n (t <<< s) p)) &&
    exclusive n (t <<< s) ps &&
    ((three (s+2) T ps).2.2 == 2^(2^(s+2)) - 1)

def goodLines (n s T : ℕ) : ℕ → List ℕ → Bool
  | t, [] => t == 2^(n-1-s)
  | t, u::us => goodLine n s t T u && goodLines n s T (t+1) us

def tripleCheck (n s : ℕ) (data : List ℕ) : Bool :=
  goodLines n s (tab n s) 0 data

end CapelliSplit.Low
