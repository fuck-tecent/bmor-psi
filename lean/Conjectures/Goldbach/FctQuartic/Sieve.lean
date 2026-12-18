import Conjectures.Goldbach.FctNear.Proof
import Conjectures.Erdos.Oai14Beal.EdwardsPart01

namespace Quartic.Check
open FctNearCheck OAI.NumberTheory.Beal.Pair

def scale (odd : Bool) : ℕ := if odd then 2 else 1
def term (odd : Bool) (k b : ℕ) : ℕ := if odd then (2*b)^k else 2^(k-2)*b^k

def strip (k len z : ℕ) (a b : Bool) (m : ℕ) : ℕ :=
  let u := if b then (m-z % m) % m else z % m
  let block := (matrix 2 k m a >>> (u*m)) % (1 <<< m)
  copies m (len/m+1) block

def reject (odd : Bool) (k j : ℕ) (a b : Bool) (i : ℕ) : Bool :=
  let x := (i+1) / scale odd
  let y := (i+1)^k
  let z := term odd k j
  let v := if a then z-y else if b then y-z else y+z
  (odd && x.ble j) || x.gcd j != 1 || v.ble 1 ||
    let t := OAI.NumberTheory.Beal.Pair.bisect 2 v 140 0
    (t^2 < v && v < (t+1)^2)

def primes : List ℕ := [64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]

def row (odd : Bool) (k width j : ℕ) (a b : Bool) : Bool :=
  let len := scale odd * width
  let bits := copies (2*scale odd) (width/2+1) (1 <<< (scale odd - 1)) &&& low len
  allBits (reject odd k j a b) 14 0 (sift (strip k len (term odd k j) a b) primes bits)

def block (odd : Bool) (k width start count : ℕ) (a b : Bool) : Bool :=
  (List.range' start count).all fun j => if odd && j % 2 == 0 then true else row odd k width j a b

end Quartic.Check

namespace Quartic.Check

def suite (k w v l : ℕ) : Bool :=
  decide (2^127 < (w+1)^k) && decide (2^119 < (v+1)^k) &&
  decide (2^119 < 2^(k-2)*(l+1)^k) &&
  block true k w 1 w false false && block true k w 1 w false true &&
  block false k v 1 l false false && block false k v 1 l false true &&
  block false k v 1 l true false

end Quartic.Check
