import Conjectures.Goldbach.Anon16Fermat5p37.Part10Codec

/- Adapted from the verified Anon16Fermat5p29.Part7CHighCheck. -/
namespace Fermat537.CPack
structure HighRow where
  degree : Nat
  coeff : Nat
  gen : Nat
  cofac : Nat
  quot : Nat
  weight : Nat

def radius : Nat := 2^40

def word (u : Nat) := spread (2*radius) 37 u + modulus - offset radius

def monicWord (d u : Nat) :=
  base^d + spread 1024 d u + modulus - 512*((base^d-1)/(base-1))

def HighRow.ok (p f : Nat) (r : HighRow) : Bool :=
  0 < r.degree && r.degree ≤ f &&
  word r.gen * word r.cofac % modulus == p % modulus &&
  monicWord r.degree r.coeff * word r.cofac % modulus == p*word r.quot % modulus

def dot : List HighRow → Nat
  | [] => 0
  | r::rs => word r.weight * word r.cofac + dot rs

def HasRows (p f : Nat) : Prop :=
  ∃ (rs : List HighRow) (u : Nat),
    (rs.length ≤ 19 && rs.all (HighRow.ok p f) &&
      dot rs % modulus == (1 + p*word u) % modulus) = true

end Fermat537.CPack

