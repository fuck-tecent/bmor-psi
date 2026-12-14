import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Encoded
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Checks

/-! Strengthening of the four-row certificates in the Checks module of
AlgfPolyPoscoeffEqualDegreeConjecture. Positions are colored by residues
modulo q. Within a color the square test rules out choosing both positions,
regardless of which of the two binary polynomials at each position is used. -/

namespace CapelliSplit.Mid
open PosSplit PosSplit.BitPoly PosSplit.Pack PosSplit.Middle

def word (n a data i : ℕ) := Nat.xor a (makeTFast n (lane data i))

def separate (d x y : ℕ) : Bool :=
  let u := fingerprint x
  let v := fingerprint (Nat.xor x d)
  let w := fingerprint y
  let z := fingerprint (Nat.xor y d)
  !(matchesSq u w || matchesSq u z || matchesSq v w || matchesSq v z)

def testEarlier (n a data q i l : ℕ) : Bool :=
  Nat.rec true (fun j ok =>
    ok && separate (Shift n) (word n a data i)
      (word n a data (Nat.add (Nat.mod i q) (Nat.mul q j)))) l

def testRow (n a data q l : ℕ) : Bool :=
  Nat.rec true (fun i ok => ok && testEarlier n a data q i (Nat.div i q)) l

def verifyColor (n t e : ℕ) (p : Bool) (q : ℕ) (s : Sheet) (r : Row) : Bool :=
  verifyRow n t e p s r && testRow n r.a r.data q r.l

def checkSheet (n q : ℕ) (p : Bool) (s : Sheet) : Bool :=
  0 < q && n < 128 && 20 ≤ n && 1 ≤ s.K && s.K ≤ 15 &&
  s.k + (if p then 1 else 0) ≤ n/2 &&
  24 * 2^(s.k - (s.K+1)) ≤ s.w*(s.K+1) &&
  4*(24*(1+q) + s.w*(n/2)) + s.budget < 24*(s.r₀.l+s.r₁.l+s.r₂.l+s.r₃.l) &&
  separated n s &&
  priceOK s.K s.w s.C s.budget

def Certified (n t e : ℕ) (p : Bool) : Prop :=
  ∃ (s : Sheet) (q : ℕ), checkSheet n q p s = true ∧
    verifyColor n t e p q s s.r₀ = true ∧ verifyColor n t e p q s s.r₁ = true ∧
    verifyColor n t e p q s s.r₂ = true ∧ verifyColor n t e p q s s.r₃ = true

def Ready (n : ℕ) : Prop :=
  ∀ t e : ℕ, t ≤ 1 → e ≤ 1 → ∀ p : Bool, Certified n t e p

end CapelliSplit.Mid
