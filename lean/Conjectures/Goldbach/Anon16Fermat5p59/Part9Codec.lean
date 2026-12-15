/- Checker adapted from Anon16Fermat5p43.CCodec and the exponent-29 Parts
   7CCodec and 7CHighCheck. The degree-59 tables use 41-bit signed words
   for each coefficient in the certificate above 353. -/
namespace Fermat559.CPack

def base : Nat := 2^232
def modulus : Nat := base^59 - 2

def spread (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u % a + base * spread a n (u/a)

def series (p r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c * base^n + series p r n (c*r % p)

def offset (a : Nat) : Nat := a * ((base^59-1)/(base-1))

def line (p r c a d u v : Nat) : Bool :=
  let z := spread (2*a) 59 u
  let w := spread (2*d) 59 v
  let y := series p r 59 c
  let j := offset a
  let k := p * offset d
  (z*(y+p*w) + j*k) % modulus == (p + j*(y+p*w) + z*k) % modulus

/-- The first 32 codes give small radii exactly. The other 96
codes give powers of two for the less frequent large coefficients. -/
def scale (code : Nat) := if code < 32 then code+1 else 2^(code-32)

/-- After the leading residue c the record contains two radix codes,
then the 59 centered digits of the generator and of the quotient.
The cofactor digits modulo p are recovered from the geometric sum. -/
def row (p r t : Nat) : Bool :=
  let c := t % p
  let a := scale ((t / p) % 128)
  let d := scale ((t / p / 128) % 128)
  let u := t / p / 128 / 128
  r^59 % p == 2 && c != 0 && line p r c a d (u % ((2*a)^59)) (u/((2*a)^59))

end Fermat559.CPack

namespace Fermat559.CPack

def ascending (p lo : Nat) : List Nat → Bool
  | [] => true
  | t::ts => lo < t % p && row p (t % p) (t / p) && ascending p (t % p) ts

def valid (p : Nat) (ts : List Nat) : Bool :=
  match ts with
  | [] => p == 59 || ((p-1) % 59 == 0 && 2^((p-1)/59) % p != 1)
  | [d] => (1 < d && d < p && p % d == 0) ||
      ((p-1) % 59 != 0 && row p (d % p) (d / p))
  | _ => ts.length == 59 && ascending p 0 ts

def Good (l h : Nat) : Prop :=
  ∀ p, l ≤ p → p < h → p % 2 = 1 → ∃ ts, valid p ts = true

theorem join {l m h : Nat} (h₁ : Good l m) (h₂ : Good m h) : Good l h := by
  intro p hp hq ho
  by_cases e : p < m
  · exact h₁ p hp e ho
  · exact h₂ p (Nat.le_of_not_gt e) hq ho

/-- One base-708 digit per odd integer. Nonzero digits are trial divisors.
A zero digit consumes a list of records, empty for a power-test exclusion.
Neither the completeness of a prime sieve nor any primality oracle is assumed. -/
def unpack (d : Nat) (s : List (List Nat)) :=
  if d = 0 then s.headD [] else [d]

def verify : Nat → Nat → Nat → List (List Nat) → Bool
  | 0, _, _, _ => true
  | n+1, p, tape, s =>
    let d := tape % 708
    valid p (unpack d s) &&
      verify n (p+2) (tape/708) (if d = 0 then s.tail else s)

theorem batch {l h : Nat} (n tape : Nat) (s : List (List Nat))
    (ok : (l % 2 == 1 && h == l+2*n && verify n l tape s) = true) : Good l h := by
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  induction n generalizing l tape s with
  | zero => intro p hp hq; omega
  | succ n ih =>
    simp only [verify,Bool.and_eq_true] at ok
    intro p hp hq ho
    by_cases e : p = l
    · exact ⟨_,e.symm ▸ ok.2.1⟩
    exact ih (l:=l+2) _ _ ⟨⟨by omega,by omega⟩,ok.2.2⟩ p (by omega) hq ho

end Fermat559.CPack

namespace Fermat559.CPack
structure HighRow where
  degree : Nat
  coeff : Nat
  gen : Nat
  cofac : Nat
  quot : Nat
  weight : Nat

def radius : Nat := 2^40

def word (u : Nat) := spread (2*radius) 59 u + modulus - offset radius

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
    (rs.length ≤ 30 && rs.all (HighRow.ok p f) &&
      dot rs % modulus == (1 + p*word u) % modulus) = true

end Fermat559.CPack
