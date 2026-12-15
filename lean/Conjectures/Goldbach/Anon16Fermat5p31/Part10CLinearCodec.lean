/- Adapted from quietsmile’s Anon16Fermat5p29.Part7CCodec. -/
namespace Fermat531.CLinear

def base : Nat := 2^72
def modulus : Nat := base^31 - 2

def spread (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u % a + base * spread a n (u/a)

def series (p r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c * base^n + series p r n (c*r % p)

def offset (a : Nat) : Nat := a * ((base^31-1)/(base-1))

def line (p r c a d u v : Nat) : Bool :=
  let z := spread (2*a) 31 u
  let w := spread (2*d) 31 v
  let y := series p r 31 c
  let j := offset a
  let k := p * offset d
  (z*(y+p*w) + j*k) % modulus == (p + j*(y+p*w) + z*k) % modulus

/-- The first 47 codes give small radii exactly. The other 17
codes give powers of two for the less frequent large coefficients. -/
def scale (code : Nat) := if code < 47 then code+1 else 2^(code-47)

/-- After the leading residue c the record contains two radix codes,
then the 31 centered digits of the generator and of the quotient.
The cofactor digits modulo p are recovered from the geometric sum. -/
def row (p r t : Nat) : Bool :=
  let c := t % p
  let a := scale ((t / p) % 64)
  let d := scale ((t / p / 64) % 64)
  let u := t / p / 64 / 64
  r^31 % p == 2 && c != 0 && line p r c a d (u % ((2*a)^31)) (u/((2*a)^31))

end Fermat531.CLinear

namespace Fermat531.CLinear

def ascending (p lo : Nat) : List Nat → Bool
  | [] => true
  | t::ts => lo < t % p && row p (t % p) (t / p) && ascending p (t % p) ts

def valid (p : Nat) (ts : List Nat) : Bool :=
  match ts with
  | [] => p == 31 || ((p-1) % 31 == 0 && 2^((p-1)/31) % p != 1)
  | [d] => (1 < d && d < p && p % d == 0) ||
      ((p-1) % 31 != 0 && row p (d % p) (d / p))
  | _ => ts.length == 31 && ascending p 0 ts

def Good (l h : Nat) : Prop :=
  ∀ p, l ≤ p → p < h → p % 2 = 1 → ∃ ts, valid p ts = true

theorem join {l m h : Nat} (h₁ : Good l m) (h₂ : Good m h) : Good l h := by
  intro p hp hq ho
  by_cases e : p < m
  · exact h₁ p hp e ho
  · exact h₂ p (Nat.le_of_not_gt e) hq ho

/-- Small factors are recovered without storing them on the tape.
Each divisor, including those computed here, is checked by valid. -/
def trial (p : Nat) : Nat :=
  if p ≤ 19 then 0
  else if p % 3 == 0 then 3
  else if p % 5 == 0 then 5
  else if p % 7 == 0 then 7
  else if p % 11 == 0 then 11
  else if p % 13 == 0 then 13
  else if p % 17 == 0 then 17
  else if p % 19 == 0 then 19
  else 0

/-- One base-708 digit per remaining odd integer. Nonzero digits are trial divisors.
A zero digit consumes a list of records, empty for a power-test exclusion.
Neither the completeness of a prime sieve nor any primality oracle is assumed. -/
def unpack (d : Nat) (s : List (List Nat)) :=
  if d = 0 then s.headD [] else [d]

def verify : Nat → Nat → Nat → List (List Nat) → Bool
  | 0, _, _, _ => true
  | n+1, p, tape, s =>
    let d := if trial p = 0 then tape % 708 else trial p
    valid p (unpack d s) &&
      verify n (p+2) (if trial p = 0 then tape/708 else tape) (if d = 0 then s.tail else s)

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

end Fermat531.CLinear
