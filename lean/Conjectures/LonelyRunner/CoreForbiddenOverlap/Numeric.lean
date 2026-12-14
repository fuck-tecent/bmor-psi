import Conjectures.LonelyRunner.CoreForbiddenOverlap.Data

namespace CoreOverlap

theorem memStep {i a n : ℕ} :
    i ∈ List.range' a n ↔ a ≤ i ∧ i < a + n := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j, hj, he⟩
    omega
  · intro h
    exact ⟨i - a, by omega, by omega⟩

def bump (n : ℕ) : ℕ := n % 20 * (20 - n % 20)

def basic (a b : ℕ) : ℕ :=
  4 * a * b + bump (a + b) - bump (a % 20 + 20 - b % 20)

def scaled (a b : ℕ) : ℕ :=
  let g := a.gcd b
  g * g * basic (a / g) (b / g)

def centre (a c j : ℕ) : ℕ := (a*j + c/2) % c

def lower (a b c j : ℕ) : ℕ :=
  a*b + 20*b*(c/2) - (b*c + 20*b*centre a c j)

def upper (a b c j : ℕ) : ℕ :=
  a*b + 20*b*(c/2) + b*c - 20*b*centre a c j

def cell (a b c j : ℕ) : ℕ :=
  min (2*a*b) (min (upper a b c j) (upper b a c j)) -
    max (lower a b c j) (lower b a c j)

def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

def near (a c j : ℕ) : Bool :=
  let s := 20*centre a c j
  let m := 20*(c/2)
  decide (s < m + (a+c) ∧ m < s + (a+c))

def checkedCell (a b c j : ℕ) :=
  if near a c j && near b c j then cell a b c j else 0

def overlap (a b c : ℕ) : ℕ := sumTo c (checkedCell a b c)

-- The candidate inverse is always verified. Failure falls back to the full sum.
def tryInverse : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ recInv a c => if a ≤ 1 then 1 else c - (c * recInv (c % a) a - 1) / a)

def thinSum (a b c u : ℕ) : ℕ :=
  let r := (a+c-1)/20
  sumTo (2*r+1) (fun i => checkedCell a b c ((u*(c-r+i)) % c))

def quickOverlap (a b c : ℕ) : ℕ :=
  let u := tryInverse 12 a c
  if (a*u) % c = 1 then thinSum a b c u else overlap a b c

def pairs (a b c : ℕ) : ℕ :=
  scaled a b * c + scaled a c * b + scaled b c * a

def minPair (a b c : ℕ) : ℕ :=
  min (scaled a b * c) (min (scaled a c * b) (scaled b c * a))

def twoLargest (a b c : ℕ) : ℕ := pairs a b c - minPair a b c

def maxPair (a b c : ℕ) : ℕ :=
  max (scaled a b * c) (max (scaled a c * b) (scaled b c * a))

def directTest (a b c : ℕ) : Bool :=
  decide (120 * (a*b*c) + 380 * quickOverlap a b c ≤ 19 * pairs a b c) &&
    (decide (a+b = c) ||
      decide (28 * (a*b*c) + 100 * quickOverlap a b c ≤ 5 * twoLargest a b c) ||
      decide ((a,b,c) ∈ exceptions))

def packTest (x y p d w : ℕ) : Bool :=
  let m := min (Nat.gcd x y) 4
  decide (1 < Nat.gcd x y) && decide (m*(28*d) + 5*p ≤ m*(5*w))

def sharedTest (a b c : ℕ) : Bool :=
  let d := a*b*c
  let w := twoLargest a b c
  packTest a b (scaled a b * c) d w ||
    packTest a c (scaled a c * b) d w ||
    packTest b c (scaled b c * a) d w

def squareTest (a b c : ℕ) : Bool :=
  decide (28 * (a*b*c) + 200 * a * b * ((c+19)/20) ≤ 5 * twoLargest a b c)

def slopeCheck (a b c : ℕ) : Bool :=
  let k := (b*tryInverse 12 a c) % c
  let s := (2*k) % c
  decide (c ≤ 85 ∧ (a*k) % c = b ∧ 2 < k ∧ k+2 < c ∧ 2 < s ∧ s+2 < c)

def separateTest (a b c : ℕ) : Bool :=
  decide (28 * (a*b*c) + 200 * a * b * ((c+29)/30) ≤ 5 * twoLargest a b c) &&
    slopeCheck a b c

def fastTest (cop : Bool) (a b c : ℕ) : Bool :=
  decide (120 * (a*b*c) ≤ 19 * twoLargest a b c) &&
    (decide (a+b = c) || decide (28 * (a*b*c) ≤ 5 * maxPair a b c) ||
      (if cop then squareTest a b c || separateTest a b c else sharedTest a b c))

def okTest (cop : Bool) (a b c : ℕ) : Bool :=
  fastTest cop a b c || directTest a b c

def listedTest (t : ℕ × ℕ × ℕ) : Bool :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  decide (0 < a ∧ a < b ∧ b < c ∧ c ≤ 90 ∧ Nat.gcd a b = 1 ∧ a + b ≠ c ∧
    5 * twoLargest a b c < 28 * (a*b*c) + 100 * overlap a b c)

def pairwiseOne (a b c : ℕ) : Bool :=
  decide (Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1)

def safePair (b c : ℕ) : Bool :=
  let v := 4*b*c + basic b c
  let k := kOne (c % 20)*b
  decide (120*(b*c) + 19*k ≤ 19*v ∧
    28*(b*c) + 200*b*((c+19)/20) + 5*k ≤ 5*v)

def boxRow (c : ℕ) : Bool :=
  (List.range' 1 (c - 1)).all fun b =>
    decide (b < 5) || decide (Nat.gcd b c ≠ 1) || safePair b c ||
    (List.range' 1 (b - 1)).all fun a =>
      !pairwiseOne a b c || okTest true a b c

def sortedThree (x y z : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ y then
    if y ≤ z then (x,y,z) else if x ≤ z then (x,z,y) else (z,x,y)
  else
    if x ≤ z then (y,x,z) else if y ≤ z then (y,z,x) else (z,y,x)

def primitive (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let g := Nat.gcd (Nat.gcd a b) c
  (a/g, b/g, c/g)

def oriented : List (ℕ × ℕ) := ratioSeeds ++ ratioSeeds.map Prod.swap

def unpack (p q : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let t := sortedThree (p.1*q.1) (p.2*q.1) (p.1*q.2)
  primitive t.1 t.2.1 t.2.2

def edgeTest (p q : ℕ × ℕ) : Bool :=
  let t := unpack p q
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  decide (b ≤ a) || decide (c ≤ b) || pairwiseOne a b c || okTest false a b c

def tightRatio (p : ℕ × ℕ) : Bool :=
  decide (25 * scaled p.1 p.2 < 84 * p.1 * p.2)

def compatible (p q : ℕ × ℕ) : Bool :=
  decide (p.2*q.1 < p.1*q.2) &&
    (decide (p.1 = q.1 ∨ p.1 = 2*q.1 ∨ 2*p.1 = q.1) || (tightRatio p && tightRatio q))

def edgeRow (i : ℕ) : Bool :=
  let p := oriented[i]?.getD (1,1)
  oriented.all (fun q => !compatible p q || edgeTest p q)

def seedCheck : Bool :=
  (List.range' 1 19).all fun u =>
    (List.range' 1 (375 / u)).all fun v =>
      decide (v ≤ u) || decide (Nat.gcd u v ≠ 1) ||
        decide (56*u*v ≤ 15 * basic u v) || decide ((u,v) ∈ ratioSeeds)

def residuesCheck : Bool :=
  (List.range 20).all fun r =>
    (List.range' 1 20).all (fun u =>
      decide (bump (u % 20 + 20 - r) ≤ bump (u + r) + kOne r * u)) &&
    (List.range' 5 20).all (fun u =>
      decide (bump (u % 20 + 20 - r) ≤ bump (u + r) + kFive r * u)) &&
    decide (5 * (kOne r + kFive r) + 200 * ((120+r+19)/20) ≤ 12 * (120+r)) &&
    decide (120 * (120+r) + 19 * (kOne r + kFive r) ≤ 19 * (8 * (120+r)))

end CoreOverlap
