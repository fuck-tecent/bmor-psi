import Mathlib.Data.Nat.Prime.Basic

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part011. -/
namespace Fermat513.NormCert

def atInt (a : List Int) (x : Int) : Int := a.foldr (fun c t => c + x*t) 0

def plus : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::plus u v

def times : List Int → List Int → List Int
  | [], _ => []
  | a::u, v => plus (v.map (a * ·)) (0 :: times u v)

def reduceOnce (a : List Int) : List Int :=
  plus (a.take 13) ((a.drop 13).map (2 * ·))

def allProd : List (Nat × List Int) → List Int
  | [] => [1]
  | u::us => reduceOnce (times u.2 (allProd us))

def reps (a : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => reduceOnce (times a (reps a k))

def directTrace (a : List Int) (k : Nat) : Int :=
  13 * (reps a k).headD 0

def newtonList (a : List Int) : List Int :=
  let t1 := directTrace a 1
  let t2 := directTrace a 2
  let t3 := directTrace a 3
  let t4 := directTrace a 4
  let t5 := directTrace a 5
  let t6 := directTrace a 6
  let t7 := directTrace a 7
  let t8 := directTrace a 8
  let t9 := directTrace a 9
  let t10 := directTrace a 10
  let t11 := directTrace a 11
  let t12 := directTrace a 12
  let t13 := directTrace a 13
  let e1 := (t1) / 1
  let e2 := (t1*e1 - t2) / 2
  let e3 := (t1*e2 - t2*e1 + t3) / 3
  let e4 := (t1*e3 - t2*e2 + t3*e1 - t4) / 4
  let e5 := (t1*e4 - t2*e3 + t3*e2 - t4*e1 + t5) / 5
  let e6 := (t1*e5 - t2*e4 + t3*e3 - t4*e2 + t5*e1 - t6) / 6
  let e7 := (t1*e6 - t2*e5 + t3*e4 - t4*e3 + t5*e2 - t6*e1 + t7) / 7
  let e8 := (t1*e7 - t2*e6 + t3*e5 - t4*e4 + t5*e3 - t6*e2 + t7*e1 - t8) / 8
  let e9 := (t1*e8 - t2*e7 + t3*e6 - t4*e5 + t5*e4 - t6*e3 + t7*e2 - t8*e1 + t9) / 9
  let e10 := (t1*e9 - t2*e8 + t3*e7 - t4*e6 + t5*e5 - t6*e4 + t7*e3 - t8*e2 + t9*e1 - t10) / 10
  let e11 := (t1*e10 - t2*e9 + t3*e8 - t4*e7 + t5*e6 - t6*e5 + t7*e4 - t8*e3 + t9*e2 - t10*e1 + t11) / 11
  let e12 := (t1*e11 - t2*e10 + t3*e9 - t4*e8 + t5*e7 - t6*e6 + t7*e5 - t8*e4 + t9*e3 - t10*e2 + t11*e1 - t12) / 12
  let e13 := (t1*e12 - t2*e11 + t3*e10 - t4*e9 + t5*e8 - t6*e7 + t7*e6 - t8*e5 + t9*e4 - t10*e3 + t11*e2 - t12*e1 + t13) / 13
  [1,-e1,e2,-e3,e4,-e5,e6,-e7,e8,-e9,e10,-e11,e12,-e13]

def coeff (a : List Int) (i : Nat) : Int := (newtonList a)[i]?.getD 0

def newtonOk (a : List Int) (j : Nat) : Bool :=
  let k := j+1
  (k:Int) * coeff a k +
    ((List.range k).map fun i => coeff a i * directTrace a (k-i)).sum == 0

def validNorm (u : Nat × List Int) : Bool :=
  u.2.length == 13 && 0 < u.1 && (coeff u.2 13).natAbs == u.1 &&
  (List.range 13).all (newtonOk u.2)

def rootCheck (p q : Nat) (us : List (Nat × List Int)) : Bool :=
  let ts := us.filter fun u => u.1 ≤ q
  if p == 2 then
    ts.any fun u => atInt u.2 0 % (p : Int) == 0
  else if (q - 1) % 13 == 0 then
    2 ^ ((q - 1) / 13) % p != 1 ||
    (allProd ts).all (fun c => c % (p : Int) == 0)
  else
    let k := ((List.range 13).find? (fun i => (1+i*(q-1)) % 13 == 0)).getD 0
    let e := (1+k*(q-1))/13
    let r := 2^e % p
    13*e == 1+k*(q-1) && ts.any (fun u => atInt u.2 r % (p : Int) == 0)

def checkPowers (p q : Nat) (us : List (Nat × List Int)) : Nat → Bool
  | 0 => 97564 < q
  | n+1 => 97564 < q || (rootCheck p q us && checkPowers p (q*p) us n)

def compositeRun (k : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => 1 < d && d < k && k % d == 0 && compositeRun (k+1) ds

def rowsOK (lo hi : Nat) : List (Nat × List Nat × List (Nat × List Int)) → Bool
  | [] => lo == hi
  | (p,ds,us)::rs =>
    p == lo && compositeRun (p+1) ds && us.length ≤ 13 && us.all validNorm &&
    checkPowers p p us 17 && rowsOK (p+1+ds.length) hi rs

end Fermat513.NormCert
