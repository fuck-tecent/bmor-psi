/- Arithmetic checker adapted from the local Part5C3Numeric builder.
   Here γ^5 = -2*(T+2) and short elements may have norm up to q²−1. -/
namespace Fermat75.DescentD4.Cert

def base : Nat := 1684996666696914987166688442938726917102321526408785780068975640576
def M : Nat := 4784065733063810973581885157618788676291241975216665977767007373651589571497785813649032328164486550606608549968626165413187290332466973500315349404007640879625285041799513137269759575001906387353599
def rel (a b c d e w : Nat) : Nat :=
  (a^5 + e^5*w^4 + w^3*(d^5+5*(b*d^2*e^2+c^2*d*e^2) + (M-5)*(a*d*e^3+b*c*e^3+c*d^3*e)) +
    w^2*(c^5+5*(a^2*c*e^2+a^2*d^2*e+a*b^2*e^2+a*c^2*d^2+b^2*c^2*e+b^2*c*d^2) + (M-5)*(a*b*c*d*e+a*b*d^3+a*c^3*e+b^3*d*e+b*c^3*d)) +
    w*(b^5+5*(a^2*b^2*d+a^2*b*c^2)+ (M-5)*(a^3*b*e+a^3*c*d+a*b^3*c))) % M

def width (z : Nat) := z % 8
def digit (z i : Nat) : Nat :=
  let m := width z
  let k := 2*m+1
  z / 8 / k^i % k + M - m

def triple (z i t : Nat) : Nat :=
  (digit z i+t*(digit z (i+1)+t*digit z (i+2))) % M

def compound (z t : Nat) : Nat :=
  rel (triple z 0 t) (triple z 3 t) (triple z 6 t) (triple z 9 t)
    (triple z 12 t) ((M-2)*(t+2) % M)

def check (z : Nat) := (compound z base * compound z (base^2-2) * compound z (M+1-base-base^2)) % M

def small (q z : Nat) : Bool :=
  let n := check z
  n != 0 && (n ≤ q || M ≤ n + q)

structure Vec where
  a : Nat
  b : Nat
  c : Nat

def plus (x y : Vec) : Vec := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩

def reduce (p : Nat) (x : Vec) : Vec := ⟨x.a % p,x.b % p,x.c % p⟩

def mul (p : Nat) (x y : Vec) : Vec :=
  let u := x.b*y.c+x.c*y.b
  let v := x.c*y.c
  ⟨x.a*y.a+u+(p-1)*v,x.a*y.b+x.b*y.a+2*u+(p-1)*v,
    x.a*y.c+x.b*y.b+x.c*y.a+(p-1)*u+3*v⟩

def prod (p : Nat) (x y : Vec) := reduce p (mul p x y)

def one : Vec := ⟨1,0,0⟩

def wp (p : Nat) : Vec :=
  if p == 7 then ⟨6,0,0⟩
  else ⟨4*(p-1),2*(p-1),0⟩

def binary (p : Nat) : Nat → Nat → Vec
  | 0, _ => one
  | k+1, n =>
    let z := binary p k (n/2)
    let y := prod p z z
    if n % 2 == 0 then y else prod p y (wp p)

def raw (z i : Nat) : Nat :=
  z / 8 / (2*width z+1)^i % (2*width z+1)

def coeff (p z i : Nat) : Vec :=
  let d := (p-1)*width z
  let a := raw z i+d
  let b := raw z (i+1)+d
  let c := raw z (i+2)+d
  if p == 7 then ⟨a+2*b+4*c,0,0⟩ else ⟨a,b,c⟩

def zero (p : Nat) (v : Vec) : Bool :=
  v.a % p == 0 && v.b % p == 0 && v.c % p == 0

def atRoot (p : Nat) (r : Vec) (z : Nat) : Vec :=
  plus (coeff p z 0) (mul p r (plus (coeff p z 3) (mul p r (plus (coeff p z 6)
    (mul p r (plus (coeff p z 9) (mul p r (coeff p z 12))))))))

def evalList (p : Nat) (r : Vec) : List Nat → Vec
  | [] => one
  | z::zs => prod p (atRoot p r z) (evalList p r zs)

structure Five where
  a : Vec
  b : Vec
  c : Vec
  d : Vec
  e : Vec

def combine (p : Nat) (x y : Five) : Five :=
  let m := mul p
  let w := wp p
  ⟨reduce p (plus (m x.a y.a) (m w (plus (m x.b y.e) (plus (m x.c y.d) (plus (m x.d y.c) (m x.e y.b)))))),
   reduce p (plus (plus (m x.a y.b) (m x.b y.a)) (m w (plus (m x.c y.e) (plus (m x.d y.d) (m x.e y.c))))),
   reduce p (plus (plus (m x.a y.c) (plus (m x.b y.b) (m x.c y.a))) (m w (plus (m x.d y.e) (m x.e y.d)))),
   reduce p (plus (plus (m x.a y.d) (plus (m x.b y.c) (plus (m x.c y.b) (m x.d y.a)))) (m w (m x.e y.e))),
   reduce p (plus (m x.a y.e) (plus (m x.b y.d) (plus (m x.c y.c) (plus (m x.d y.b) (m x.e y.a)))))⟩

def vect (p z : Nat) : Five :=
  ⟨coeff p z 0,coeff p z 3,coeff p z 6,coeff p z 9,coeff p z 12⟩

def geo (p : Nat) (r : Vec) : Vec :=
  plus one (mul p r (plus one (mul p r (plus one (mul p r (plus one r))))))

def evalFive (p : Nat) (r : Vec) : List Nat → Five
  | [] => ⟨geo p r,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | z::zs => combine p (vect p z) (evalFive p r zs)

def row (q p : Nat) (zs : List Nat) : Bool :=
  zs.all (small (q^2-1)) &&
  if (q-1) % 5 == 0 then
    let a := evalFive p (binary p 21 ((q-1)/5)) zs
    zero p a.a && zero p a.b && zero p a.c && zero p a.d && zero p a.e
  else
    let k := (4*(q-1)^3) % 5
    let e := (1+k*(q-1))/5
    5*e == 1+k*(q-1) && zero p (evalList p (binary p 21 e) zs)

def candidate (i : Nat) :=
  if i < 7 then 7^(i+1) else (i-7)/2*7+6+2*((i-7) % 2)

/-- Skip the most common small factors before reading another certificate digit.
Every divisor, including those decoded here, is checked by gaps. -/
def trial (n : Nat) : Nat :=
  if Nat.mod n 2 == 0 then 2 else
  if Nat.mod n 3 == 0 then 3 else
  if Nat.mod n 5 == 0 then 5 else
  if Nat.mod n 11 == 0 then 11 else
  if Nat.mod n 13 == 0 then 13 else
  if Nat.mod n 17 == 0 then 17 else
  if Nat.mod n 19 == 0 then 19 else
  if Nat.mod n 23 == 0 then 23 else
  if Nat.mod n 29 == 0 then 29 else
  if Nat.mod n 31 == 0 then 31 else
  0

def gaps (i : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, d =>
    let n := candidate i
    let a := if trial n == 0 then Nat.mod d 2048 else trial n
    n % a == 0 && a != 1 && a^15 % n != 0 && gaps (i+1) k (if trial n == 0 then d/2048 else d)

def rows (i j : Nat) : List (Nat × List Nat) → Bool
  | [] => j ≤ i
  | (d,zs)::ts =>
    let k := d % 1024
    let q := candidate (i+k)
    let v := d/1024 % 32
    let p := if v == 0 then q else d/32768 % 2048
    gaps i k (if v == 0 then d/32768 else d/67108864) && (j ≤ i+k ||
      ((v == 0 || p^v == q) && row q p zs && rows (i+k+1) j ts))

def Verified (i j : Nat) : Prop := ∃ ts, rows i j ts = true

def Joined (i j : Nat) : Prop :=
  ∀ P : Nat → Nat → Prop, (∀ {a b}, Verified a b → P a b) →
    (∀ {a b c}, P a b → P b c → P a c) → P i j

end Fermat75.DescentD4.Cert
