import Mathlib.Data.Fin.Basic

/- The low 443 bytes encode the positions on the circle. Multiplication
   modulo 256^443 - 1 performs cyclic convolution. -/
namespace Grid443

def period : Nat := 2^3544
def bits : Nat := period-1
def ones : Nat := bits/255
def high : Nat := ones*128
def kernel (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => kernel b k + (1 <<< (8*(k*b % 443)))

def hits (x b : Nat) := Nat.mod (Nat.mul x (kernel (443-b) 43)) bits

def probe (x m n : Nat) :=
  bif Nat.beq (Nat.land (Nat.add x (Nat.mul ones (Nat.sub 128 (Nat.add m n)))) high) high then Nat.add m n else m

-- A successful probe raises a simultaneous lower bound for every byte.
def low (x b : Nat) :=
  let y := hits x b
  let v := probe y 0 8
  let w := probe y v 4
  let z := probe y w 2
  probe y z 1

-- For starts t through t+w-1, keep only their common interval.
def cell (b t w : Nat) :=
  Nat.mod (Nat.shiftLeft (kernel b (44-w)) (8*((t+w-1)*b % 443))) bits

def bonus (x : Nat) :=
  low x 384 + low x 197 + low x 266 + low x 111 + low x 37 + low x 148 + low x 1

def core (a b c u v w : Nat) :=
  Nat.lor (Nat.lor (Nat.lor (kernel 282 43) (cell 409 a u)) (cell 417 b v)) (cell 190 c w)

-- A split halves exactly one side, cycling through the coordinates.
def width (n k : Nat) := 2 ^ ((n+k)/4)

def fits (n a b c d : Nat) :=
  let u := width n 0
  let v := width n 1
  let w := width n 2
  let z := width n 3
  let x := Nat.lor (core a b c u v w) (cell 360 d z)
  Nat.ble (Nat.mod x 255) (145 - (u+v+w+z) + bonus x)

def tree : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,c,d => fits 0 a b c d
  | m+1, a,b,c,d => fits (m+1) a b c d ||
      (tree m a b c d && tree m
        (a + (width (m+1) 0 - width m 0))
        (b + (width (m+1) 1 - width m 1))
        (c + (width (m+1) 2 - width m 2))
        (d + (width (m+1) 3 - width m 3)))

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | m+1 => every f m && f m

-- Stop after four rows if possible. Otherwise subdivide the fifth row.
def stage (a b c : Nat) :=
  let x := core a b c 8 8 8
  Nat.ble (Nat.mod x 255) (77 + low x 360 + bonus x) ||
    every (fun j => tree 13 a b c (16*j)) 28

def sectionOK (a b : Nat) := every (fun j => every (fun k =>
  stage (8*a) (8*(7*b+j)) (8*k)) 56) 7

end Grid443
