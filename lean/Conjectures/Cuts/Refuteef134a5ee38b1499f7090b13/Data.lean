import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Sums
namespace Rev23

def mask : Nat := ((1 <<< (17 * 123362)) - 1) / (2 ^ 17 - 1)

def pc (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun j total => total + (((x >>> j) &&& mask) % (2 ^ 17 - 1))) 17

def P := X &&& (Y >>> 138) &&& ((1 <<< 2097152) - 4)

def A (i : Nat) := if i = 0 then P else P &&& (X >>> (3*i))

def B (j : Nat) := if j = 0 then P else P &&& (Y >>> (3*(46-j)))

def tab (i j : Nat) := (code >>> (17*(i*47+j))) &&& 131071

def rep (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => let a := rep m k; a ||| (a <<< (m * 2^k))

def slice (m c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if (2*j+1) % m < c then
      slice m c j ||| (rep m 19 <<< j)
    else slice m c j

def U (m c : Nat) := P &&& slice m c m

def batch (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => batch f i && f i

def rowOK (i : Nat) := batch (fun j => decide (tab i j = pc (A i &&& B j))) 47

def delta (M a b z : Nat) : Int := (M : Int)*z-(a : Int)*b
def test (m c i j : Nat) : Bool :=
  let s := tab 0 0
  let a := tab i 0
  let b := tab 0 j
  let z := tab i j
  let t := delta s a b z
  if t ≤ 0 then true else
  let l := pc (U m c)
  let x := pc (U m c &&& A i)
  let y := pc (U m c &&& B j)
  if delta s l a x * delta s l b y ≤ (l : Int)*(s-l : Nat)*t then true else
  let h := pc (U m c &&& A i &&& B j)
  decide (0 ≤ delta l x y h ∨ 0 ≤ delta (s-l) (a-x) (b-y) (z-h))

def check (m c : Nat) :=
  batch (fun i => batch (fun j => test m c (i+1) (j+1)) 46) 46
end Rev23
