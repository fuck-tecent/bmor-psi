import Conjectures.Goldbach.R32S0LeFour.Word00
import Conjectures.Goldbach.R32S0LeFour.Word01
import Conjectures.Goldbach.R32S0LeFour.Word02
import Conjectures.Goldbach.R32S0LeFour.Word03
import Conjectures.Goldbach.R32S0LeFour.Word04
import Conjectures.Goldbach.R32S0LeFour.Word05
import Conjectures.Goldbach.R32S0LeFour.Word06
import Conjectures.Goldbach.R32S0LeFour.Word07
import Conjectures.Goldbach.R32S0LeFour.Word08
import Conjectures.Goldbach.R32S0LeFour.Word09
import Conjectures.Goldbach.R32S0LeFour.Word10
import Conjectures.Goldbach.R32S0LeFour.Word11
import Conjectures.Goldbach.R32S0LeFour.Word12
import Conjectures.Goldbach.R32S0LeFour.Word13
import Conjectures.Goldbach.R32S0LeFour.Word14
import Conjectures.Goldbach.R32S0LeFour.Word15
import Conjectures.Goldbach.R32S0LeFour.Word16
import Conjectures.Goldbach.R32S0LeFour.Word17
import Conjectures.Goldbach.R32S0LeFour.Word18
import Conjectures.Goldbach.R32S0LeFour.Word19
import Conjectures.Goldbach.R32S0LeFour.Word20

namespace FourPrime.Raw

def fromWords : List Nat → Nat
  | [] => 0
  | x :: xs => x + (fromWords xs <<< 16384)

def spreadData : Nat := fromWords (spr0 ++ spr1 ++ spr2 ++ spr3 ++ spr4 ++ spr5 ++ spr6 ++ spr7 ++ spr8 ++ spr9 ++ spr10 ++ spr11 ++ spr12 ++ spr13 ++ spr14 ++ spr15 ++ spr16 ++ spr17)

def primeData : Nat := fromWords (pm0 ++ pm1 ++ pm2)

def shifts (bits : Nat) : List Nat → Nat
 | [] => 0
 | a :: xs => (bits >>> a) ||| shifts bits xs

def lowMask (w : Nat) : Nat := (1 <<< w)-1

def offsets : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, x, code =>
    let y := x + 3 * (code % 16384)
    y :: offsets k y (code / 16384)

def decode (lo code : Nat) : List Nat :=
  offsets (code % 64) ((lo-4)/2 % 3) (code / 64)

def primes (lo : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap fun a =>
    let p := lo - (2*a+3)
    [p, p+4, p+10]

def fastRow (s M d width lo code : Nat) : Bool :=
  let xs := decode lo code
  let ps := primes lo xs
  ps.all (fun p => decide (2 ≤ p ∧ p < (d+1)^2)) &&
    decide (Nat.gcd ps.prod M = 1) &&
    decide ((shifts s xs &&& lowMask width) = lowMask width)

def fastTest (s M d width : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, r :: rs => fastRow s M d width lo r && fastTest s M d width (lo+2*width) rs

def RangeOK (lo hi : Nat) : Prop :=
  ∀ P : Nat → Prop,
    (∀ a : Nat, ∀ xs : List Nat,
      fastTest spreadData primeData 790571 8126464 a xs = true →
      a % 2 = 0 → ∀ e : Nat, a ≤ e → e < a+16252928*xs.length → P e) →
    ∀ e : Nat, lo ≤ e → e < hi → P e

theorem join {a b c : Nat} (h : RangeOK a b) (g : RangeOK b c) : RangeOK a c := by
  intro P k e hl hu
  rcases Nat.lt_or_ge e b with u | l
  · exact h P k e hl u
  · exact g P k e l hu

theorem checked {a b : Nat} (xs : List Nat)
    (h : fastTest spreadData primeData 790571 8126464 a xs = true)
    (ha : a % 2 = 0) (hb : a+16252928*xs.length = b) : RangeOK a b := by
  subst b
  intro P k
  exact k a xs h ha

end FourPrime.Raw
