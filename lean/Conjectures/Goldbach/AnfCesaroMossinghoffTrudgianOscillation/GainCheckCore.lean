import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainBasic

/-!
## Integer arithmetic for the gain certificate

Use the common denominator `H = 15! * D^15`, where `D = 2^40`.
Store the positive and negative terms separately. In the sine polynomial
the odd powers use the positive and negative parts of the phase difference.
The remainder term has positive sign for both signs of that difference.
-/

namespace CesOsc

namespace GainNat

def D : ℕ := 2 ^ 40
def H : ℕ := 1307674368000 * D ^ 15
def E : ℕ := 1307674368000 * (2 ^ 38) ^ 15

def cosPos (d : ℕ) : ℕ :=
  H + 54486432000 * d ^ 4 * D ^ 11 + 32432400 * d ^ 8 * D ^ 7 + 2730 * d ^ 12 * D ^ 3

def cosNeg (d : ℕ) : ℕ :=
  653837184000 * d ^ 2 * D ^ 13 + 1816214400 * d ^ 6 * D ^ 9 +
    360360 * d ^ 10 * D ^ 5 + 15 * d ^ 14 * D

def sinPart (p m : ℕ) : ℕ :=
  1307674368000 * p * D ^ 14 + 217945728000 * m ^ 3 * D ^ 12 +
    10897286400 * p ^ 5 * D ^ 10 + 259459200 * m ^ 7 * D ^ 8 +
    3603600 * p ^ 9 * D ^ 6 + 32760 * m ^ 11 * D ^ 4 + 210 * p ^ 13 * D ^ 2

def test (X L cp cm sp sm : ℕ) : Bool :=
  let a := 4 * X ^ 2 + D ^ 2
  let b := 4 * X ^ 2 + 9 * D ^ 2
  let e := 4 * D ^ 2 * 10 ^ 12
  let pos := H * b + 4 * X ^ 2 * cp + 3 * D ^ 2 * (cm + E) + 8 * X * D * sm
  let neg := 3 * D ^ 2 * cp + 4 * X ^ 2 * (cm + E) + 8 * X * D * (sp + E)
  decide ((L + 100) * H * a * b + e * neg ≤ e * pos)

end GainNat

open GainNat

def gainCheck (X R L : ℕ) : Bool :=
  let p := R - 4 * GainNat.D
  let m := 4 * GainNat.D - R
  let d := p + m
  test X L (cosPos d) (cosNeg d) (sinPart p m + d ^ 15) (sinPart m p)

end CesOsc
