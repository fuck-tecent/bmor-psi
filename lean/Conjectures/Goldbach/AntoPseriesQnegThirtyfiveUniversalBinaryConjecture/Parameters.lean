import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Signed

/-! The first eleven bands carry labels. The last band extends a unit
past the slice so the knots are all on the same translated even grid.
The extension cannot meet a slice with another factor of size at least 3. -/
namespace Disc35
namespace Grid

def left (i : ℕ) : ℕ :=
  if i < 12 then 3 + 2*i else if i = 12 then 37 else 55

def width (i : ℕ) : ℕ :=
  if i < 11 then 1 else if i = 11 then 6 else if i = 12 then 9 else 5

def right (i : ℕ) := left i + 2*width i

def digit (i : ℕ) (odd : Bool) := 2*i + odd.toNat + 1

def bottom (p : List ℕ) := (p.map left).sum
def top (p : List ℕ) := (p.map right).sum

def decodeAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, a => if a = 0 then [] else a % 32 :: decodeAux n (a/32)

def decode := decodeAux 5
def forget (a : ℕ) := (a-1)/2

def stab : List ℕ → ℕ
  | [] => 1
  | a::p => (p.count a + 1)*stab p

def denom (a : List ℕ) := 2^a.length * stab a

theorem left_pos (i : ℕ) : 0 < left i := by unfold left; split_ifs <;> omega
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; split_ifs <;> omega

end Grid
open Grid

theorem grid64_spec :
    (List.range 14).map left = [3,5,7,9,11,13,15,17,19,21,23,25,37,55] ∧
    (List.range 14).map right = [5,7,9,11,13,15,17,19,21,23,25,37,55,65] ∧
    Cert.scale = 10^14 ∧ Cert.unit = 10^6 ∧
    (List.range 11).all (fun i => forget (digit i true) == i &&
      forget (digit i false) == i && digit i true % 2 == 0 &&
      digit i false % 2 == 1) = true := by decide +kernel

end Disc35
