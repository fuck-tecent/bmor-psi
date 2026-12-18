import Conjectures.MolsTen.UuTargetKleinFour.WheelModel
import Conjectures.MolsTen.UuTargetKleinFour.Digits0
import Conjectures.MolsTen.UuTargetKleinFour.Digits1
import Conjectures.MolsTen.UuTargetKleinFour.Digits2
import Conjectures.MolsTen.UuTargetKleinFour.Digits3
import Conjectures.MolsTen.UuTargetKleinFour.Digits4
import Conjectures.MolsTen.UuTargetKleinFour.Digits5
import Conjectures.MolsTen.UuTargetKleinFour.Digits6
import Conjectures.MolsTen.UuTargetKleinFour.Digits7

namespace KTen.Front.Carrier

def pmElt (k e i : Nat) : Nat :=
  let w := pm k (codeAt (links k e) i)
  bif w.testBit e then Nat.xor w (Nat.shiftLeft 1 e) else 0

def wordRow (k e : Nat) := Gate.packD 144 ((List.range 224).map (pmElt k e))

def carrier (k : Nat) : List Nat :=
  bif Nat.beq k 0 then digits0 ++ digits1 else
  bif Nat.beq k 1 then digits2 ++ digits3 else
  bif Nat.beq k 2 then digits4 ++ digits5 else
  digits6 ++ digits7

end KTen.Front.Carrier

namespace KTen.Front.Carrier

-- Each tile records the orientations of a two by two choice using a given edge.
def pads (trans : Nat) : Nat := bif Nat.beq trans 0 then 0x1c71c000000000000000000000004104000061860000000000000000000000028a280000820800000000000000000000000d34d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071c01c000000000000000000000104000001860060000000004000000000000a280000020800800000000280000000000034d00000000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700700700000000000000000000100000001801801800000100100000000000a00000002002002000000a00a0000000000340000000000000000000340340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c01c700000000000000000000000000000060061800004004100000000000000000000080082000028028a000000000000000000000000000000d00d34 else 0x38e38000000000000000000000000038038e00000000000000000000000000e00e00e00000000000000000000000000e3803800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000618600002082000000000000000000600618000002080000000000002000018018018000000080000000000080080018600600000000000000000000082002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104100001451400000000000000000100104000001450000000000001400004004004000000050000000000050050004100100000000000000000000051401400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2cb00000000000000000000000000000b2c000000000000b0000000000000000002c00000000002c02c00000000000000000000000000002cb00b000
-- A matching occupies the bottom 36 bits of its 144-bit lane.
def scatter (word e : Nat) := Nat.land (Gate.rep 144 224) (Nat.shiftRight word e)
def colDig (w x i : Nat) : Nat := Nat.mod (cell3 w (cell3 x i)) 6
def rowDig (w x i : Nat) : Nat := Nat.mul 6 (colDig w x i)
def paintRow (hits r a b c d pad : Nat) : Nat :=
  Nat.lor
    (Nat.lor (Nat.mul (scatter hits (Nat.add r a)) (Nat.land pad (2^144-1)))
      (Nat.mul (scatter hits (Nat.add r b)) (get pad 144 (2^144-1))))
    (Nat.lor (Nat.mul (scatter hits (Nat.add r c)) (get pad 288 (2^144-1)))
      (Nat.mul (scatter hits (Nat.add r d)) (get pad 432 (2^144-1))))
def weaveB (hits r s x y pad : Nat) : Nat :=
  let a := colDig s y 0
  let b := colDig s y 1
  let c := colDig s y 2
  let d := colDig s y 3
  Nat.lor
    (Nat.lor (paintRow hits (rowDig r x 0) a b c d pad)
      (paintRow hits (rowDig r x 1) a b c d (Nat.shiftRight pad 1152)))
    (Nat.lor (paintRow hits (rowDig r x 2) a b c d (Nat.shiftRight pad 2304))
      (paintRow hits (rowDig r x 3) a b c d (Nat.shiftRight pad 3456)))

-- The paired arms must occupy opposite corners of the chosen rectangle.
def lineC (r s u v pad x y : Nat) :=
  let a := weaveB x r s u v pad
  let b := weaveB y r s u v pad
  let m := Nat.lor (Nat.land (Nat.shiftRight a 72) b) (Nat.land (Nat.shiftRight b 72) a)
  Nat.land (Nat.lor m (Nat.shiftRight m 36)) (Nat.mul 0xfffffffff (Gate.rep 144 224))
def mega (x y r s pad a b c d : Nat) :=
  let q := lineC r s (openSet x 0) (openSet y 0) pad a d
  let u := lineC r s (openSet x 1) (openSet y 1) pad b a
  let v := lineC r s (openSet x 2) (openSet y 2) pad c b
  let z := lineC r s (openSet x 3) (openSet y 3) pad d c
  Nat.lor (Nat.lor q (Nat.shiftLeft u 36))
    (Nat.lor (Nat.shiftLeft v 72) (Nat.shiftLeft z 108))
-- An anchor must not occur in any other selected matching.
def decidePairs (x y z b c d : Nat) :=
  let p := Nat.lor (Nat.lor (Nat.shiftRight x b) (Nat.shiftRight x c))
    (Nat.lor (Nat.shiftRight x d) (Nat.shiftRight y c))
  let q := Nat.lor (Nat.shiftRight y d) (Nat.shiftRight z d)
  let m := Gate.rep 144 224
  Nat.xor m (Nat.land m (Nat.lor p q))
def locateM (z : Nat) := get 0x5900009a3f00220000c80000d580000025c0630000000800c400005400c2d4aec92d006a00000000bb00916672000000a40000000b009ea6000049400000001c00c600000000d7150000895baa3d2c000c000021b93a0000000000a83500ba006894007fafb08d1397880000d250000000b31d00d100000000008b00a1009d0000dd7753004c92005800df00b64a0000000033008a0000000000000000000000da000000dc008400008c000000005a0000002fa357263b00004f0000cab10000cd0200a500006dac00d0004d00000000000d00000011bd55690000000000670027006f0000410000907600235c001200170009a9db420000000000004307006c9f00ce20001f00d800008f0400c10000282a00002e8e00181b0000000000a0005e00c7934e29007ad60000005f65520095852496cc1a73b43c0006007d00de6e05470000ab00be00b8000036000000754600d30000008299a7a2030037000016b70e00001064000000000000001400007400710000cb00bf87010000002b830081000000000031c300005d860039001e00444832000078ad000079003e3456000f61c500000060009cbc5130007e0000000000d900459b004b00193862000000707b00006b98000ab5007c0000b2cf000000 (Nat.mul 8 (Nat.mod z 467)) 255
-- Enumerate only lanes with one compatible state in each of the four lines.
def gatherM (code : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => bif Nat.beq z 0 then [] else
      let rest := Nat.land z (Nat.sub z 1)
      let i := locateM (Nat.xor z rest)
      let v := get code (Nat.mul 144 i) (2^144-1)
      (i,v) :: gatherM code n rest
def strict {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun k => f (Nat.succ k))

def poolCore (x y trans k r s a b c d : Nat) :=
  let w := carrier k
  let a₀ := w.getD a 0
  let a₁ := w.getD b 0
  let a₂ := w.getD c 0
  let a₃ := w.getD d 0
  let code := mega x y r s (pads trans) a₀ a₁ a₂ a₃
  let compatible := decidePairs a₀ a₁ a₂ b c d
  let alive := Nat.shiftRight (Gate.swar (Gate.rep 36 896) code) 35
  gatherM code 224 (Nat.land alive compatible)

def poolF (x y t trans k r s : Nat) :=
  strict (canonical r s (slot t 0)) fun a =>
  strict (canonical r s (slot t 1)) fun b =>
  strict (canonical r s (slot t 2)) fun c =>
  strict (canonical r s (slot t 3)) fun d =>
  poolCore x y trans k r s a b c d

end KTen.Front.Carrier
