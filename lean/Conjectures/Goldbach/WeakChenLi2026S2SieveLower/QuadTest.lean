import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadDefs

/-! Integer tests for a box and a proposed placement. Coordinates are
measured in millionths and the excess ratio in units of 1/800. -/
namespace Wang2.Tail.Quad

def endpoint (i y r v : ℕ) : ℕ :=
  if v * 800 ≤ (2400+y)*r then hi i else lo i

def lin (i j k y r s u v B : ℕ) : Bool :=
  let a := endpoint i y r v
  let b := endpoint j y s v
  let c := endpoint k y u v
  decide ((2400+y) * (r*a+s*b+u*c) + v*800*(580020-a-b-c) ≤ (2400+y)*B)

def safe (i j k y n l : ℕ) : Bool :=
  let w := (l+1)/2
  let e := l % 2
  let ok := lin i j k y
  decide (n ≤ 2) && decide (l ≤ 4) &&
    ok n 0 0 l 177450 &&
    ok (if n = 0 then 0 else 1) 0 0 w 162550 &&
    ok (if n = 1 then 1 else 0) 0 0 e 164900 &&
    (decide (2 < l) || ok (2-n) 2 2 (6-l) 999840) &&
    (decide (n ≠ 0) || ok 2 0 0 w 580020) &&
    (decide (n ≠ 0) || ok 4 0 0 e 999840) &&
    ok 1 2 0 w 580020 &&
    ok (2-n) 4 0 e 999840 &&
    ok 1 1 2 w 580020 &&
    ok (2-n) 2 4 e 999840

def valid (i j k y n l : ℕ) : Bool :=
  decide (y ≤ 400) &&
  (decide (800 * U i j k ≤ y * (2 * U i j k + 17200) + 41280000) || safe i j k y n l)

def skip (i j k y : ℕ) : Bool :=
  decide (580020 < lo i + 3 * lo j) || decide ((2400+y) * hi k < 800 * L i j k)

end Wang2.Tail.Quad
