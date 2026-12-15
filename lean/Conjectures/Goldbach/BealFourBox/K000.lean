import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.HeightExclusion
section
namespace OAI.NumberTheory.Beal.Klein
def HeightExclusion : Prop :=
  ∀ u v z : ℤ, u ^ 4 + v ^ 3 = z ^ 7 → u ≠ 0 → v ≠ 0 → z ≠ 0 →
  Int.gcd u v = 1 → (u ^ 4).natAbs ≤ 2 ^ 240 →
  (v ^ 3).natAbs ≤ 2 ^ 240 → (z ^ 7).natAbs ≤ 2 ^ 240 → False
end OAI.NumberTheory.Beal.Klein
end

-- OAI.NumberTheory.Beal.Klein.Definitions
section
section
namespace OAI.NumberTheory.Beal.Klein
structure Solution where
  u : ℤ
  v : ℤ
  z : ℤ
  eqn : u ^ 4 + v ^ 3 = z ^ 7
  u0 : u ≠ 0
  v0 : v ≠ 0
  z0 : z ≠ 0
  gcd : Int.gcd u v = 1
  ub : (u ^ 4).natAbs ≤ 2 ^ 240
  vb : (v ^ 3).natAbs ≤ 2 ^ 240
  zb : (z ^ 7).natAbs ≤ 2 ^ 240
structure Vec (R : Type) where
  x : R
  y : R
  z : R
structure Mat (R : Type) where
  a : Vec R
  b : Vec R
  c : Vec R
structure Form (R : Type) where
  xxxx : R
  xxxy : R
  xxxz : R
  xxyy : R
  xxyz : R
  xxzz : R
  xyyy : R
  xyyz : R
  xyzz : R
  xzzz : R
  yyyy : R
  yyyz : R
  yyzz : R
  yzzz : R
  zzzz : R
structure InvData (R : Type) where
  q : R
  h : R
  t : R
  j : R
  deriving DecidableEq
variable {R S : Type}
namespace Vec
def map (f : R → S) (v : Vec R) : Vec S := ⟨f v.x, f v.y, f v.z⟩
def cast [IntCast R] : Vec ℤ → Vec R := map (↑)
instance [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩
instance [Neg R] : Neg (Vec R) := ⟨map (-·)⟩
instance [Add R] : Add (Vec R) := ⟨fun u v => ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩⟩
instance [Sub R] : Sub (Vec R) := ⟨fun u v => ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩⟩
def scale [Mul R] (s : R) : Vec R → Vec R := map (s * ·)
def e1 [Zero R] [One R] : Vec R := ⟨1,0,0⟩
def e2 [Zero R] [One R] : Vec R := ⟨0,1,0⟩
def e3 [Zero R] [One R] : Vec R := ⟨0,0,1⟩
def dot [Add R] [Mul R] (u v : Vec R) := u.x*v.x + u.y*v.y + u.z*v.z
def cross [Sub R] [Mul R] (u v : Vec R) : Vec R :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩
def sq [Add R] [Mul R] (v : Vec R) := v.dot v
end Vec
namespace Mat
def map (f : R → S) (m : Mat R) : Mat S :=
  ⟨m.a.map f, m.b.map f, m.c.map f⟩
def cast [IntCast R] : Mat ℤ → Mat R := map (↑)
def ofSymm (xx xy xz yy yz zz : R) : Mat R :=
  ⟨⟨xx,xy,xz⟩, ⟨xy,yy,yz⟩, ⟨xz,yz,zz⟩⟩
instance [Zero R] [One R] : One (Mat R) := ⟨⟨.e1, .e2, .e3⟩⟩
instance [Add R] : Add (Mat R) :=
  ⟨fun u v => ⟨u.a+v.a, u.b+v.b, u.c+v.c⟩⟩
def transpose (m : Mat R) : Mat R :=
  ⟨⟨m.a.x,m.b.x,m.c.x⟩, ⟨m.a.y,m.b.y,m.c.y⟩, ⟨m.a.z,m.b.z,m.c.z⟩⟩
variable [Mul R]
def scale (s : R) : Mat R → Mat R := map (s * ·)
def adj [Sub R] (m : Mat R) : Mat R :=
  transpose ⟨m.b.cross m.c, m.c.cross m.a, m.a.cross m.b⟩
variable [Add R]
def det [Sub R] (m : Mat R) := m.a.dot (m.b.cross m.c)
def dot (u v : Mat R) := u.a.dot v.a + u.b.dot v.b + u.c.dot v.c
def mulVec (m : Mat R) (x : Vec R) :=
  m.a.scale x.x + m.b.scale x.y + m.c.scale x.z
instance : Mul (Mat R) :=
  ⟨fun m n => ⟨m.mulVec n.a, m.mulVec n.b, m.mulVec n.c⟩⟩
end Mat
namespace Form
def map (f : R → S) (A : Form R) : Form S :=
  ⟨f A.xxxx, f A.xxxy, f A.xxxz, f A.xxyy, f A.xxyz, f A.xxzz,
    f A.xyyy, f A.xyyz, f A.xyzz, f A.xzzz,
    f A.yyyy, f A.yyyz, f A.yyzz, f A.yzzz, f A.zzzz⟩
def cast [IntCast R] : Form ℤ → Form R := map (↑)
variable [Mul R]
def scale (s : R) : Form R → Form R := map (s * ·)
variable [Add R] [NatCast R]
def q (A : Form R) (v : Vec R) : R :=
  let x := v.x; let y := v.y; let z := v.z
  let b := 2 * (A.xxxy * y + A.xxxz * z)
  let c := 3 * ((A.xxyy * y + 2 * A.xxyz * z) * y + A.xxzz * z * z)
  let d := 2 * (((A.xyyy * y + 3 * A.xyyz * z) * y + 3 * A.xyzz * z * z)
    * y + A.xzzz * z * z * z)
  let e := (((A.yyyy * y + 2 * A.yyyz * z) * y + 3 * A.yyzz * z * z)
    * y + 2 * A.yzzz * z * z * z) * y + A.zzzz * z * z * z * z
  (((A.xxxx * x + b) * x + c) * x + d) * x + e
def partials (A : Form R) (v : Vec R) : Vec (Mat R) :=
  let lin := fun a b c => v.dot ⟨a,b,c⟩
  let xxx := lin (2 * A.xxxx) A.xxxy A.xxxz
  let xxy := lin A.xxxy A.xxyy A.xxyz
  let xxz := lin A.xxxz A.xxyz A.xxzz
  let xyy := lin A.xxyy A.xyyy A.xyyz
  let xyz := lin A.xxyz A.xyyz A.xyzz
  let xzz := lin A.xxzz A.xyzz A.xzzz
  let yyy := lin A.xyyy (2 * A.yyyy) A.yyyz
  let yyz := lin A.xyyz A.yyyz A.yyzz
  let yzz := lin A.xyzz A.yyzz A.yzzz
  let zzz := lin A.xzzz A.yzzz (2 * A.zzzz)
  ⟨.ofSymm xxx xxy xxz xyy xyz xzz,
   .ofSymm xxy xyy xyz yyy yyz yzz,
   .ofSymm xxz xyz xzz yyz yzz zzz⟩
def pair (A : Form R) (v w : Vec R) : Mat R :=
  let d := A.partials v
  d.x.scale w.x + d.y.scale w.y + d.z.scale w.z
def eval (A : Form R) (u v w x : Vec R) : R :=
  ((A.pair u v).mulVec w).dot x
def pull (A : Form R) (m : Mat R) : Form R :=
  let e := A.eval
  let x := m.a; let y := m.b; let z := m.c
  ⟨A.q x, e x x x y, e x x x z, e x x y y, e x x y z, e x x z z,
    e x y y y, e x y y z, e x y z z, e x z z z,
    A.q y, e y y y z, e y y z z, e y z z z, A.q z⟩
def M (A : Form R) (v : Vec R) : Mat R := A.pair v v
variable [Neg R] [Sub R]
def h (A : Form R) (v : Vec R) : R := -(A.M v).det
def g3 (A : Form R) (v : Vec R) : Vec R :=
  let s := (A.M v).adj.transpose
  (A.partials v).map (fun m => -(s.dot m))
def t9 (A : Form R) (v : Vec R) : R :=
  (A.g3 v).dot ((A.M v).adj.mulVec (A.g3 v))
end Form
namespace InvData
def map (f : R → S) (d : InvData R) : InvData S := ⟨f d.q, f d.h, f d.t, f d.j⟩
def cast [IntCast R] : InvData ℤ → InvData R := map (↑)
variable [NatCast R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]
def m (d : InvData R) := d.h^3 + 2*d.q*d.t
def n (d : InvData R) := -(52*d.h^2*d.q^2 + d.h*d.t + 216*d.q^5)
def rhs (q h t : R) : R :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q - (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b - (c + t)*t)*t
end InvData
end OAI.NumberTheory.Beal.Klein
end
end

-- OAI.NumberTheory.Beal.Klein.Frame
section
section
namespace OAI.NumberTheory.Beal.Klein.InvData
variable {R : Type} [Zero R] [NatCast R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ]
def f0000 (d : InvData R) : R :=
  d.q
def f0001 (d : InvData R) : R :=
  -d.h^2
def f0003 (d : InvData R) : R :=
  -126*d.h*d.q^2 - d.t
def f0011 (d : InvData R) : R :=
  -d.h*d.t
def f0013 (d : InvData R) : R :=
  37*d.h^3*d.q - 108*d.h*d.q^4
def f0022 (d : InvData R) : R :=
  d.h^3 + 2*d.q*d.t
def f0023 (d : InvData R) : R :=
  d.j
def f0033 (d : InvData R) : R :=
  d.h^4 + 7524*d.h^2*d.q^3 + 93*d.h*d.q*d.t - 1944*d.q^6
def f0111 (d : InvData R) : R :=
  43*d.h^4*d.q + 216*d.h^2*d.q^4 - 18*d.h*d.q^2*d.t - 3*d.t^2
def f0112 (d : InvData R) : R :=
  -2*d.h*d.j
def f0113 (d : InvData R) : R :=
  -2*d.h^5 + 360*d.h^3*d.q^3 + 42*d.h^2*d.q*d.t + 1944*d.h*d.q^6 - 324*d.q^4*d.t
def f0122 (d : InvData R) : R :=
  86*d.h^3*d.q^2 + 2*d.h^2*d.t + 432*d.h*d.q^5 - 36*d.q^3*d.t
def f0123 (d : InvData R) : R :=
  -18*d.j*d.q^2
def f0133 (d : InvData R) : R :=
  -1491*d.h^4*d.q^2 - 2*d.h^3*d.t + 9396*d.h^2*d.q^5 + 486*d.h*d.q^3*d.t + 9*d.q*d.t^2
def f0222 (d : InvData R) : R :=
  -4*d.j*d.q
def f0223 (d : InvData R) : R :=
  -41*d.h^4*d.q + 828*d.h^2*d.q^4 - 12*d.h*d.q^2*d.t + 3888*d.q^7 + d.t^2
def f0233 (d : InvData R) : R :=
  -78*d.h*d.j*d.q
def f0333 (d : InvData R) : R :=
  -115*d.h^5*d.q - 428976*d.h^3*d.q^4 - 6570*d.h^2*d.q^2*d.t + 326592*d.h*d.q^7 - 3*d.h*d.t^2
    + 1944*d.q^5*d.t
def f1111 (d : InvData R) : R :=
  -16*d.h^6 + 99*d.h^4*d.q^3 - 27*d.h^3*d.q*d.t + 972*d.h^2*d.q^6 - 324*d.h*d.q^4*d.t +
    27*d.q^2*d.t^2
def f1112 (d : InvData R) : R :=
  -18*d.h*d.j*d.q^2 + 3*d.j*d.t
def f1113 (d : InvData R) : R :=
  -3273*d.h^5*d.q^2 - 29*d.h^4*d.t - 16848*d.h^3*d.q^5 + 1620*d.h^2*d.q^3*d.t +
    135*d.h*d.q*d.t^2
def f1122 (d : InvData R) : R :=
  73*d.h^5*d.q + 1152*d.h^3*d.q^4 - 96*d.h^2*d.q^2*d.t + 3888*d.h*d.q^7 - 5*d.h*d.t^2 -
    648*d.q^5*d.t
def f1123 (d : InvData R) : R :=
  147*d.h^2*d.j*d.q
def f1133 (d : InvData R) : R :=
  221*d.h^6*d.q - 45846*d.h^4*d.q^4 - 3438*d.h^3*d.q^2*d.t - 250776*d.h^2*d.q^7 -
    27*d.h^2*d.t^2 + 34020*d.h*d.q^5*d.t + 162*d.q^3*d.t^2
def f1222 (d : InvData R) : R :=
  -7*d.h^2*d.j - 36*d.j*d.q^3
def f1223 (d : InvData R) : R :=
  -7*d.h^6 - 5988*d.h^4*d.q^3 - 134*d.h^3*d.q*d.t - 29808*d.h^2*d.q^6 + 2376*d.h*d.q^4*d.t +
    36*d.q^2*d.t^2
def f1233 (d : InvData R) : R :=
  -7*d.h^3*d.j + 2322*d.h*d.j*d.q^3 + 27*d.j*d.q*d.t
def f1333 (d : InvData R) : R :=
  -7*d.h^7 + 62415*d.h^5*d.q^3 + 189*d.h^4*d.q*d.t - 731916*d.h^3*d.q^6 -
    101412*d.h^2*d.q^4*d.t - 524880*d.h*d.q^9 - 2781*d.h*d.q^2*d.t^2 - 34992*d.q^7*d.t -
    18*d.t^3
def f2222 (d : InvData R) : R :=
  237*d.h^4*d.q^2 + 3*d.h^3*d.t + 1908*d.h^2*d.q^5 + 24*d.h*d.q^3*d.t + 3888*d.q^8 -
    3*d.q*d.t^2
def f2223 (d : InvData R) : R :=
  258*d.h*d.j*d.q^2 - d.j*d.t
def f2233 (d : InvData R) : R :=
  1411*d.h^5*d.q^2 - 8*d.h^4*d.t - 105948*d.h^3*d.q^5 - 5688*d.h^2*d.q^3*d.t -
    501552*d.h*d.q^8 - 135*d.h*d.q*d.t^2 + 3888*d.q^6*d.t
def f2333 (d : InvData R) : R :=
  3933*d.h^2*d.j*d.q^2 - 15*d.h*d.j*d.t + 4860*d.j*d.q^5
def f3333 (d : InvData R) : R :=
  3912*d.h^6*d.q^2 - 11*d.h^5*d.t + 11398887*d.h^4*d.q^5 + 191349*d.h^3*d.q^3*d.t -
    20951460*d.h^2*d.q^8 + 72*d.h^2*d.q*d.t^2 - 367416*d.h*d.q^6*d.t - 6613488*d.q^11 -
    2673*d.q^4*d.t^2
def mainForm (d : InvData R) (r s : R) : Form R :=
  ⟨d.f0000,
   d.f0001,
   s*d.f0003,
   d.f0011,
   s*d.f0013,
   r^2*d.f0022+2*r*s*d.f0023+s^2*d.f0033,
   d.f0111,
   r*d.f0112+s*d.f0113,
   r^2*d.f0122+2*r*s*d.f0123+s^2*d.f0133,
   r^3*d.f0222+3*r^2*s*d.f0223+3*r*s^2*d.f0233+s^3*d.f0333,
   d.f1111,
   r*d.f1112+s*d.f1113,
   r^2*d.f1122+2*r*s*d.f1123+s^2*d.f1133,
   r^3*d.f1222+3*r^2*s*d.f1223+3*r*s^2*d.f1233+s^3*d.f1333,
   r^4*d.f2222+2*r^3*s*d.f2223+3*r^2*s^2*d.f2233+2*r*s^3*d.f2333+s^4*d.f3333⟩
def sideForm (d : InvData R) : Form R :=
  ⟨d.f0000,
   0,
   d.f0003,
   d.f0022,
   d.f0023,
   d.f0033,
   d.f0222,
   d.f0223,
   d.f0233,
   d.f0333,
   d.f2222,
   d.f2223,
   d.f2233,
   d.f2333,
   d.f3333⟩
end OAI.NumberTheory.Beal.Klein.InvData
end
end

namespace OAI.NumberTheory.Beal.Klein
theorem Vec.ext {R : Type} {a b : Vec R}
  (hx : a.x = b.x)
  (hy : a.y = b.y)
  (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all
theorem Mat.ext {R : Type} {a b : Mat R}
  (ha : a.a = b.a)
  (hb : a.b = b.b)
  (hc : a.c = b.c) : a = b := by
  cases a; cases b; simp_all
theorem Form.ext {R : Type} {a b : Form R}
  (hxxxx : a.xxxx = b.xxxx)
  (hxxxy : a.xxxy = b.xxxy)
  (hxxxz : a.xxxz = b.xxxz)
  (hxxyy : a.xxyy = b.xxyy)
  (hxxyz : a.xxyz = b.xxyz)
  (hxxzz : a.xxzz = b.xxzz)
  (hxyyy : a.xyyy = b.xyyy)
  (hxyyz : a.xyyz = b.xyyz)
  (hxyzz : a.xyzz = b.xyzz)
  (hxzzz : a.xzzz = b.xzzz)
  (hyyyy : a.yyyy = b.yyyy)
  (hyyyz : a.yyyz = b.yyyz)
  (hyyzz : a.yyzz = b.yyzz)
  (hyzzz : a.yzzz = b.yzzz)
  (hzzzz : a.zzzz = b.zzzz) : a = b := by
  cases a; cases b; simp_all
theorem InvData.ext {R : Type} {a b : InvData R}
  (hq : a.q = b.q)
  (hh : a.h = b.h)
  (ht : a.t = b.t)
  (hj : a.j = b.j) : a = b := by
  cases a; cases b; simp_all
end OAI.NumberTheory.Beal.Klein
