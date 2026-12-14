import Conjectures.Tfc.RadiusRationalBoxCheckerSound

namespace LowFixed
def S : ℤ := 10000000
def Q (n : ℤ) : ℚ := (n : ℚ) / 10000000
abbrev BoxZ := (ℤ × ℤ) × (ℤ × ℤ)
structure Row where
  u : ℤ
  v : ℤ
  w : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  B : ℤ
  C : ℤ
  small : Bool
structure Bounds where
  pl : ℤ
  ph : ℤ
  kl : ℤ
  kh : ℤ

def box (b : BoxZ) : CertBox.Box := ((Q b.1.1,Q b.1.2),(Q b.2.1,Q b.2.2))
def vec (r : Row) : CertBox.M := ((Q r.u,Q r.v,Q r.w),(Q r.e,Q r.f,Q r.g))
def rlo (r : Row) : ℚ := if r.small then 0 else 4/5
def rhi (r : Row) : ℚ := if r.small then 4/5 else 43/50
def rn (r : Row) : ℤ := if r.small then 4 else 43
def rd (r : Row) : ℤ := if r.small then 5 else 50
def Row.delta (r : Row) : ℤ := 2*r.u*1000*S-303*r.v^2
def Row.A (r : Row) : ℤ := r.delta-r.u*1000*S
def Row.J (r : Row) : ℤ := r.e*1000*S-303*r.v*r.f
def rowOK (r : Row) : Bool :=
  decide (0 < r.delta ∧ r.v < 0 ∧ r.w = 0 ∧ r.f < 0 ∧ r.g = 0 ∧ 0 < r.A ∧ r.J < 0)
def ce (n d : ℤ) : ℤ := -((-n)/d)
def d (x y : ℤ) := x*x+x*y+y*y
def topB (x y : ℤ) := (x*x+y*y)*d x y-x*x*y*y
def loA (b : BoxZ) := S^3/d b.1.2 b.2.2
def hiA (b : BoxZ) := ce (S^3) (d b.1.1 b.2.1)
def loJ (r : Row) (b : BoxZ) :=
  topB b.1.1 b.2.1/(S*d b.1.1 b.2.1)-ce (r.C*hiA b) S
def hiJ (r : Row) (b : BoxZ) :=
  ce (topB b.1.2 b.2.2) (S*d b.1.2 b.2.2)-r.B*loA b/S
def topM (x y : ℤ) := S^2*(x+y)*(x*x*y*y-S^4)
def botM (x y : ℤ) := d x y*(x*x*y*y)
def den (r : Row) (b : BoxZ) :=
  rd r*(topM b.1.2 b.2.2/botM b.1.2 b.2.2)/rn r-1970000
def lowH (r : Row) (t : Bounds) :=
  (-303*r.v*t.pl-1000*t.kh*S)*S
def highH (r : Row) (t : Bounds) :=
  (-303*r.v*t.ph-1000*t.kl*S)*S
def g1 (r : Row) (t : Bounds) (b : BoxZ) :=
  max |t.pl*S+r.v*hiA b+r.f*hiJ r b| |t.ph*S+r.v*loA b+r.f*loJ r b|
def g0 (r : Row) (t : Bounds) (b : BoxZ) :=
  max |lowH r t+r.A*loA b+r.J*hiJ r b| |highH r t+r.A*hiA b+r.J*loJ r b|
def num (r : Row) (t : Bounds) (b : BoxZ) :=
  (303*g1 r t b^2)*r.delta+g0 r t b^2
def divisor (r : Row) (b : BoxZ) := 1000*S*S*r.delta*den r b
def check (r : Row) (t : Bounds) (b : BoxZ) (U : ℤ) : Bool :=
  decide (0 < b.1.1 ∧ b.1.1 ≤ b.1.2 ∧ 0 < b.2.1 ∧ b.2.1 ≤ b.2.2 ∧
    0 < den r b ∧ num r t b ≤ U*divisor r b)
end LowFixed
